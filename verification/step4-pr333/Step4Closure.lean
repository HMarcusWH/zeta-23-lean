import Lean

/-! Inspect the actual compiled declarations behind a Step 4 replay. -/
open Lean Elab Command

namespace Step4Closure

private def names (refs : NameHashSet) : Json :=
  toJson (refs.toArray.map Name.toString |>.qsort (· < ·))

private def expressionRefs (expr : Expr) : NameHashSet := runST fun state => do
  let refs : ST.Ref state NameHashSet ← ST.mkRef {}
  expr.forEach (m := ST state) fun e =>
    match e with
    | .const name _ | .proj name _ _ => refs.modify (·.insert name)
    | _ => pure ()
  refs.get

private structure InstanceState where
  seen : Std.HashSet Expr := {}
  refs : NameHashSet := {}

/-- Record named dependencies inside actual arguments to instance binders.
Also inspect implicit parameters of class type, as `Lean.Meta.getFunInfo` does.
Open binders are inspected with their real local context. -/
private partial def collectInstances (expr : Expr) : StateT InstanceState MetaM Unit := do
  if (← get).seen.contains expr then
    return
  modify fun s => { s with seen := s.seen.insert expr }
  match expr with
  | .app .. =>
    let fn := expr.getAppFn
    let args := expr.getAppArgs
    let mut type ← Meta.inferType fn
    for arg in args do
      unless type.isForall do type ← Meta.whnf type
      let .forallE _ domain result binder := type |
        throwError "compiled application has no parameter at {expr}"
      if binder.isInstImplicit || (!binder.isExplicit && (← Meta.isClass? domain).isSome) then
        modify fun s => { s with refs := s.refs.union (expressionRefs arg) }
      type := result.instantiate1 arg
      collectInstances arg
    collectInstances fn
  | .forallE name domain body binder | .lam name domain body binder =>
    collectInstances domain
    fun state => Meta.withLocalDecl name binder domain fun var =>
      (collectInstances (body.instantiate1 var)).run state
  | .letE _ type value body _ =>
    collectInstances type
    collectInstances value
    collectInstances (body.instantiate1 value)
  | .mdata _ body | .proj _ _ body => collectInstances body
  | _ => pure ()

private def instanceRefs (expr : Expr) : MetaM NameHashSet := do
  let (_, state) ← (collectInstances expr).run {}
  return state.refs

private def nameSet (xs : List Name) : NameHashSet :=
  xs.foldl (·.insert ·) {}

private def structuralEdges (info : ConstantInfo) : NameHashSet × List Expr :=
  match info with
  | .inductInfo val => (nameSet (val.all ++ val.ctors), [])
  | .ctorInfo val => (nameSet [val.induct], [])
  | .recInfo val => (nameSet (val.all ++ val.rules.map (·.ctor)), val.rules.map (·.rhs))
  | _ => ({}, [])

private def moduleOf (env : Environment) (name : Name) : CommandElabM Name := do
  let some idx := env.getModuleIdxFor? name | throwError "missing module origin {name}"
  let some mod := env.header.moduleNames[idx.toNat]? | throwError "invalid module origin {name}"
  return mod

private def kind : ConstantInfo → String
  | .axiomInfo _ => "AXIOM"
  | .defnInfo _ => "DEFINITION"
  | .thmInfo _ => "THEOREM"
  | .opaqueInfo _ => "OPAQUE"
  | .quotInfo _ => "QUOTIENT"
  | .inductInfo _ => "INDUCTIVE"
  | .ctorInfo _ => "CONSTRUCTOR"
  | .recInfo _ => "RECURSOR"

private def inspectInstances (env : Environment) (refs : List Expr) : CommandElabM NameHashSet :=
  liftTermElabM <| Lean.withEnv env do
    let mut result := {}
    for e in refs do
      result := result.union (← instanceRefs e)
    return result

private def checkNativeTheorem (env : Environment) (name origin : Name) (info : ConstantInfo) :
    CommandElabM Unit := do
  if origin.toString.startsWith "Zeta23." then
    if let .thmInfo _ := info then
      let isRH ← liftTermElabM <| Lean.withEnv env <| Meta.withNewMCtxDepth <|
        Meta.isDefEq info.type (mkConst `RiemannHypothesis)
      if isRH then throwError "Unconditional stock RH dependency {name}"

private def checkArithmeticRH (env : Environment) (name origin : Name) (info : ConstantInfo) :
    CommandElabM Unit := do
  if ["Zeta23.", "Zeta23Arithmetic.", "Zeta23WindowArithmetic."].any (origin.toString.startsWith ·) then
    match info with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ =>
      let isRH ← liftTermElabM <| Lean.withEnv env <| Meta.withNewMCtxDepth <|
        Meta.isDefEq info.type (mkConst `RiemannHypothesis)
      if isRH then throwError "Unconditional project stock RH dependency {name}"
    | _ => pure ()

/-- Each declaration appears once in the union of the complete root closures. -/
def exportClosure (roots : Array (Name × Name)) (output : String) (nativeSourceJoins : Bool := false) (excludeArithmeticRH : Bool := false) :
    CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut pending : Array Name := #[]
  let mut scheduled : NameHashSet := {}
  if roots.isEmpty then throwError "empty Step 4 closure roots"
  if (nativeSourceJoins || excludeArithmeticRH) && !env.contains `RiemannHypothesis then
    throwError "native source-join audit is missing the stock RH statement"
  for (root, expectedModule) in roots do
    if scheduled.contains root then throwError "duplicated Step 4 root {root}"
    let some (.thmInfo _) := env.find? root | throwError "expected compiled Step 4 theorem {root}"
    unless (← moduleOf env root) == expectedModule do
      throwError "wrong Step 4 origin {root}, expected {expectedModule}"
    pending := pending.push root
    scheduled := scheduled.insert root
  let handle ← liftIO <| IO.FS.Handle.mk ⟨output⟩ .write
  let mut index := 0
  while index < pending.size do
    let name := pending[index]!
    index := index + 1
    let some info := env.find? name | throwError "missing closure declaration {name}"
    let origin ← moduleOf env name
    if nativeSourceJoins then
      checkNativeTheorem env name origin info
    if excludeArithmeticRH then
      checkArithmeticRH env name origin info
    let value := info.value? (allowOpaque := true)
    let tag := kind info
    if value.isNone && (tag == "THEOREM" || tag == "DEFINITION" || tag == "OPAQUE") then
      throwError "missing closure value {name}"
    let types := expressionRefs info.type
    let values := value.map expressionRefs |>.getD {}
    let (structuralNames, structuralExprs) := structuralEdges info
    let structureRefs := structuralExprs.foldl (fun acc e => acc.union (expressionRefs e)) structuralNames
    let instances ← inspectInstances env (info.type :: value.toList ++ structuralExprs)
    let references := ((types.union values).union structureRefs).union instances
    for dependency in references do
      unless scheduled.contains dependency do
        scheduled := scheduled.insert dependency
        pending := pending.push dependency
    let row := Json.mkObj [
      ("name", .str name.toString), ("module", .str origin.toString), ("kind", .str tag),
      ("type_refs", names types), ("value_refs", names values),
      ("structural_refs", names structureRefs), ("instance_refs", names instances)]
    liftIO <| handle.putStrLn row.compress
  let endRow := Json.mkObj [
    ("schema", .str "STEP4_DEPENDENCY_CLOSURE_V1"), ("count", toJson pending.size),
    ("roots", toJson (roots.map fun (name, origin) => (name.toString, origin.toString)))]
  liftIO <| handle.putStrLn endRow.compress
  liftIO <| handle.flush

end Step4Closure
