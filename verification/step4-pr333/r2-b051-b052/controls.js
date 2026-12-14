/* R2-02 independent finite controls. Exact BigInt rational arithmetic except the
   separately labelled logarithmic diagnostic. This file does not run Lean or
   authenticate transitive dependencies. Python normal/-O remains blocked.
   Invocation: runR2Controls({path: {content: "source", sha: "Git blob"}, ...})
   The input source files must be read from candidate head 31de9523a43d2cabe44766b3549164923c253f27. */
function runR2Controls(sources) {
  function check(ok, message) { if (!ok) throw new Error(message); }
  function gcd(a,b) { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while(b) [a,b]=[b,a%b]; return a; }
  function r(n,d=1n) {
    if(Array.isArray(n)) return n;
    n=BigInt(n); d=BigInt(d); check(d!==0n,"zero denominator");
    if(d<0n) {n=-n;d=-d;} const g=gcd(n,d); return [n/g,d/g];
  }
  const add=(a,b)=>{a=r(a);b=r(b);return r(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);};
  const mul=(a,b)=>{a=r(a);b=r(b);return r(a[0]*b[0],a[1]*b[1]);};
  const eq=(a,b)=>{a=r(a);b=r(b);return a[0]===b[0]&&a[1]===b[1];};
  const repr=a=>{a=r(a);return a[1]===1n?a[0].toString():a[0]+"/"+a[1];};
  function det(A) {
    check(A.every(row=>row.length===A.length),"nonsquare matrix");
    if(!A.length) return r(1);
    let result=r(0);
    for(let j=0;j<A.length;j++) {
      const minor=A.slice(1).map(row=>row.filter((_,k)=>k!==j));
      result=add(result,mul(mul(j%2?-1:1,A[0][j]),det(minor)));
    }
    return result;
  }
  function combine(A,Y) {
    check(A.length===Y.length&&A.every(row=>row.length===Y.length),"family/matrix mismatch");
    const width=Y.length?Y[0].length:0; check(Y.every(row=>row.length===width),"row widths differ");
    return A.map(row=>Array.from({length:width},(_,k)=>row.reduce((s,a,j)=>add(s,mul(a,Y[j][k])),r(0))));
  }
  const integral=(a,p)=>r(a)[1]%BigInt(p)!==0n;
  const cleared=(Y,p)=>Y.every(row=>row.every(x=>integral(x,p)));
  function depth(row,p,bound) {
    for(let e=0;e<=bound;e++) if(row.every(x=>integral(mul(BigInt(p)**BigInt(e),x),p))) return e;
    throw new Error("finite bound did not clear row");
  }
  function latticeDepth(vector,powers,indices,p) {
    check(vector.length===powers.length,"lattice/vector mismatch");
    return depth(indices.map(i=>mul(vector[i],r(1n,BigInt(p)**BigInt(powers[i])))),p,Math.max(0,...powers));
  }
  const results=[];
  function test(name,kind,fn) {
    try { results.push({name,kind,status:"PASS",details:fn()}); }
    catch(e) { results.push({name,kind,status:"FAIL",error:String(e)}); }
  }
  const exact=(name,fn)=>test(name,"EXACT_FINITE_CONTROL",fn);
  exact("scaled_map_nonintegrality",()=>{
    const y=r(1,2);
    check(integral(r(1),2)&&!integral(y,2),"integral input/nonintegral image");
    check(depth([y],2,1)===1,"half depth");
    check([-1,1].every(u=>!integral(mul(u,y),2)),"integer units must fail");
    check(cleared(combine([[2]],[[y]]),2),"det 2 clears");
    return {scale:"1/2",minimum_depth:1,integer_units_exhausted:[-1,1]};
  });
  exact("repeated_and_quotient_dependent_families",()=>{
    const A=[[9,0],[-1,1]], repeated=[[r(1,9)],[r(1,9)]], independent=[[r(1,9),r(0)],[r(1,9),r(1)]];
    check(eq(det(A),9),"determinant");
    check(cleared(combine(A,repeated),3)&&cleared(combine(A,independent),3),"clear dependent families");
    check(!eq(det(independent),0),"second family field-independent");
    return {prime:3,individual_depth:2,clearing_determinant:"9",quotient_generators:1,second_family_field_independent:true};
  });
  exact("empty_and_integral_families",()=>{
    check(eq(det([]),1)&&combine([],[]).length===0&&depth([],2,0)===0,"empty conventions");
    const A=[[1,0],[0,1]],Y=[[r(1),r(2)],[r(1),r(2)]];
    check(eq(det(A),1)&&cleared(combine(A,Y),2),"integral dependent family");
    return {empty_determinant:"1",empty_depth:0,integral_family_determinant:"1"};
  });
  exact("independent_nonintegral_directions",()=>{
    const Y=[[r(1,4),r(0)],[r(0),r(1,4)]], A=[[4,0],[0,4]];
    check(eq(det(A),16)&&cleared(combine(A,Y),2),"two-direction certificate");
    const allowed=[];
    for(let x=0;x<4;x++) for(let y=0;y<4;y++) if(combine([[x,y],[0,0]],Y)[0].every(z=>integral(z,2))) allowed.push([x,y]);
    check(JSON.stringify(allowed)==="[[0,0]]","complete coefficient residue exhaustion");
    const B=[[1,2],[3,5]];
    check(eq(det(B.map(row=>row.map(x=>4*x))),mul(16,det(B))),"determinant scaling");
    return {prime:2,per_direction_depth:2,optimal_total_exponent:4,residue_rows_examined:16};
  });
  exact("singular_determinant_rejected",()=>{
    const A=[[1,-1],[0,0]],Y=[[r(1,2)],[r(1,2)]];
    const divides=(d,z)=>d===0n?z===0n:z%d===0n;
    check(eq(det(A),0)&&cleared(combine(A,Y),2),"singular clears");
    check(!divides(0n,8n)&&divides(0n,0n),"zero-divisor bound distinction");
    return {singular_clearing_exists:true,valid_for_nonzero_price:false,zero_bound_vacuous:true};
  });
  exact("place_and_model_twist_mismatch",()=>{
    check(!integral(r(1,2),2)&&integral(r(1,2),3),"place mismatch");
    check(integral(r(1),2)&&!integral(r(1,2),2),"model twist changes image integrality");
    return {row:"1/2",integral_at_3:true,integral_at_2:false,twist_model:"identity versus multiplication by 1/2; not actual Data twists"};
  });
  exact("sharp_quotient_average_obstruction",()=>{
    const exponents=[0,0,9],row=[r(1,512)],minimum=depth(row,2,9);
    check(minimum===9&&minimum>3,"expensive quotient direction survives");
    check(!cleared([[mul(8,row[0])]],2),"averaged depth three fails");
    check(minimum<=exponents.reduce((a,b)=>a+b,0),"full column cost remains sufficient");
    return {column_exponents:exponents,column_total:9,rank_times_column_average:"3",physical_minimum:minimum};
  });
  exact("kernel_saturation_improves_source_depth",()=>{
    const v=[r(1),r(1)],powers=[1,4];
    const values=[latticeDepth(v,powers,[0,1],2),latticeDepth(v,powers,[0],2),depth([r(1,2)],2,4)];
    check(JSON.stringify(values)==="[4,1,1]","kernel saturation depths");
    check(latticeDepth([r(0),r(1)],powers,[0,1],2)===4&&latticeDepth([r(0),r(1)],powers,[0],2)===0,"pure kernel");
    return {source_powers:powers,map:"(x,y) -> x/2",raw_depth:4,saturated_depth:1,physical_minimum:1,pure_kernel_saturated:0};
  });
  exact("source_depth_can_exceed_physical_minimum",()=>{
    const v=[r(1),r(1)],powers=[3,7];
    const values=[latticeDepth(v,powers,[0,1],2),latticeDepth(v,powers,[0],2),depth([r(1,2)],2,7)];
    check(JSON.stringify(values)==="[7,3,1]","certificate differs from minimum");
    check(integral(r(8,2),2)&&integral(mul(8,r(1,2)),2),"good lattice image and certificate clear");
    return {source_powers:powers,map:"(x,y) -> x/2",raw_depth:7,saturated_source_depth:3,physical_minimum:1,upper_bound_only:true};
  });
  exact("tested_exponent_clipping",()=>{
    const Y=[[r(1,2)],[r(1,4)],[r(3)]],v=[3,2,0],h=2,c=v.map(x=>Math.min(x,h));
    check(Y.every((row,i)=>cleared([row.map(x=>mul(2**v[i],x))],2)),"tested depths clear");
    check(cleared(Y.map(row=>row.map(x=>mul(2**h,x))),2),"uniform depth clears");
    check(Y.every((row,i)=>cleared([row.map(x=>mul(2**c[i],x))],2)),"clipped depths clear");
    check(JSON.stringify(c)==="[2,2,0]","clipped values");
    return {tested:v,uniform:h,clipped:c};
  });
  exact("ramification_normalization",()=>{
    check(eq(r(6,3),2),"normalized exponent");
    check(!eq(r(1,64),r(1,4)),"omitting ramification changes norm");
    return {hypothesis:"|pi| = p^(-1/e)",uniformizer_exponent:6,ramification:3,rational_prime_exponent:"2",scope:"symbolic normalization, not an actual place"};
  });
  test("logarithmic_prime_price","NUMERICAL_CONTROL",()=>{
    const p=535919,e=3,price=e*Math.log(p),norm=1/Number(BigInt(p)**BigInt(e)),computed=Math.exp(-price);
    check(Math.abs(computed-norm)<=2e-14*Math.max(Math.abs(computed),Math.abs(norm)),"log price/norm match");
    check(Math.exp(-e)>norm,"omitted log produces false lower norm bound");
    return {prime:p,exponent:e,correct_price:price,determinant_norm:norm,wrong_price:e,wrong_exponential:Math.exp(-e),scope:"floating point diagnostic only"};
  });

  const T="Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalIndexTransfer.lean";
  const E="Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalIndexExamples.lean";
  const O="Zeta23/Step4Compression/Common/PhysicalIndexObstruction.lean";
  const F="verification/step4-pr333/r2-b051-b052/expected/";
  const paths=[T,E,O,F+"PhysicalTransferExpected.lean",F+"PhysicalIndexObstructionExpected.lean"];
  function uncomment(s) {
    let output="",depth=0,i=0;
    while(i<s.length) {
      const pair=s.slice(i,i+2);
      if(depth) {
        if(pair==="/-"){depth++;i+=2;}
        else if(pair==="-/"){depth--;i+=2;}
        else {output+=s[i]==="\n"?"\n":" ";i++;}
      } else if(pair==="/-"){depth=1;i+=2;output+=" ";}
      else if(pair==="--"){const end=s.indexOf("\n",i);i=end<0?s.length:end;}
      else {output+=s[i];i++;}
    }
    check(depth===0,"unclosed block comment");
    return output;
  }
  const clean={};
  test("source_direct_token_boundary","SOURCE_STATIC_CONTROL",()=>{
    for(const path of paths) {
      check(sources && sources[path] && typeof sources[path].content==="string","missing source "+path);
      clean[path]=uncomment(sources[path].content);
    }
    for(const path of [T,E,O]) {
      check(!/\b(sorry|admit|axiom)\b/.test(clean[path]),"proof placeholder/declaration token in "+path);
      for(const token of ["exists_indexDvd_Bmu_divisible","hybrid_short_index","Data.short_forms"])
        check(!clean[path].includes(token),"forbidden direct token "+token);
    }
    return {scope:"lexical new-source scan only; no transitive dependency or axiom check"};
  });
  test("source_physical_carrier_presence","SOURCE_STATIC_CONTROL",()=>{
    check(typeof clean[T]==="string","missing transfer source");
    for(const token of ["Data.integralColumns.map","D.ramifiedColumns.subtype.restrictScalars embValRing",
                        "D.projectedPoincare","D.Θ","K ⊔ f.ker","D.jetCeil p","Nat.find","Real.log",
                        "∃ v : Fin n → ℕ","∀ (ϑ : D.MFoldTwist)"])
      check(clean[T].includes(token),"missing carrier/depth token "+token);
    return {scope:"token presence only, not type equality or proof"};
  });
  test("fixture_import_separation","SOURCE_STATIC_CONTROL",()=>{
    const modules=[T,E,O].map(path=>path.slice(0,-5).replaceAll("/","."));
    for(const path of paths.slice(3)) {
      check(typeof clean[path]==="string","missing fixture");
      const imports=[...clean[path].matchAll(/^\s*import\s+(\S+)/gm)].map(match=>match[1]);
      check(!modules.some(module=>imports.includes(module)),"candidate module imported by expectation");
    }
    return {scope:"direct import separation only; fixture ancestry and exact types not checked"};
  });
  const failed=results.filter(item=>item.status!=="PASS").map(item=>item.name);
  return {
    schema:"r2-b051-b052-js-controls-v1",status:failed.length?"FAIL":"PASS_CONTROLS_ONLY",
    runtime:"functions.exec JavaScript V8 with exact BigInt rational arithmetic",
    baseline_reference:"89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4",
    candidate_source_head:"31de9523a43d2cabe44766b3549164923c253f27",
    source_bindings:paths.map(path=>({path,git_blob:sources&&sources[path]?sources[path].sha:null})),
    results,failed_controls:failed,
    counts:Object.fromEntries(["EXACT_FINITE_CONTROL","NUMERICAL_CONTROL","SOURCE_STATIC_CONTROL"].map(kind=>[kind,results.filter(item=>item.kind===kind).length])),
    python_normal:"BLOCKED_ENVIRONMENT",python_optimized:"BLOCKED_ENVIRONMENT",
    proof_acceptance:false,independent_supplier_admitted:false,
    qualification:Object.fromEntries(["lean_compilation","literal_type_comparison","axiom_check","dependency_closure","repeat","alternate_checker"].map(phase=>[phase,"NOT_RUN"])),
    limitations:["Finite models do not establish the arithmetic Data supplier.","Lexical scans do not establish transitive dependency cuts.","Source depth is an upper bound, not necessarily minimum physical depth."]
  };
}
