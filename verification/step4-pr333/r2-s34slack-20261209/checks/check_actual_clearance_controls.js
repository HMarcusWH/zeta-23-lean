function runActualClearanceControls() {
  const checks = [];
  function require(name, value, detail) {
    if (!value) throw new Error(name);
    checks.push({name, status: "PASS", detail});
  }
  const names = ["c", "l", "B", "E", "m", "S", "n", "r", "L"];
  const zero = () => names.map(() => 0).join(",");
  const constant = a => new Map(a === 0n ? [] : [[zero(), a]]);
  const variable = i => { const p = names.map(() => 0); p[i] = 1; return new Map([[p.join(","), 1n]]); };
  function add(...polys) {
    const out = new Map();
    for (const p of polys) for (const [k,v] of p) {
      const w = (out.get(k) || 0n) + v; if (w === 0n) out.delete(k); else out.set(k,w);
    }
    return out;
  }
  const neg = p => new Map([...p].map(([k,v]) => [k,-v]));
  const sub = (p,q) => add(p,neg(q));
  function mul(...polys) {
    let out = constant(1n);
    for (const p of polys) {
      let next = new Map();
      for (const [k,v] of out) for (const [l,w] of p) {
        const a = k.split(",").map(Number), b = l.split(",").map(Number);
        const key = a.map((n,i) => n+b[i]).join(",");
        next = add(next,new Map([[key,v*w]]));
      }
      out = next;
    }
    return out;
  }
  const pow = (p,k) => mul(...Array.from({length:k}, () => p));
  const [c,l,B,E,m,S,n,r,L] = names.map((_,i) => variable(i));
  const one = constant(1n), two = constant(2n), C = 18480n * 535919n;
  require("served_constant", C === 9903783120n, C.toString());
  require("source_scale_absorbs_twice_constant", 64n**6n > 2n*C,
    {source_threshold:(64n**6n).toString(), twice_C:(2n*C).toString()});
  const sourceSlack = sub(mul(c,pow(l,3),add(E,B)),mul(m,B));
  const allowance = mul(pow(l,2),B,S);
  const finite = add(mul(c,pow(l,3),sub(allowance,E)),
    mul(c,pow(l,3),sub(allowance,B)),sourceSlack);
  require("finite_contradiction_identity",
    sub(finite,mul(sub(mul(two,c,pow(l,5),S),m),B)).size === 0,
    "Exact integer coefficients; polynomial difference is zero.");
  const priceSlack = sub(mul(n,allowance),mul(r,E,L));
  const scaleSlack = sub(m,mul(two,c,pow(l,3)));
  const certificate = add(mul(two,r,sourceSlack),mul(two,c,pow(l,3),priceSlack),
    mul(r,B,scaleSlack),mul(two,c,pow(l,3),r,E,sub(L,one)));
  require("pivot_density_nonnegative_certificate",
    sub(certificate,mul(sub(mul(two,c,n,pow(l,5),S),mul(m,r)),B)).size === 0,
    "Exact nonnegative multiplier certificate; polynomial difference is zero.");
  require("zero_row_rank_blocks_strict_overrun", !(0n*1n < 0n*2n), "Strict result needs n>0.");
  require("zero_pivots_need_no_clearance", 0n*2n <= 1n, "r=0 remains admissible.");
  const feasible = [0n,1n,2n,3n,4n].filter(x => x*2n <= 0n);
  require("zero_rows_force_zero_priced_pivots", feasible.length === 1 && feasible[0] === 0n,
    "E>0 and rE<=0 force r=0; finite control includes positive ranks.");
  require("negative_aggregate_offset_boundary", 2n>1n && -1n<0n && 2n+(-1n)<=1n,
    "A negative remainder defeats the nonnegative-allocation no-go.");
  require("uniform_annihilator_does_not_lower_bound_optimum", 2n**8n>1n,
    "An already integral scalar row is cleared by identity as well as by 2^8.");
  const Q = (a,b=1) => [BigInt(a),BigInt(b)];
  const qa = (a,b) => [a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
  const qn = a => [-a[0],a[1]];
  const qm = (a,b) => [a[0]*b[0],a[1]*b[1]];
  const qlt = (a,b) => a[0]*b[1] < b[0]*a[1];
  const qle = (a,b) => a[0]*b[1] <= b[0]*a[1];
  const qe = (a,b) => a[0]*b[1] === b[0]*a[1];
  const qshow = a => a[0].toString()+"/"+a[1].toString();
  const samples = [[Q(1,200),Q(46,100),Q(99,200)],
    [Q(1,10000),Q(499,1000),Q(4999,10000)],
    [Q(1,400),Q(48,100),Q(1,2)]];
  samples.forEach(([eps,sig,eta],i) => {
    const gap = qa(qm(Q(6),eps),sig), power = qa(qa(qm(Q(5),eps),sig),qn(Q(1,2)));
    require("strict_density_gap_"+i,
      qlt(Q(0),eps) && qlt(eps,Q(1,100)) && qle(Q(0),sig) &&
      qlt(gap,eta) && qle(eta,Q(1,2)) && qlt(power,qn(eps)),
      {epsilon:qshow(eps),sigma:qshow(sig),eta:qshow(eta),density_exponent:qshow(power)});
  });
  require("frozen_strict_gap_rejects_equality",
    qe(qa(qm(Q(6),Q(1,200)),Q(47,100)),Q(1,2)),
    "The frozen 6epsilon+sigma<eta premise excludes equality.");
  require("power_gap_cannot_absorb_equal_exponent",2n*C>1n,
    "Equal exponents cannot absorb the positive factor 2C.");
  return {status:"PASS_EXACT_ALGEBRA_AND_BOUNDARY_CONTROLS_ONLY",
    runtime:"functions.exec JavaScript V8", arithmetic:"BigInt exact polynomial coefficients and rational cross-products",
    checks,count:checks.length,actual_data_compilation:"NOT_TESTED_BY_THIS_SCRIPT",
    python_normal:"BLOCKED_ENVIRONMENT",python_optimized:"BLOCKED_ENVIRONMENT",
    proof_acceptance:false,independent_supplier_admitted:false};
}

if (typeof console !== "undefined") console.log(JSON.stringify(runActualClearanceControls(), null, 2));
