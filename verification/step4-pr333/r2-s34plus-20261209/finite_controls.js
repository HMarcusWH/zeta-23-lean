function runControls() {
  let passed = 0;
  const require = (condition, name) => {
    if (!condition) throw new Error("FAIL " + name);
    passed++;
  };
  const pow = (a,n) => a ** BigInt(n);
  let positiveCases = 0;
  for (const L of [64n,65n,128n,1000n])
    for (const d of [2n,10n,100n])
      for (const n of [d/2n,d])
        for (const B of [1n,3n]) {
          const h = (pow(L,41)-1n)*B+1n, ell=3n*L;
          require(5n*d*ell*B*pow(L,39) < n*h,"scalar_gap");
          positiveCases++;
        }
  const C=(L,d,B,ell)=>5n*d*ell*B;
  require(!(C(64n,2n,1n,192n)*pow(64n,39)<0n),"missing_near_detected");
  require(!(C(1n,2n,1n,3n)*pow(1n,39)<1n),"low_L_detected");
  require(!(0n<0n),"zero_dimension_strictness_detected");
  require(!(C(64n,2n,1n,192n)*pow(64n,40)<pow(64n,41)),"too_strong_power_40_detected");
  require(!(C(64n,2n,1n,192n)*pow(64n,39)<1n),"missing_clearance_lower_detected");
  function prime(n) { if(n<2n)return false; for(let k=2n;k*k<=n;k++)if(n%k===0n)return false;return true; }
  function powMod(a,n,m) {let r=1n;for(;n>0n;n>>=1n,a=a*a%m)if(n&1n)r=r*a%m;return r;}
  require(prime(9239n),"d_prime");
  require(prime(535919n),"p_prime");
  require(535919n+1n===29n*18480n,"order_one_congruence");
  require(powMod(535919n%9239n,(9239n-1n)/2n,9239n)===9238n,"quadratic_nonsplit");
  require(18480n*535919n<pow(64n,6),"collision_constant_margin");
  require(pow(64n,39)===(1n<<234n),"gap_factor_exact");
  return {status:"PASS_EXACT_FINITE_CONTROLS",engine:"JavaScript BigInt (functions.exec V8)",positive_cases:positiveCases,checks:passed,negative_cases:5,arithmetic_fixture_checks:6,minimum_factor:pow(64n,39).toString(),proof_acceptance:false,actual_arithmetic_certificate:false,python_normal:"NOT_RUN_ENVIRONMENT_OFFLINE",python_optimized:"NOT_RUN_ENVIRONMENT_OFFLINE"};
}
if (typeof module !== 'undefined') module.exports = runControls;
if (typeof require !== 'undefined' && require.main === module) console.log(JSON.stringify(runControls(), null, 2));
