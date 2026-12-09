/* S34+ exact local controls.
 * Run with: node selected_index_controls.js
 * Actual execution: plain V8 BigInt rational arithmetic, 9 December 2026.
 * The matrix fixtures use O=Z_(p), N=O^d. They do not instantiate Data,
 * PadicPlace, or MFoldTwist. No finite fixture proves the actual budget.
 */
(function () {
"use strict";
const BASE = "35de178dbbca5700ec884f368ec7849075a296fe";
const counts = Object.create(null);
function requireCheck(ok, group, message) {
  if (!ok) throw new Error(group + ": " + message);
  counts[group] = (counts[group] || 0) + 1;
}
const abs = n => n < 0n ? -n : n;
function gcd(a,b) { a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t;}return a; }
function Q(n,d=1n) {
  n=BigInt(n);d=BigInt(d);
  if(!d)throw new Error("zero denominator");
  if(d<0n){n=-n;d=-d;}
  const g=gcd(n,d);return [n/g,d/g];
}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>[-a[0],a[1]];
const sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const nonzero=a=>a[0]!==0n;
const show=a=>a[1]===1n?a[0].toString():a[0]+"/"+a[1];
function vp(a,p) {
  if(!a[0])return Infinity;
  p=BigInt(p);
  let n=abs(a[0]),d=a[1],e=0;
  while(n%p===0n){n/=p;e++;}
  while(d%p===0n){d/=p;e--;}
  return e;
}
const integral=(a,p)=>vp(a,p)>=0;
const identity=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Q(i===j?1:0)));
const matrixEq=(a,b)=>a.length===b.length&&a.every((r,i)=>r.length===b[i].length&&r.every((x,j)=>eq(x,b[i][j])));
function mm(a,b,d) {
  return a.map(row=>Array.from({length:d},(_,j)=>row.reduce((z,x,k)=>add(z,mul(x,b[k][j])),Q(0))));
}
function det(a) {
  const n=a.length,b=a.map(r=>r.map(x=>x.slice()));
  let out=Q(1);
  for(let k=0;k<n;k++){
    let r=k;while(r<n&&!nonzero(b[r][k]))r++;
    if(r===n)return Q(0);
    if(r!==k){[b[r],b[k]]=[b[k],b[r]];out=neg(out);}
    const x=b[k][k];out=mul(out,x);
    for(let i=k+1;i<n;i++){
      const c=div(b[i][k],x);
      for(let j=k+1;j<n;j++)b[i][j]=sub(b[i][j],mul(c,b[k][j]));
    }
  }return out;
}
function clear(y,p,d) {
  const n=y.length,b=y.map(r=>r.map(x=>x.slice())),u=identity(n),v=identity(d),exponents=[];
  for(let k=0;k<Math.min(n,d);k++){
    let e=0,r=-1,c=-1;
    for(let i=k;i<n;i++)for(let j=k;j<d;j++){
      const val=vp(b[i][j],p);
      if(val<e){e=val;r=i;c=j;}
    }
    if(r<0)break;
    [b[k],b[r]]=[b[r],b[k]];[u[k],u[r]]=[u[r],u[k]];
    for(const row of b)[row[k],row[c]]=[row[c],row[k]];
    for(const row of v)[row[k],row[c]]=[row[c],row[k]];
    const x=b[k][k];
    for(let i=k+1;i<n;i++){
      const scale=div(b[i][k],x);
      requireCheck(integral(scale,p),"elimination","nonintegral row multiplier");
      b[i]=b[i].map((a,j)=>sub(a,mul(scale,b[k][j])));
      u[i]=u[i].map((a,j)=>sub(a,mul(scale,u[k][j])));
    }
    for(let j=k+1;j<d;j++){
      const scale=div(b[k][j],x);
      requireCheck(integral(scale,p),"elimination","nonintegral column multiplier");
      for(let i=0;i<n;i++)b[i][j]=sub(b[i][j],mul(scale,b[i][k]));
      for(let i=0;i<d;i++)v[i][j]=sub(v[i][j],mul(scale,v[i][k]));
    }
    exponents.push(-e);
  }
  requireCheck(matrixEq(mm(mm(u,y,d),v,d),b),"certificate","UYV identity");
  const du=det(u),dv=det(v);
  requireCheck(abs(du[0])===1n&&du[1]===1n&&abs(dv[0])===1n&&dv[1]===1n,
    "certificate","elementary unimodularity");
  requireCheck(u.concat(v).every(row=>row.every(x=>integral(x,p))),"certificate","coefficient integrality");
  const a=u.map((row,i)=>row.map(z=>mul(Q(BigInt(p)**BigInt(exponents[i]||0)),z)));
  requireCheck(mm(a,y,d).every(row=>row.every(z=>integral(z,p))),"certificate","all-row clearing");
  const da=det(a),total=exponents.reduce((a,b)=>a+b,0);
  requireCheck(abs(da[0])===BigInt(p)**BigInt(total)&&da[1]===1n,"certificate","determinant exponent");
  return {a,exponents,total};
}
function combinations(n,k) {
  const out=[];
  function go(start,a) {if(a.length===k){out.push(a);return;}
    for(let i=start;i<=n-(k-a.length);i++)go(i+1,a.concat(i));
  }go(0,[]);return out;
}
function minorPrice(y,p,d) {
  let prev=0,price=0;
  for(let k=1;k<=Math.min(y.length,d);k++){
    let val=Infinity;
    for(const rs of combinations(y.length,k))for(const cs of combinations(d,k)){
      val=Math.min(val,vp(det(rs.map(i=>cs.map(j=>y[i][j]))),p));
    }
    if(val===Infinity)break;
    price+=Math.max(0,prev-val);prev=val;
  }return price;
}
function modpow(a,n,m){let r=1n;while(n){if(n%2n)r=r*a%m;a=a*a%m;n/=2n;}return r;}
function run() {
  const d=9239n,p=535919n,M=18480n;
  for(const n of [d,p])for(let k=2n;k*k<=n;k++)
    requireCheck(n%k!==0n,"served_fixture","primality "+n);
  requireCheck(p+1n===29n*M,"served_fixture","order-one identity");
  requireCheck(gcd(p,M)===1n&&(M-p%M)%M===1n,"served_fixture","unit and -p class");
  requireCheck(p%d===57n&&modpow(57n,4619n,d)===9238n,"served_fixture","Legendre certificate");
  for(let e=1n;e<=32n;e++){
    requireCheck((M-modpow(p,e,M))%M===(e%2n?1n:M-1n),"collision","served collision parity");
    requireCheck((M-modpow(d,e,M))%M!==1n,"collision","ramified noncollision");
  }
  requireCheck(modpow(d,2n,M)===1n&&d%M!==M-1n,"collision","all-powers period-two certificate");
  requireCheck(64n**6n>M*p,"coarse_budget","constant margin");
  requireCheck(64n**41n-1n>15n*64n,"coarse_budget","selected-cap margin");
  const collisionCount=ev=>[0,1].filter(t=>!ev.has(t)&&!ev.has(1-t)).length;
  requireCheck(collisionCount(new Set())===2&&collisionCount(new Set([0]))===0,
    "marked_model","one marked endpoint removes pair");
  const y=[[Q(1,3),Q(0)],[Q(1,3),Q(1)]],cc=clear(y,3,2);
  requireCheck(nonzero(det(y)),"quotient_pivots","ambient independence");
  requireCheck(y[1].every((z,j)=>integral(sub(z,y[0][j]),3)),"quotient_pivots","integral difference");
  const naive=y.reduce((s,row)=>s+Math.max(0,...row.map(z=>-vp(z,3))),0);
  requireCheck(cc.total===1&&naive===2,"quotient_pivots","quotient saving");
  const partial=clear([[Q(1,9),Q(1,3)],[Q(1,9),Q(0)]],3,2);
  requireCheck(partial.total===3&&partial.total<4,"quotient_pivots","partial cancellation");
  for(const n of [0,1,2,4,8]){
    const c=clear(Array.from({length:n},()=>[Q(1,5),Q(0)]),5,2);
    requireCheck(c.total===(n?1:0),"boundary","repeated-row cost");
  }
  for(const n of [0,1,3]){
    const c=clear(Array.from({length:n},()=>[]),3,0);
    requireCheck(eq(det(c.a),Q(1))&&c.total===0,"boundary","zero-dimensional carrier");
  }
  const iz=clear([[Q(0),Q(0)],[Q(2),Q(3)]],3,2);
  requireCheck(iz.total===0,"boundary","integral family");
  const good=[[Q(1,2),Q(1)],[Q(0),Q(2)]],yg=mm(y,good,2),cg=clear(yg,3,2);
  requireCheck(gcd(3n,2n)===1n&&mm(cc.a,yg,2).every(r=>r.every(z=>integral(z,3))),
    "twist_model","prime-to-p nonidentity action");
  requireCheck(cg.total===cc.total,"twist_model","local unit invariance");
  const bad=[[Q(1,3),Q(0)],[Q(0),Q(1,3)]],yb=mm(y,bad,2),cb=clear(yb,3,2);
  requireCheck(mm(cc.a,yb,2).some(r=>r.some(z=>!integral(z,3))),
    "negative_control","bad twist wrongly accepted");
  requireCheck(cb.total===3,"twist_model","bad prime cost");
  const broken=[[Q(3),Q(0)],[Q(0),Q(1)]];
  requireCheck(mm(broken,y,2).some(r=>r.some(z=>!integral(z,3))),
    "negative_control","uncleared companion row");
  requireCheck(eq(Q(1,3n**BigInt(cc.total)),Q(1,3)),"log_price","determinant norm");
  // exp(1)<3 follows from 1/n! <= 1/2^(n-1) for n>=2, with a strict term.
  // This finite check confirms the first 20 comparisons only; the log
  // normalization in the source is a theorem, not this regression.
  let fac=1n;
  for(let n=1n;n<=20n;n++){fac*=n;if(n>=2n)
    requireCheck(fac>=2n**(n-1n),"log_price","factorial comparison");}
  requireCheck(Math.exp(-1)>1/3,"negative_numeric_control","missing log(p) at p=3");
  requireCheck(7+3<=10&&2*7+3>10,"level_charge","level counted once");
  let seed=2026120934>>>0,randomCases=0;
  function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
  for(const pp of [2,3,5,7])for(let n=0;n<4;n++)for(let dd=0;dd<4;dd++)for(let z=0;z<3;z++){
    const yy=Array.from({length:n},()=>Array.from({length:dd},()=>Q(rand(19)-9,BigInt(pp)**BigInt(rand(4)))));
    const c=clear(yy,pp,dd);
    requireCheck(c.total===minorPrice(yy,pp,dd),"minor_comparison","independent minor price");
    randomCases++;
  }
  return {
    status:"PASS_FINITE_RATIONAL_CONTROLS_ONLY", baseline:BASE,
    checks:counts,total_checks:Object.values(counts).reduce((a,b)=>a+b,0),
    random_rational_matrix_cases:randomCases,
    served_fixture:{d:9239,p:535919,N0:18480,N0_times_p:(M*p).toString(),
      "64_pow_6":(64n**6n).toString(),legendre_residue:[57,4619,9238],
      logarithmic_price:"sum(pivot_exponents) * log(p)",
      coarse_exponent_bound:"h > (logB^41 - 1) * budget",
      limitation:"Constants rechecked; no Data evaluated; no lower bound on optimum index."},
    quotient_example:{rows:y.map(r=>r.map(show)),ambient_rank:2,
      raw_uniform_exponent_cost:naive,exact_quotient_exponent_cost:cc.total,
      clearing_matrix:cc.a.map(r=>r.map(show))},
    partial_cancellation:{raw_row_cost:4,matrix_cost:partial.total},
    proof_authority:false,actual_automorphic_instances:0,compiler_or_kernel_check:false
  };
}
const result=run();
if(typeof text==="function")text(result);else console.log(JSON.stringify(result,null,2));
return result;
})()
