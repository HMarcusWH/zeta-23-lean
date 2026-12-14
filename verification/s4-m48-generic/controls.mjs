function runPivotControls() {
  let checks = 0;
  const require = (ok, message) => {checks++; if (!ok) throw new Error(message);};
  const abs = n => n < 0n ? -n : n;
  const gcd = (a,b) => {a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r;}return a;};
  const lcm = (a,b) => a/gcd(a,b)*b;
  const Q = (n,d=1n) => {n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return {n:n/g,d:d/g};};
  const add = (a,b)=>Q(a.n*b.d+b.n*a.d,a.d*b.d);
  const mul = (a,b)=>Q(a.n*b.n,a.d*b.d);
  const det = input => {
    const n=input.length;if(n===0)return 1n;
    const a=input.map(row=>row.slice());let sign=1n,prev=1n;
    for(let k=0;k<n-1;k++){
      let r=k;while(r<n&&a[r][k]===0n)r++;
      if(r===n)return 0n;
      if(r!==k){[a[r],a[k]]=[a[k],a[r]];sign=-sign;}
      const pivot=a[k][k];
      for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){
        const num=a[i][j]*pivot-a[i][k]*a[k][j];
        if(num%prev!==0n)throw new Error("Nonintegral Bareiss division");
        a[i][j]=num/prev;
      }
      for(let i=k+1;i<n;i++)a[i][k]=0n;
      prev=pivot;
    }
    return sign*a[n-1][n-1];
  };
  const combos=(n,k)=>{const a=[];const rec=(s,p)=>{if(p.length===k){a.push(p);return;}for(let i=s;i<n;i++)rec(i+1,p.concat(i));};rec(0,[]);return a;};
  const vp=(x,p)=>{x=abs(x);if(x===0n)return Infinity;let e=0;while(x%p===0n){x/=p;e++;}return e;};
  const lattice = (y,d,p) => {
    let D=1n;for(const row of y)for(const x of row)D=lcm(D,x.d);
    const z=y.map(row=>row.map(x=>x.n*(D/x.d)));
    const h=vp(D,p);let prior=0,rank=0,cost=0;const exponents=[];
    for(let k=1;k<=Math.min(y.length,d);k++){
      let delta=0n;
      for(const rows of combos(y.length,k))for(const cols of combos(d,k))
        delta=gcd(delta,det(rows.map(i=>cols.map(j=>z[i][j]))));
      if(delta===0n)break;
      const next=vp(delta,p),e=next-prior;prior=next;rank=k;
      const c=Math.max(0,h-e);cost+=c;exponents.push(c);
    }
    return {rank,cost,elementary_clearances:exponents};
  };
  const combine=(a,y,d)=>a.map(row=>Array.from({length:d},(_,j)=>row.reduce((s,c,k)=>add(s,mul(Q(c),y[k][j])),Q(0n))));
  const qrows=y=>y.map(row=>row.map(x=>x.d===1n?String(x.n):String(x.n)+"/"+String(x.d)));
  const records=[];
  const validate=(name,p,y,d,a,expected,extra={})=>{
    require(a.length===y.length && a.every(r=>r.length===y.length),name+": matrix size");
    const ay=combine(a,y,d),norm=det(a),profile=lattice(y,d,p);
    require(ay.every(r=>r.every(x=>vp(x.n,p)>=vp(x.d,p))),name+": integral physical rows");
    require(vp(norm,p)===expected,name+": exact determinant exponent");
    require(profile.cost===expected,name+": independently computed optimal index");
    let t=y.map((_,i)=>i);
    for(const i of t.slice()){
      const u=t.filter(j=>j!==i);
      if(lattice(u.map(j=>y[j]),d,p).cost===profile.cost)t=u;
    }
    require(lattice(t.map(j=>y[j]),d,p).rank===t.length,name+": quotient pivots field-independent");
    require(t.every(i=>lattice(t.filter(j=>j!==i).map(j=>y[j]),d,p).cost<profile.cost),name+": quotient pivots irredundant");
    records.push({name,prime:String(p),rows:qrows(y),clearing_matrix:a.map(r=>r.map(String)),
      cleared_rows:qrows(ay),determinant:String(norm),determinant_exponent:expected,
      log_price:String(expected)+" * log "+String(p),smith_profile:profile,
      irredundant_pivot_indices:t,...extra});
  };
  for(const p of [2n,3n,5n,7n]){
    const ph=p**3n;
    validate("independent rows equal modulo integral target",p,
      [[Q(1n,ph),Q(0n)],[Q(1n,ph),Q(1n)]],2,
      [[ph,0n],[-1n,1n]],3,{separate_uniform_price_exponent:6});
    validate("irredundant pivots need non-diagonal clearing",p,
      [[Q(1n,ph),Q(0n)],[Q(1n,ph),Q(1n,p)]],2,
      [[ph,0n],[-p,p]],4,{separate_pivot_power_price_exponent:6});
    const repeated=Array.from({length:7},()=>[Q(1n,ph),Q(0n)]);
    const ar=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>i===0?(j===0?ph:0n):(j===0?-1n:j===i?1n:0n)));
    validate("seven repeated rows",p,repeated,2,ar,3,{raw_diagonal_price_exponent:21});
    validate("empty family",p,[],2,[],0);
    validate("integral family",p,[[Q(1n),Q(0n)],[Q(3n),Q(-2n)],[Q(0n),Q(1n)]],2,
      [[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]],0);
    validate("distinct elementary exponents",p,[[Q(1n,p**4n),Q(0n)],[Q(0n),Q(1n,p)]],2,
      [[p**4n,0n],[0n,p]],5,{rank_times_max_exponent:8});
    const base=[[Q(1n),Q(0n)],[Q(0n),Q(1n)]];
    const nonintegralImage=base.map(row=>row.map(x=>mul(x,Q(1n,p**2n))));
    require(lattice(base,2,p).cost===0 && lattice(nonintegralImage,2,p).cost===4,
      "column-to-row integrality hypothesis is necessary");
    records.push({name:"nonintegral physical map negative control",prime:String(p),
      input_rows:qrows(base),physical_map:"p^(-2) * identity(2)",output_rows:qrows(nonintegralImage),
      input_index_exponent:0,output_index_exponent:4});
    const y=[[Q(1n,ph),Q(0n)],[Q(1n,ph),Q(1n,p)]];
    const changed=y.map(([a,b])=>[a,add(a,b)]);
    require(lattice(changed,2,p).cost===lattice(y,2,p).cost,"integral shear preserves exact index");
  }
  return {classification:"EXACT_SYNTHETIC_RATIONAL_CONTROLS_ONLY",actual_arithmetic_supplier_proved:false,
    actual_multifold_twist_tested:false,checks,fixture_count:records.length,
    method:"Integer determinant by Bareiss; independent Smith valuations from gcds of all minors",
    cases:records};
}

const receipt = runPivotControls();
if (receipt.checks !== 152 || receipt.fixture_count !== 28) throw new Error('Control count mismatch');
console.log(JSON.stringify({status:'PASS', fixtures:receipt.fixture_count, ...receipt}, null, 2));
