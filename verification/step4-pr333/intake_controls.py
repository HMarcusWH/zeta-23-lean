"""Run exact M24–M26 finite controls in both modes. Not mathematical proofs."""
import json, pathlib, subprocess, sys, hashlib
HERE=pathlib.Path(__file__).resolve().parent

def require(ok,msg):
    if not ok: raise ValueError(msg)

def main():
    report={}
    for n in (24,25,26):
        expected=(HERE/f'm{n}_receipt.json').read_bytes()
        normal=subprocess.check_output([sys.executable,str(HERE/f'm{n}_controls.py')])
        optimized=subprocess.check_output([sys.executable,'-O',str(HERE/f'm{n}_controls.py')])
        require(normal==optimized==expected,f'M{n} byte receipt mismatch')
        got=json.loads(normal)
        require(got['status']=='PASS' and got.get('proof_authority') is False,f'M{n} finite controls')
        report[str(n)]={'checks_per_mode':got['checks'],'output_sha256':hashlib.sha256(normal).hexdigest(),
                        'source_sha256':hashlib.sha256((HERE/f'm{n}_controls.py').read_bytes()).hexdigest()}
    print(json.dumps({'status':'PASS','proof_authority':False,'controls':report,
      'executions':2*sum(x['checks_per_mode'] for x in report.values())},sort_keys=True))
if __name__=='__main__':main()
