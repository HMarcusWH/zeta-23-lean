"""Run the pinned continuation finite controls; these are not proofs."""
import json, pathlib, subprocess, sys
HERE = pathlib.Path(__file__).resolve().parent
def require(ok, msg):
    if not ok:
        raise ValueError(msg)
def main():
    report = {}
    for name in ("m15_m18", "m20_m22", "m23"):
        expected = json.loads((HERE / (name + "_receipt.json")).read_text())
        normal = json.loads(subprocess.check_output([sys.executable, str(HERE / (name + "_controls.py"))], text=True))
        optimized = json.loads(subprocess.check_output([sys.executable, "-O", str(HERE / (name + "_controls.py"))], text=True))
        require(normal == optimized, name + ": normal and optimized differ")
        require(normal["status"] == "PASS", name + ": control failure")
        for key in ("checks", "counts", "classification", "status"):
            require(normal[key] == expected[key], name + ": receipt mismatch " + key)
        report[name] = normal
    print(json.dumps({"status":"CONTINUATION_FINITE_CONTROLS_PASS","proof_authority":False,"results":report},sort_keys=True))
if __name__ == "__main__":
    main()
