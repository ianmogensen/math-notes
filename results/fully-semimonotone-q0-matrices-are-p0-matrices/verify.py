"""Quick computational cross-check for "Fully semimonotone Q0-matrices are P0-matrices".

Runs supplement/run_all.py --quick (standard library only, exact rational arithmetic) and prints its report,
then one JSON line with "confirmed". For the full run (253 matrices x 2 parameter pairs) use
    python supplement/run_all.py
The proof in the paper does not depend on any of these computations.
"""
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    start = time.time()
    r = subprocess.run([sys.executable, "-I", os.path.join("supplement", "run_all.py"), "--quick"],
                       cwd=HERE, capture_output=True, text=True)
    sys.stdout.write(r.stdout)
    if r.stderr.strip():
        sys.stdout.write(r.stderr)
    confirmed = r.returncode == 0 and "ALL CHECKS PASSED" in r.stdout
    print(json.dumps({"confirmed": confirmed, "check": "supplement/run_all.py --quick",
                      "seconds": round(time.time() - start)}))
    return 0 if confirmed else 1


if __name__ == "__main__":
    sys.exit(main())
