"""Run all three verifiers for this result (standard library only; the verifiers need python-flint).

    python verify.py          # fast default checks (each well under 30 s)
    python verify.py --full   # exhaustive certificates (about 17 minutes in total)

Exit code 0 iff every verifier passes.
"""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS = ("verify_two_block.py", "verify_motzkin_formula.py", "verify_residue_families.py")


def main():
    extra = ["--full"] if "--full" in sys.argv[1:] else []
    failed = []
    for name in SCRIPTS:
        print(f"===== {name} {' '.join(extra)}".rstrip(), flush=True)
        if subprocess.run([sys.executable, str(HERE / "verify" / name), *extra]).returncode:
            failed.append(name)
    if failed:
        print(f"FAILED: {', '.join(failed)}", flush=True)
        return 1
    print("All three verifiers passed.", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
