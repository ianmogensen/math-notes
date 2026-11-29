"""Run all result verifiers with the current Python interpreter."""
from pathlib import Path
import subprocess
import sys
from time import perf_counter


def main():
    results = Path(__file__).resolve().parents[1] / "results"
    if not results.is_dir():
        print("Missing results directory.", file=sys.stderr)
        return 1
    entries = sorted(path for path in results.iterdir() if path.is_dir())
    if not entries:
        print("No result directories found.", file=sys.stderr)
        return 1

    start = perf_counter()
    failures = 0
    for entry in entries:
        missing = [name for name in ("README.md", "verify.py") if not (entry / name).is_file()]
        if not any((entry / name).is_file() for name in ("paper.tex", "PROOF.md")):
            missing.append("paper.tex or PROOF.md")
        if missing:
            print(f"FAIL {entry.name}: missing {', '.join(missing)}", flush=True)
            failures += 1
            continue

        print(f"== {entry.name} ==", flush=True)
        entry_start = perf_counter()
        status = subprocess.run([sys.executable, "-B", "verify.py"], cwd=entry).returncode
        elapsed = perf_counter() - entry_start
        if status:
            print(f"FAIL {entry.name}: exit {status} ({elapsed:.2f}s)", flush=True)
            failures += 1
        else:
            print(f"PASS {entry.name} ({elapsed:.2f}s)", flush=True)

    print(f"{len(entries) - failures}/{len(entries)} results passed ({perf_counter() - start:.2f}s).")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
