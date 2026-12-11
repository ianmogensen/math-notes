"""Run every computational check of the supplement and print a summary.

usage: python run_all.py [--quick] [--jobs K]

  1. stone_kit self-test.
  2. audit.py on every matrix in data/members, data/random and data/examples, at two parameter pairs
     (eta, rho) = (11/10, 13/12) and (17/13, 23/19). For each matrix audit.py checks, exactly:
     membership-relevant structure, genericity of the parameters, the per-basis case split of Lemma 4.4
     (Case (a): the cancelling index i lies in V and the involution J -> J xor {i} preserves coverage;
     Case (b): only S = {} and S = alpha, covering J = {} and J = P), that each vertex lies in at most
     one nonsingular cone and in no singular cone (Lemma 4.3), that every vertex is feasible (Lemma 4.2),
     that the cone count agrees with an independent solvability decision, and that the alternating sum is 2.
  3. Controls (data/controls): 24 matrices of the same block shape that are NOT fully semimonotone.
     Checks that each one fails E0^f exactly, and reports its alternating sum. The theorem says nothing
     about them; they show that the hypothesis is doing work (sums of 0 or 1 occur).
  4. examples.py: the examples of Section 5.
--quick runs step 2 at one parameter pair on data/members and data/examples only.
Expected result: every audit line has n_problems = 0 and alt_sum = 2; the script exits 0 exactly then.
"""
import glob, json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable


def run(args):
    r = subprocess.run([PY, "-I"] + args, cwd=HERE, capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr


def main(argv):
    quick = "--quick" in argv
    jobs = int(argv[argv.index("--jobs") + 1]) if "--jobs" in argv else os.cpu_count() or 2
    ok = True
    rc, out, err = run(["stone_kit.py", "selftest"])
    print("[1] stone_kit selftest:", out.strip().splitlines()[-1] if out.strip() else err.strip()[-200:])
    ok &= rc == 0 and "PASS" in out

    files = sorted(glob.glob(os.path.join(HERE, "data", "members", "*.json"))) + \
        sorted(glob.glob(os.path.join(HERE, "data", "examples", "*.json")))
    if not quick:
        files += sorted(glob.glob(os.path.join(HERE, "data", "random", "*.json")))
    params = [("11/10", "13/12")] + ([] if quick else [("17/13", "23/19")])
    tasks = [(f, e, r) for f in files for (e, r) in params]

    def one(t):
        f, e, r = t
        rc, out, err = run(["audit.py", os.path.relpath(f, HERE), e, r])
        try:
            res = json.loads(out.strip().splitlines()[-1])
        except Exception:
            res = {"n_problems": -1, "alt_sum": None, "error": err.strip()[-300:]}
        return f, e, r, res

    bad = 0; tot = 0
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for f, e, r, res in ex.map(one, tasks):
            tot += 1
            good = res.get("n_problems") == 0 and res.get("alt_sum") == 2
            if not good:
                bad += 1
                print("   FAIL", os.path.relpath(f, HERE), e, r, res)
    print(f"[2] audit.py: {tot - bad}/{tot} (matrix, parameter) runs with alt_sum = 2 and no problems "
          f"({len(files)} matrices x {len(params)} parameter pairs)")
    ok &= bad == 0

    sys.path.insert(0, HERE)
    import stone_kit as K, parity as PAR
    ctrl = sorted(glob.glob(os.path.join(HERE, "data", "controls", "*.json")))
    not_e0f = 0; sums = {}
    for f in ctrl:
        M, m = PAR.load(f)
        if K.e0f_violation(M) is not None:
            not_e0f += 1
        rc, out, err = run(["audit.py", os.path.relpath(f, HERE)])
        try:
            a = json.loads(out.strip().splitlines()[-1])["alt_sum"]
        except Exception:
            a = None
        sums[a] = sums.get(a, 0) + 1
    print(f"[3] controls: {not_e0f}/{len(ctrl)} confirmed NOT E0^f; their alternating sums: "
          + ", ".join(f"{k}: {v}" for k, v in sorted(sums.items(), key=lambda kv: str(kv[0]))))
    ok &= not_e0f == len(ctrl)

    rc, out, err = run(["examples.py"])
    lines = [l for l in out.splitlines() if "alternating sum" in l or l.startswith("==") or "feasible:" in l
             or "solvable at" in l]
    print("[4] examples.py:")
    for l in lines:
        print("   ", l.strip())
    ok &= rc == 0
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
