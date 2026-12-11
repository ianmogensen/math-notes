# Fully semimonotone Q0-matrices are P0-matrices

Ian Mogensen, 2026. Archived at [doi:10.5281/zenodo.25083711](https://doi.org/10.5281/zenodo.25083711).

We prove Stone's conjecture (R. E. Stone, Stanford Ph.D. thesis, 1981): every real square matrix that is fully
semimonotone and belongs to Q0 has all principal minors nonnegative, that is, **E0^f ∩ Q0 ⊆ P0**. Murthy and
Parthasarathy proved the conjecture for order at most 4 and for several special classes
([SIAM J. Matrix Anal. Appl. 16 (1995)](https://doi.org/10.1137/S0895479893253604)); recent preprints by
[Ghosh (arXiv:2608.22829)](https://arxiv.org/abs/2608.22829) and [Cao (arXiv:2611.38511)](https://arxiv.org/abs/2611.38511)
left the general case open.

Read the [paper](paper.pdf).

## Outline of the proof

1. **Reduction to a signed cycle** (Theorem 3.2). A short argument from pivot-minimality brings a counterexample, by a
   principal pivot transform, a permutation and a positive row scaling, to a matrix whose leading block is a signed
   Hamiltonian cycle with determinant −1 (an even number, at least two, of positive signs).
2. **The parity theorem** (Theorem 4.1). For any fully semimonotone matrix with such a leading block, consider the cube
   of test vectors q_J(t) indexed by sign patterns J on the cycle. For generic parameters every q_J(t) is feasible, the
   alternating sum of the feasibility indicators is 0, and the alternating sum of the solvability indicators is 2. So at
   least two feasible q_J(t) have no solution, and the matrix is not in Q0.

Neither step uses a case analysis in the size of the matrix.

## Files

| Path | Contents |
|---|---|
| `paper.pdf` | The paper. |
| `verify.py` | Runs the quick computational check (`supplement/run_all.py --quick`) and prints `{"confirmed": ...}`. |
| `lean/` | A complete Lean 4 + Mathlib formalization of the main theorem, with no `sorry`. See [`lean/README.md`](lean/README.md). |
| `supplement/` | Exact rational-arithmetic checks of the paper's statements on concrete matrices: the toolkit `stone_kit.py`, `parity.py`, `audit.py` (every internal claim of Section 4 on one matrix), `examples.py` (Section 5), `run_all.py`, the test matrices in `data/`, and the expected output of the full run. See [`supplement/README.md`](supplement/README.md). |

## Formal verification in Lean 4

The whole proof is formalized in Lean 4 with Mathlib, in [`lean/`](lean/). The final theorem is

~~~lean
theorem Stone.stone_conjecture {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    IsE0f M → IsQ0 M → IsP0 M
~~~

It contains no `sorry`, and `#print axioms Stone.stone_conjecture` reports only Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). The definitions it rests on (principal minors, `P0`, `E0`, principal pivot
transforms, `E0^f`, feasibility, solvability, `Q0`) are in `lean/Stone/Basic.lean`, about 50 lines. To build it,
install [elan](https://github.com/leanprover/elan) and run, in `lean/`:

~~~sh
lake exe cache get   # download prebuilt Mathlib
lake build
~~~

## Computational checks

The proof does not depend on any computation. The checks test the statements of the paper independently, in exact
rational arithmetic (Python standard library only, Python 3.8 or later).

~~~sh
python verify.py                  # quick run, a few minutes
python supplement/run_all.py      # full run: 253 matrices x 2 parameter pairs, 24 controls, examples
~~~

The quick run checks, in order:

- the toolkit's self-test;
- `audit.py` on the 40 class members and the 3 example matrices at (η, ρ) = (11/10, 13/12): genericity of the
  parameters, feasibility of every q_J(t) (Lemma 4.2), at most one cone per vertex (Lemma 4.3), both cases of
  Lemma 4.4, the cone count against an independent solvability decision (equation (6)), and the alternating sum 2
  (Theorem 4.1);
- 24 control matrices of the same block shape that are *not* fully semimonotone: each is confirmed to fail E0^f,
  and their alternating sums (0, 1 or 2) show the hypothesis is needed;
- the examples of Section 5, including the explicit feasible but unsolvable q for the 8×8 matrix X8.

The full run adds 210 random class members and a second parameter pair; its output is in
`supplement/run_all.expected.txt`. These are finite cross-checks; the written proof covers the general case.

Output of `python verify.py`:

~~~
[1] stone_kit selftest: selftest: PASS
[2] audit.py: 43/43 (matrix, parameter) runs with alt_sum = 2 and no problems (43 matrices x 1 parameter pairs)
[3] controls: 24/24 confirmed NOT E0^f; their alternating sums: 0: 3, 1: 18, 2: 3
[4] examples.py:
    == control 3x3: n=3 m=2 s=[1, 1] P=[0, 1] H=[] V=[0, 1] eta=11/10 rho=13/12
    alternating sum = 1
    == genericity example eta=1: n=6 m=4 s=[1, 1, 1, 1] P=[0, 1, 2, 3] H=[] V=[0, 1, 2, 3] eta=1 rho=13/12
    alternating sum = 2
    == genericity example eta=11/10: n=6 m=4 s=[1, 1, 1, 1] P=[0, 1, 2, 3] H=[] V=[0, 1, 2, 3] eta=11/10 rho=13/12
    alternating sum = 2
    == genericity example eta=1/2: n=6 m=4 s=[1, 1, 1, 1] P=[0, 1, 2, 3] H=[] V=[0, 1, 2, 3] eta=1/2 rho=13/12
    alternating sum = 2
    == X8: n=8 m=4 s=[1, 1, 1, 1] P=[0, 1, 2, 3] H=[] V=[0, 1, 2, 3] eta=11/10 rho=13/12
    alternating sum = 2
    z = ['0', '1', '0', '169/144', '0', '0', '0', '0']  w = q+Mz = ['0', '13/12', '0', '2197/1728', '2', '11/5', '887/3600', '1331/500']  feasible: True
    solvable at t=2: False
ALL CHECKS PASSED
{"confirmed": true, "check": "supplement/run_all.py --quick", "seconds": 206}
~~~

## Citation

~~~bibtex
@misc{mogensen2026stone,
  author = {Ian Mogensen},
  title  = {Fully semimonotone {$Q_0$}-matrices are {$P_0$}-matrices},
  year   = {2026},
  doi    = {10.5281/zenodo.25083711},
  url    = {https://doi.org/10.5281/zenodo.25083711}
}
~~~

This paper is unrefereed. AI tools assisted discovery, drafting, and code.
