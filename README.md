## Index

| Problem | Primary Source | Outcome | Result | Verification |
|---|---|---|---|---|
| [Width-2 poset order-polynomial positivity](results/poset-width2-order-polynomial/) | [Ferroni–Morales–Panova, arXiv:2503.16403v3, Conjectures 7.1 & 1.5(i)](https://arxiv.org/abs/2503.16403v3) | **Disproved** | 56-element width-2 poset with negative linear coefficient `[t](56!·Ω(P; t)) < 0` | [`verify.py`](results/poset-width2-order-polynomial/verify.py) checks all 800 ideals and exact integer coefficients |
| [Nonnegative rank of Liu's threefold 1-product](results/liu-threefold-nonnegative-rank/) | [Liu, arXiv:2611.33631v1, §§3–5](https://arxiv.org/abs/2611.33631v1) | **Solved** *(prose lower bound)* | Exact rank `rank_+(S ⊗₁ S ⊗₁ S) = 41` (41-generator factorization + lower-bound proof) | [`verify.py`](results/liu-threefold-nonnegative-rank/verify.py) checks all 59,319 columns over integers; lower bound is a written proof |
| [Hamilton-connectedness in `{K_{1,r+1}, K_{1,r+1}+e}`-free split graphs](results/split-graph-hamiltonicity/) | [Tian–Dong, arXiv:2603.12770v2, Problem 6.1](https://arxiv.org/abs/2603.12770v2); [Zai–Lv–Sabir, arXiv:2611.32794v1, Conjecture 1.14](https://arxiv.org/abs/2611.32794v1) | **Disproved & Bounded** | Refutes Conjecture 1.14 for all `r ≥ 6`; proves `n_HC(4) ≥ 15`, `n_HC(6) ≥ 33`, and `n_HC(r) = Ω(r²)` | [`verify.py`](results/split-graph-hamiltonicity/verify.py) checks 14-, 20-, and 32-vertex witnesses; [`Counterexample.lean`](results/split-graph-hamiltonicity/Counterexample.lean) checks 20-vertex witness |
| [Schur-log-concavity of the weighted-bond chromatic symmetric function](results/star-counterexample-weighted-bond-schur-log-concavity/) | [González D'León–Wachs, arXiv:2608.08692v2, Conjecture 7.3](https://arxiv.org/abs/2608.08692v2) | **Disproved** | Star `K_{1,17}`, `d = 8`: the coefficient of `s_(15,1)` in `F_8² − F_7·F_9` is `−354,585,660` | [`verify.py`](results/star-counterexample-weighted-bond-schur-log-concavity/verify.py) recomputes Ψ exactly from the weighted bond poset's Möbius function, with brute-force cross-checks on small graphs |

## Partial Results

| Problem | Primary Source | Type | Verification Script |
| --- | --- | --- | --- |
| [Real-rooted Z-polynomials of nested matroids: unbounded-rank families and 15 obstructions](results/nested-matroid-z/) | [SymCat, Nested Matroid Z Conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjNestedMatroidZ) | Partial Theorems *(full conjecture open)* | [verify.py](results/nested-matroid-z/verify.py) runs three exact verifiers (default under 30 s each; `--full` reruns the height-14 and rank-799 certificates). The written proofs cover two-block shapes `((2,b),(r-2,s))` and `((3,b),(r-3,s))`, boards with at most 14 nonempty rows, and single-column boards, all in unbounded rank. |

## Verification

~~~sh
cd results/<slug> && python verify.py
~~~

## Citation

~~~bibtex
@misc{mogensen2026mathnotes,
  author = {{Ian (Silas) Mogensen} and {GPT-6.2 Sol} and {GPT-6.2 Astra} and {Claude Opus 5.5}},
  title  = {Solved Problems},
  year   = {2026},
  url    = {https://github.com/ianmogensen/math-notes}
}
~~~

Just having some fun. All hail the age of AI.
