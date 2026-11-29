# Solved Problems

Mathematical counterexamples, exact bounds, and partial theorems by Ian Mogensen with AI collaborators (GPT-6.2 Astra, GPT-6.2 Sol, Claude).

## Index

| Problem | Primary Source | Outcome | Result | Verification |
|---|---|---|---|---|
| [Width-2 poset order-polynomial positivity](results/poset-width2-order-polynomial/) | [Ferroni–Morales–Panova, arXiv:2503.16403v3, Conjectures 7.1 & 1.5(i)](https://arxiv.org/abs/2503.16403v3) | **Disproved** | 56-element width-2 poset with negative linear coefficient `[t](56!·Ω(P; t)) < 0` | [`verify.py`](results/poset-width2-order-polynomial/verify.py) checks all 800 ideals and exact integer coefficients |
| [Nonnegative rank of Liu's threefold 1-product](results/liu-threefold-nonnegative-rank/) | [Liu, arXiv:2611.33631v1, §§3–5](https://arxiv.org/abs/2611.33631v1) | **Solved** *(prose lower bound)* | Exact rank `rank_+(S ⊗₁ S ⊗₁ S) = 41` (41-generator factorization + lower-bound proof) | [`verify.py`](results/liu-threefold-nonnegative-rank/verify.py) checks all 59,319 columns over integers; lower bound is a written proof |
| [Hamilton-connectedness in `{K_{1,r+1}, K_{1,r+1}+e}`-free split graphs](results/split-graph-hamiltonicity/) | [Tian–Dong, arXiv:2603.12770v2, Problem 6.1](https://arxiv.org/abs/2603.12770v2); [Zai–Lv–Sabir, arXiv:2611.32794v1, Conjecture 1.14](https://arxiv.org/abs/2611.32794v1) | **Disproved & Bounded** | Refutes Conjecture 1.14 for all `r ≥ 6`; proves `n_HC(4) ≥ 15`, `n_HC(6) ≥ 33`, and `n_HC(r) = Ω(r²)` | [`verify.py`](results/split-graph-hamiltonicity/verify.py) checks 14-, 20-, and 32-vertex witnesses; [`Counterexample.lean`](results/split-graph-hamiltonicity/Counterexample.lean) checks 20-vertex witness |

## Partial Results

| Problem | Primary Source | Type | Verification Script |
| --- | --- | --- | --- |
| [Real-rooted Z-polynomials for an infinite two-block family of nested matroids, including non-paving cases](results/nested-matroid-z-2block/) | [SymCat, Nested Matroid Z Conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjNestedMatroidZ) | Partial Theorem | [verify.py](results/nested-matroid-z-2block/verify.py) checks the exact Z and KL identities in 20 cases. The paper proves real-rootedness for the whole family. |

## Verification

~~~sh
cd results/<slug> && python verify.py
~~~

## Citation

~~~bibtex
@misc{mogensen2026mathnotes,
  author = {{Ian (Silas) Mogensen} and {GPT-6.2 Sol} and {GPT-6.2 Astra}},
  title  = {Solved Problems},
  year   = {2026},
  url    = {https://github.com/ianmogensen/math-notes}
}
~~~

Just having some fun. All hail the age of AI.
