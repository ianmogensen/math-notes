# Solved Problems

Mathematical counterexamples, exact bounds, and partial theorems by Ian Mogensen with AI collaborators (GPT-6.2 Astra, GPT-6.2 Sol, Claude).

## Index

| Problem | Primary Source | Type | Verification Script |
| --- | --- | --- | --- |
| [Width-2 poset with negative linear order-polynomial coefficient (56 elements)](results/poset-width2-order-polynomial/) | [Ferroni–Morales–Panova, arXiv:2503.16403v3, Conjectures 7.1 and 1.5(i)](https://arxiv.org/html/2503.16403v3#S7.SS1) | Counterexample | [verify.py](results/poset-width2-order-polynomial/verify.py) checks all 800 ideals and the exact coefficients of $56!\,\Omega(P;t)$. |
| [Exact real nonnegative rank of Liu's threefold 1-product (rank 41)](results/liu-threefold-nonnegative-rank/) | [Liu, arXiv:2611.33631v1, §§3–5](https://arxiv.org/html/2611.33631v1#S3) | Exact Rank + Proof | [verify.py](results/liu-threefold-nonnegative-rank/verify.py) checks all 59,319 columns over the integers. The paper proves the lower bound over the reals. |
| [Quadratic lower bounds for Hamilton-connectedness in split graphs excluding an induced star and its one-edge extension](results/split-graph-hamiltonicity/) | [Tian–Dong, arXiv:2603.12770v2, Problem 6.1](https://arxiv.org/html/2603.12770v2#S6); [Zai–Lv–Sabir, arXiv:2611.32794v1, Conjecture 1.14](https://arxiv.org/html/2611.32794v1#S1) | Disproof & Lower Bounds | [verify.py](results/split-graph-hamiltonicity/verify.py) checks the 14-, 20-, and 32-vertex witnesses. [Counterexample.lean](results/split-graph-hamiltonicity/Counterexample.lean) checks the 20-vertex witness. |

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
  author = {Mogensen, Ian},
  title  = {Solved Problems},
  year   = {2026},
  url    = {https://github.com/ianmogensen/math-notes}
}
~~~

Unrefereed mathematical notes built for fun. All hail the age of AI.
