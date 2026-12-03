## Index

| Problem | Primary Source | Outcome | Result | Verification |
|---|---|---|---|---|
| [Nonnegative rank of Liu's threefold 1-product](results/liu-threefold-nonnegative-rank/) | [Liu, arXiv:2611.33631v1, §§3–5](https://arxiv.org/abs/2611.33631v1) | **Solved** *(prose lower bound)* | Exact rank `rank_+(S ⊗₁ S ⊗₁ S) = 41` (41-generator factorization + lower-bound proof) | [`verify.py`](results/liu-threefold-nonnegative-rank/verify.py) checks all 59,319 columns over integers; lower bound is a written proof |
| [Hamilton-connectedness in `{K_{1,r+1}, K_{1,r+1}+e}`-free split graphs](results/split-graph-hamiltonicity/) | [Tian–Dong, arXiv:2603.12770v2, Problem 6.1](https://arxiv.org/abs/2603.12770v2); [Zai–Lv–Sabir, arXiv:2611.32794v1, Conjecture 1.14](https://arxiv.org/abs/2611.32794v1) | **Disproved & Bounded** | Refutes Conjecture 1.14 for all `r ≥ 6`; proves `n_HC(4) ≥ 15`, `n_HC(6) ≥ 33`, and `n_HC(r) = Ω(r²)` | [`verify.py`](results/split-graph-hamiltonicity/verify.py) checks 14-, 20-, and 32-vertex witnesses; [`Counterexample.lean`](results/split-graph-hamiltonicity/Counterexample.lean) checks 20-vertex witness |
| [Schur-log-concavity of the weighted-bond chromatic symmetric function](results/star-counterexample-weighted-bond-schur-log-concavity/) | [González D'León–Wachs, arXiv:2608.08692v2, Conjecture 7.3](https://arxiv.org/abs/2608.08692v2) | **Disproved** | Star `K_{1,17}`, `d = 8`: the coefficient of `s_(15,1)` in `F_8² − F_7·F_9` is `−354,585,660` | [`verify.py`](results/star-counterexample-weighted-bond-schur-log-concavity/verify.py) recomputes Ψ exactly from the weighted bond poset's Möbius function, with brute-force cross-checks on small graphs |
| [Finch's γ₅⁻ conjecture for signed 5×5 unimodular matrices](results/finch-gamma5-signed-unimodular-inverse/) | [Finch, arXiv:2607.07688v4, Addendum I](https://arxiv.org/abs/2607.07688v4) | **Proved** | `γ₅⁻(k) = k(4k−1)(4k²−2k+1)` for every `k ≥ 2`; extremal family `M_k` with `det M_k = −1` | [`verify.py`](results/finch-gamma5-signed-unimodular-inverse/verify.py) checks the witness symbolically and for `k ≤ 300`, every inequality of the proof as a polynomial identity, and exhaustive finite cross-checks |
| [Minimum abelian Cayley hosts of square grids](results/square-grid-minimum-abelian-cayley-host/) | [Fokam Souop–Bitjoka, arXiv:2611.38607v1, §9, Problem 6](https://arxiv.org/abs/2611.38607v1) | **Proved** | `η(P_r □ P_r) = r(r+2)` for every `r ≥ 3` (open for `r ≥ 5`) | [`verify.py`](results/square-grid-minimum-abelian-cayley-host/verify.py) checks the host for `r ≤ 25`, exhaustively searches every smaller host for `r = 3..6`, and recomputes the `r = 3` tables |
| [Zeros of the signed count of k-th roots of permutations](results/signed-kth-root-count-zeros/) | [Rivera, arXiv:2611.38356v1, Conjecture 1.4](https://arxiv.org/abs/2611.38356v1) | **Proved** | `T_k(c) = 0`, `c ≥ 2` ⟹ `c(c−1) \| k` for every `k`, via an exact `p`-adic valuation of `T_k(c)` | [`verify.py`](results/signed-kth-root-count-zeros/verify.py) checks the valuation formula and the conjecture for all `k` and `c ≤ 30`, and the generating-function factorization |
| [Four-colorings of near-triangulations in which every vertex sees min{deg v, 3} colors](results/near-triangulation-weak-dynamic-four-coloring/) | [Francis–Illickan–Jose–Rajendraprasad, arXiv:2205.06464v1, §3, Conjecture 1](https://arxiv.org/abs/2205.06464v1) | **Proved** | Every near-triangulation has a map `c: V → {1,2,3,4}` with `\|c(N(v))\| ≥ min{deg v, 3}` for all `v`, extending Kwon–Park–Sano's triangulation case (arXiv:2611.00572) via the Four Color Theorem | [`verify.py`](results/near-triangulation-weak-dynamic-four-coloring/verify.py) runs the proof's construction, checking each step, on all 46,274 near-triangulations derived from triangulations with at most 11 vertices and 1000 random ones |
| [Three landmarks never resolve a rectangular king grid](results/rectangular-king-grid-multiset-dimension/) | [Allikvere, arXiv:2607.28813v1, §12](https://arxiv.org/abs/2607.28813v1) | **Proved** | `mdim(P_m ⊠ P_n) ≥ 4` for all `m, n ≥ 5`, extending the square case `mdim(P_n ⊠ P_n) = 4` to rectangles | [`verify.py`](results/rectangular-king-grid-multiset-dimension/verify.py) checks all 3,738,535 three-landmark sets on 40 king grids up to 120 vertices, with a resolving four-set on 5×5 as control |
| [A 20-vertex tree counterexample to the vertex-weighted burning bound](results/tree-counterexample-vertex-weighted-burning-bound/) | [Abdoli Masinan–Ataiy–Mehrabiun–Rahmani, arXiv:2612.02839v1, Conjecture 3.3](https://arxiv.org/abs/2612.02839v1) | **Disproved** | A 20-vertex tree with every delay 5 has `b_w = 11 > ⌈√(n·w_max)⌉ = 10` | [`verify.py`](results/tree-counterexample-vertex-weighted-burning-bound/verify.py) checks the tree, all 15,504 five-centre sets for the lower bound, and simulates an 11-round schedule |
| [The facet F-triangle of unary-binary arbors](results/chapoton-facet-f-triangle-unary-binary-arbors/) | [Chapoton, arXiv:2503.04247v2, Conjecture 5.3](https://arxiv.org/abs/2503.04247v2) | **Proved** | For every unary-binary arbor `t`, `SC_t` has a facet with F-triangle `Σ_{a∈P_t} X^s(a) (1+X)^(h(a)−s(a)) (1+Y)^(n−h(a))`, as conjectured; hence `SC_t` has `\|P_t\|` facets (Conjecture 5.2) | [`verify.py`](results/chapoton-facet-f-triangle-unary-binary-arbors/verify.py) builds the non-kissing complex for all 196 quivers with at most 6 vertices and checks the F-triangle, the facet count and the source's `n = 4` example |
| [Six-edge graphs on more than five vertices have no target Ramsey gap](results/six-edge-target-ramsey-numbers/) | [Yoshida, arXiv:2612.02508v1, Theorem 1.2](https://arxiv.org/abs/2612.02508v1) | **Proved** | `TR(G) = R(G)` for every isolate-free `G` with 6 edges and at least 6 vertices, so the bowtie is the only six-edge graph with a gap | [`verify.py`](results/six-edge-target-ramsey-numbers/verify.py) runs the computer-assisted part: chain search on all 62,773 relevant colourings of `K_7` and `K_8`, and unavoidability checks by two independent solvers for 36 targets |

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
