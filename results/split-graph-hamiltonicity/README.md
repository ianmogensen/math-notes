# Split graph Hamilton-connectedness

**Disproof and lower bounds.** [Zai–Lv–Sabir, Conjecture 1.14](https://arxiv.org/html/2611.32794v1#S1) says that, for each integer $r\ge3$, every $r$-connected split graph on at least $2r+7$ vertices with neither $K_{1,r+1}$ nor $K_{1,r+1}+e$ as an induced subgraph is Hamilton-connected. Here $+e$ adds an edge between two leaves. The construction in this note gives counterexamples for every $r\ge6$, including the saved 20-vertex example at $r=6$.

[Tian–Dong, Problem 6.1](https://arxiv.org/html/2603.12770v2#S6) asks for the least order threshold $n_{\mathrm{HC}}(r)$ above which all graphs in this class are Hamilton-connected, or infinity if no threshold exists. Their revised paper gives its own $r=5$ counterexample. The [write-up](paper.pdf) gives these lower bounds:

| Parameters | Lower bound |
| --- | --- |
| $r=4$ | $15$, from a 14-vertex Fano-complement construction |
| $r=6$ | $33$, from a 32-vertex biplane construction |
| Every $r\ge6$ | $(r^2-2r+17)/4$ |
| $r=2(q+1)$, $q$ a prime power | $r^2-2r+5$ |
| As $r\to\infty$ | $(1-o(1))r^2$ |

The graphs have equally many clique and independent vertices. A spanning path with two clique endpoints would need to fit every independent vertex into a separate gap between clique vertices, but there are too few gaps. The paper uses difference sets and doubled projective planes to build graphs that still satisfy the connectivity and forbidden-subgraph conditions.

From the repository root:

~~~sh
python results/split-graph-hamiltonicity/verify.py
~~~

The script checks all vertex sets of size less than $r$ for connectivity and all possible star centers and leaf sets for the forbidden induced subgraphs, on 14, 20, and 32 vertices. It checks the path obstruction by an exact count on all three graphs and independently runs a spanning-path search on the 20-vertex graph. The 14-vertex graph gives a threshold bound and has fewer than the 15 vertices required by Conjecture 1.14 at $r=4$.

The separate Lean 4.30.0 certificate covers the 20-vertex graph. With Elan installed, run this from the result directory:

~~~sh
lean -DwarningAsError=true Counterexample.lean
~~~

The infinite family and numerical bounds are proved in the paper. The note is unrefereed.
