# The facet F-triangle of unary-binary arbors

Chapoton conjectured that for every unary-binary arbor t, the complex SC_t of support τ-tilting objects of the gentle quiver G_t has a facet whose F-triangle equals the F-triangle associated with the transmuted M-triangle of the lattice-point poset P_t (arXiv:2503.04247, Conjecture 5.3). He checked this by computer for n ≤ 8. This note proves it for every unary-binary arbor, every planar embedding and every orientation of the free edges. The proof uses the non-kissing model of Palu, Pilaud and Plamondon. It describes all walks of the blossoming quiver, gives an explicit facet C, and builds a bijection between the faces of SC_t and points of P_t decorated with subsets of explicit sets. As a consequence SC_t has exactly |P_t| facets, which is Conjecture 5.2 of the same paper.

Read the [note](paper.pdf). Source: [Chapoton, arXiv:2503.04247](https://arxiv.org/abs/2503.04247), Conjecture 5.3.

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier needs only the Python standard library and runs in about a minute and a half on a laptop. For every plane unary-binary arbor with at most 6 vertices and every orientation of the edges the source leaves free (196 quivers in all), it:

- builds G_t and its blossoming quiver, lists all walks up to reversal, and decides kissing directly from the definitions of Palu, Pilaud and Plamondon;
- forms the reduced non-kissing complex, checks that it has n + 1 straight walks and is pure of dimension n − 1, and checks that the set C of bending walks starting at the root blossom is a facet;
- computes the F-triangle of the complex with respect to C and compares it with the closed formula Σ_a X^s(a) (1+X)^(h(a)−s(a)) (1+Y)^(n−h(a)) of the note;
- computes P_t, its M-triangle from the Möbius function, the transmuted M-triangle and the associated F-triangle by Chapoton's conversion formulas in exact rational arithmetic, and checks that it agrees with the F-triangle of the complex at an (n+1) × (n+1) grid of rational points, enough to pin down a polynomial of degree at most n in each variable;
- checks that the number of facets equals |P_t|.

It also reproduces the n = 4 matrix printed in the source.

These finite checks are cross-checks only. The written proof covers all unary-binary arbors and was checked by hand.

Its output:

~~~
{"confirmed": true, "source_example_n4": [[1], [4, 4], [6, 14, 8], [4, 17, 23, 10], [1, 8, 22, 25, 10]], "checked": {"1": {"plane_trees": 1, "quivers_checked": 1}, "2": {"plane_trees": 1, "quivers_checked": 2}, "3": {"plane_trees": 2, "quivers_checked": 5}, "4": {"plane_trees": 4, "quivers_checked": 14}, "5": {"plane_trees": 9, "quivers_checked": 42}, "6": {"plane_trees": 21, "quivers_checked": 132}}, "seconds": 77.4}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
