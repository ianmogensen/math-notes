# Two-block nested matroids

**Partial theorem.** [SymCat's nested-matroid conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjNestedMatroidZ) asks whether $Z_M(t)$ has only real zeros for every nested matroid $M$. The [Z-polynomial definition and palindromicity](https://arxiv.org/abs/1706.05575v1) are due to Proudfoot, Young, and Xu.

The [proof](paper.pdf) covers all integers $r\ge3$ and $m\ge2$ for the nested rank-$r$ matroid with a first block $A$ of size $r-1$ and a tail $D$ of size $m$, whose bases are the $r$-sets with at most two elements in $D$. For $r\ge4$ and $m\ge3$, a triple in the rank-two tail is a dependent set of size three. This infinite subfamily is non-paving and outside the [sparse paving theorem of Xie and Zhang](https://arxiv.org/abs/2609.07636v1).

The proof expresses the polynomial in terms of a known uniform case and its derivative. An interlacing argument then forces all roots to be real. The statement covers this specific two-block shape. The full conjecture remains open.

From the repository root:

~~~sh
python results/nested-matroid-z-2block/verify.py
~~~

The script rebuilds the matroids from bases, constructs their flat lattices, and computes their $Z$ and Kazhdan–Lusztig polynomials with exact arithmetic. It checks the two identities used in the proof for 20 pairs with $3\le r\le6$ and $2\le m\le6$. The unrefereed written proof is the basis for the all-parameter claim.
