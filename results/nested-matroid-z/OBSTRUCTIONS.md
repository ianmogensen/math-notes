# Obstructions: falsified global mechanisms

While searching for a proof of the full conjecture, the authors tested many natural *global* mechanisms: interlacing invariants, stability properties, cone conditions and induction schemes. Each would have implied the conjecture, or a large part of it. Every one below is **false**. Each entry gives the statement that was tested, the smallest counterexample found, and the exact data that witnesses the failure.

These are counterexamples to *proof strategies*, not to the conjecture. In every witness below the $Z$-polynomial itself is real-rooted.

**How to read this file**
- **"Smallest"** is relative to the search order and search domain stated in each entry. It is not a global minimality claim.
- **Shapes** follow the [README convention](README.md#conventions): $((a_1,c_1),\dots)$ gives (rank increment, nullity increment) for each block, and $n=\sum(a_i+c_i)$.
- **Boards** are written as row-width tuples $(w_1\ge w_2\ge\cdots)$, and $(c)^m$ means $m$ rows of width $c$.
- **Notation.** $G_r$ is the circuit gamma polynomial and $H_{r,\mathbf e}$ the column monomial, both as in [proofs/03](proofs/03-residue-families.md). $W(f,g)=f'g-fg'$. We write $f\lhd g$ when $W(f,g)\ge0$ on $\mathbb R$. Polynomials are written in $x$, the gamma variable.
- **Machine re-checks.** Entries marked ✔ are re-checked exactly by `check_obstructions()` in [`verify/verify_residue_families.py`](verify/verify_residue_families.py). The other witnesses are taken from the authors' exact-arithmetic search logs.

---

## A. Deletion and contraction invariants

### 1. Deletion interlaces the original
**Tested:** for every block, deleting an element gives $\Gamma_{M\setminus e}$ interlacing $\Gamma_M$, in any orientation. This includes deleting from the last block, from a middle block, or from the bottom block.
**Smallest witness:** shape $((1,1),(3,1))$, $n=6$, deleting from block 2. Then $\Gamma_{M\setminus e}=1$ and $\Gamma_M=2x^2+6x+1$, a degree gap of two. The bottom-block version first fails at the uniform matroid $U_{4,5}$, and the middle-block version at $((1,2),(1,2),(1,1))$, $n=8$, with $\Gamma=1+29x+13x^2$.

### 2. Deletion and contraction interlace
**Tested:** for every block, $\Gamma_{M\setminus e}$ and $\Gamma_{M/e}$ interlace.
**Smallest witness:** shape $((1,1),(3,2))$, $n=7$, block 2. The contraction gives $7x+1$ and the deletion gives $2x^2+6x+1$.

**Variant: bottom-deletion cone.** A further variant asks that $\Gamma_{M\setminus i}$ lie in the cone $\{h: x\Gamma_{M/i}\lhd h\lhd\Gamma_{M/i}\}$ for a bottom element $i$. It fails already at $U_{4,6}$. There $\Gamma_{M\setminus i}=1+6x+2x^2$, $\Gamma_{M/i}=1+7x$, and $W=-1+4x+14x^2$ changes sign. This is the nested form of Xie–Zhang's Remark 4.3, $\Gamma_{m+1,d}\not\lhd\Gamma_{m,d+1}$.

### 3. One deletion increment as an interlacer
**Tested:** the nonzero gamma deletion increment, divided by $x$, interlaces $\Gamma$ of the deletion.
**Smallest witness:** shape $((2,1),(1,1),(1,1))$, $n=7$, block 2. The polynomials are $4x+9$ and $4x^2+9x+1$, with $W=-16x^2-72x-77<0$ on $\mathbb R$.

## B. Per-rank structure

### 4. A universal interlacer per rank, or a uniform-cone decomposition
These were tested together. The smallest witnesses are at rank 4:
- **Pairwise interlacing.** The claim is that all nested $\Gamma$'s of a fixed rank pairwise interlace. It fails for $U_{4,6}$ ($\Gamma=1+16x+7x^2$) against $((2,1),(2,1))$ ($\Gamma=1+9x+4x^2$): $W$ changes sign. Among rank-4 pairs, 3751 of 16,836 do not interlace.
- **Uniform cone.** The claim is that $\Gamma_M$ is a nonnegative combination of uniform $\Gamma$'s of the same rank. It fails at $((2,1),(2,1))$; the linear program is infeasible.
- **Xie–Zhang factorization.** The claim is $\gamma_{M,i}=f_{m,d,i}\,Q_M(i)$ with $\deg Q_M\le m-1$, where $f_{m,d,i}$ is the uniform hypergeometric weight. It fails at $((2,1),(2,1))$, where $\Gamma=1+9x+4x^2$ and $Q(0),Q(1),Q(2)$ are not collinear. It fails on 834 of the 949 informative non-uniform cores.

### 5. Jensen normalization by uniform Jacobi weights
**Tested:** dividing the coefficients of $\Gamma_M$ by the uniform Jacobi coefficients $f_i$ gives a finite multiplier sequence. This was tested with corank-one normalization and with tail-nullity normalization.
**Smallest witness:** shape $((4,1),(2,1))$, $n=8$. The scaled Jensen polynomial $2592x^3+6696x^2+5328x+720$ has exactly one real root, by an exact Sturm count.

## C. Board-growth induction

### 6. Box-by-box induction of $\Gamma_B\lhd G_n$
**Tested:** when one box is added to the board, the increment $D=\Gamma_{B'}-\Gamma_B$ satisfies $D\lhd G_n$. Since $W$ is additive, this would carry $\Gamma_B\lhd G_n$ forward from the empty board.
**Smallest witness:** rank 4, shape $((2,1),(2,1))$, board $(1,0,0)\to(1,1,0)$. Here $G_4=1+6x+2x^2$ and $D=4x+x^2$. Then $W(D,G_4)=4+2x-2x^2$, which is negative at the root $(-6-\sqrt{28})/4$ of $G_4$. This step is **forced**: the only Ferrers chain to $(1,1,0)$ passes through it. So no ordering of box additions rescues the scheme, even though $\Gamma_B\lhd G_n$ holds for all three boards.
**Related failures.** Single-box monotonicity $\Gamma_B\lhd\Gamma_{B'}$ fails in 13,067 of 13,067 steps. The reversed direction fails at the same step: $W=4+2x-7x^2$.

### 7. Motzkin transfer-matrix states interlace
**Tested:** at a fixed prefix and height, the Motzkin dynamic-programming polynomials for different most-recent rook columns interlace pairwise.
**Smallest witness:** shape $((3,1),(1,1),(1,1))$, $n=8$. After step 5, states $(1,1)$ and $(1,2)$ give $24x^2+69x+10$ and $8x^2+27x+3$. Their Wronskian is $-63$ at $0$ and $49$ at $-1$.
**Weaker variant.** Asking only for a common interlacer of all incoming states fails at $((2,1),(2,1))$, with states $2x^2+6x+1$ and $6x^2+x$.

## D. Stability

### 8. Real stability in the rook-column variables ✔
**Tested:** the weighted gamma polynomial is real stable jointly in $x$ and its column weights. Variants tested: column signs reversed, and generating functions in an extra variable $y$ marking the number of full-height columns.
**Smallest witness:** shape $((2,2),)$, $n=4$. The weighted polynomial $1+x(1+y)$ vanishes at $y=i$, $x=(-1+i)/2$, with both in the upper half-plane.
**Other variants.**
- **Reversed signs.** Fails at $((2,1),(1,2))$, $n=6$: $1+x(3-4y_1-2y_2+y_1y_2)$ vanishes at $y_1=y_2=5+i$, $x=(3+4i)/25$.
- **$y$-marked generating functions.** All four orientations $y^t$, $y^{m-t}$, $(-y)^t$, $(-y)^{m-t}$ fail already for one- and two-row zero boards; the authors' log records an exact line witness for each.

## E. The circuit residue condition (1): induction schemes

Condition (1) of [proofs/03](proofs/03-residue-families.md) holds in every case tested. What fails are the natural ways to prove it by induction.

### 9. Fixed placements satisfy (1) individually ✔
**Tested:** a fixed cut, or a fixed set of rook rows, already gives a polynomial with nonnegative residues.
**Smallest witnesses:**
- **Fixed covered cut.** At rank 4, cut 2: $(G_4-G_2^2)/x=x+4$ against $G_4=2x^2+6x+1$, with $W=-2x^2-16x-23<0$.
- **Two fixed marks, including the first cut.** At rank 7, marks $1$ and $6$: $25x^3+20x^2+x$ has a negative residue against $G_7$.

Summing over the admissible placements repairs both. This is the content of Theorems B and E.

### 10. Termwise or monotone residue induction ✔
- **Positivity for each first-return length.** At rank 4 with cutoffs $(1,2)$, the first return at 3 contributes $x$, which has a negative residue against $G_4$.
- **Raising a cutoff.** At rank 6, raising $(1,4)\to(2,4)$ or $(2,3)\to(2,4)$ lowers the residue at the circuit root in $(-11/2,-27/5)$. The increments are $5x^3+33x^2+10x$ and $5x^3+32x^2+6x$. Both have strictly negative residue at that root, so every convex combination of the two parents does too. $(2,4)$ is the first vector that no residue-monotone path of single raises reaches.
- **Cone of the proved families.** At rank 6, $H_{6,(2,4)}=19x+76x^2+16x^3$. The integer functional $12[x]-10[x^2]+33[x^3]$ is $\ge0$ on every single-column polynomial, every consecutive-cutoff polynomial and every fixed-omission $J_k$ of rank 6, but it equals $-4$ on $H_{6,(2,4)}$. So the families of Theorems B–D do not generate the general case at a fixed rank.
- **Exactly one marked zero.** At $r=3$, $\mathbf e=(1,2)$, the polynomial counting paths with exactly one marked zero is $2x$. It has positive residue at a circuit root, so it cannot simply be dropped in the marginal induction.

### 11. Global positivity of the certificate numerators
- **Off the circuit roots.** The claim is that the reduced numerator of $H/(xG_r')$ is positive for all $x<0$. It fails at height 4, rank 5, cutoffs $(2,3,4)$: with $y=-x$, the numerator $-96y^3+17976y^2-2712y+276$ is negative at $y=200$. The exact residue check at the roots still passes.
- **Coefficientwise in $(R,y)$.** The claim is that $(1+4y)^{h-1}N_{\mathbf e}(R,y)$ has all coefficients nonnegative. It fails at height 8, bounds $(1,5,7,8)$, where $[R^0y^1]=-1{,}401{,}998{,}400$. The positive-axis Sturm certificate behind Theorem A still passes.

### 12. Fejér convexity of the spectral prefix
**Tested:** the Chebyshev second differences of the backward spectral polynomial are nonnegative. This is the multi-column analogue of the test $d_k>0$ in Theorem B.
**Smallest witness:** $r=7$, $\mathbf e=(1,3)$. Here $A=(130z^5-137z^3+87z)/40$, and the second differences are $283/320$, $-9/40$, $13/128$. Equation (1) still holds for this vector.
**Termwise variant.** Already at height 2, the first perturbation term has second differences $-1/8$ and $5/32$.

### 13. Operator positivity and total positivity
- **PSD.** The residue in (1) is the $(0,0)$ entry of a transfer-matrix product: a real matrix of the form $I+K$, with $K$ skew-symmetric after diagonal rescaling at the root. The tested statement was that its symmetrization, divided by $\alpha G_r'(\alpha)$, is positive semidefinite. It fails in the smallest possible case: $r=3$, $\mathbf e=(1,2)$, root $\alpha=-1/3$. The residue there is $1/3>0$, but the symmetrized operator has eigenvalue $-1$. The minimum eigenvalue is negative in all 26 cases with $r\le5$. So positivity in (1) is a scalar phenomenon, not an operator inequality.
- **Total positivity.** The residue matrix $R[k,h]=H_{r,(h)}(\alpha_k)/(\alpha_kG_r'(\alpha_k))$ has all entries positive, by Theorem B. But it is not totally nonnegative, nor sign-regular. At $r=6$, roots $\alpha_0<\alpha_1$ and cutoffs $1<3$ give the $2\times2$ minor $\approx-0.00838$. Restricting to the shorter cutoffs fails at $r=7$.

## F. Row-append and column-peeling schemes

For a board $B$ with $r-1$ rows, write $\Gamma(B)=\Gamma(B^-)+x\,q(B)$, where $B^-$ drops the last row. Column peeling expresses $q(B)$ as a sum of $q((B-c)^+,0)$ over $0\le c\le w_{r-1}$.

### 14. Column-peeling interlacing (U1r) ✔
**Tested:** $W\bigl(\Gamma(B'),\,q((B'-c)^+,0)\bigr)\ge0$ for every board $B'$ and every $0\le c\le$ (last width of $B'$). This was proposed as a sufficient condition for a global row-append induction. That induction scheme comes from the authors' working notes and is **not** part of this package.
**Smallest witness found:** $B'=(29)^6$, $c=29$. It was searched in the order (rows, sum of widths), over base boards with widths $\le2$, $m\le9$ rows and $c\le60$. Also:
- for $B'=(c)^m$, the first failing $c$ is: $m=6$: 29, $m=7$: 15, $m=8$: 10, $m=9$: 8, $m=10,11$: 7, $m=12,13$: 6;
- there is no failure for $m\le5$ up to $c=60$.

The script re-checks failure at $(m,c)=(6,29)$ and $(9,8)$, and success at $(6,28)$. The unshifted row-append condition itself, $W(\Gamma(B^-),q(B))>0$, did **not** fail on any board tested. It remains an open conjecture.

### 15. Cone generators and pairwise sequences for the $(t,h)$ array
- **Cone generators.** Write $\Gamma(B''+c)=\sum_t\binom ct\,\Gamma_t(B'')$, where $\Gamma_t$ counts placements with $t$ rooks in the added full-height columns. The claim $\Gamma_t(B'')\rhd q(B'',0)$ for every $t$ fails at $B''=0^6$, $t=5$: $\Gamma_5=8x+76x^2+72x^3$ against $q(0^6,0)=7+70x+105x^2+14x^3$.
- **Interlacing sequences.** The chain $\Gamma(B)\rhd\Gamma(B^-)\rhd q(B)\rhd q(B^-)$ fails at the zero board $(0,0,0)$ (rank 4), where $\Gamma(B^-)=1+3x$ and $q(B)=3+2x$. Pairwise interlacing of the height vector fails at the same board, because of a degree gap of two.
- **Adjacent-height relations.** Relations with $t$-offset $\le-3$ fail; the first offset $-3$ failure needs the tall board $0^{15}$.

---

## Named obstructions without a record

Three further obstructions were named when this package was requested: crossing deformation at rank 41, monomer stability at $(45,45,45)$, and point stability at $(9^9)$. None of them appears in any of the authors' kill logs or notes available for this package. They are **not** included, because no exact witness could be checked.
