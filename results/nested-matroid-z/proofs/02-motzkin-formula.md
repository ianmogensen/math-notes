# The Motzkin and non-nesting rook formula for Schubert matroids

**Status.** This note gives a complete proof of the Motzkin and non-nesting rook formula for the $\Gamma$-polynomial of a loopless, coloop-free Schubert matroid. The formula and the outline of its proof are due to **Per Alexandersson (2026)**. He stated them on his website as a theorem with a proof sketch, citing unpublished notes:
<https://www.symmetricfunctions.com/schubertMatroidZ.htm#schubertMatroidZMotzkin>.
Here we fill in that sketch using only published results, listed as inputs C1–C8 below. Alexandersson's unpublished notes are not used. Nothing here is a new idea: this is a detailed write-up of his sketch.

**Prior and independent work.** The ribbon theorem (Lemma 3 below: every connected ribbon lattice path matroid of rank $r$ has $Z=N_{r+1}$) was proved earlier, and independently, by S. Raj [Raj26] and ProgramComputer [Pro26], both on 25 November 2026. Alexandersson's page cites both proofs in its 26 November update, and both reduce to the cycle by deleting the noncrossing chords. Lemma 3 below takes the same route and dates from 30 November 2026; it should be read as a further write-up of a known result, not a new one. Snake decompositions of lattice path matroid polytopes, as used in Step 2, were studied earlier by Benedetti, Knauer and Valencia-Porras [BKV23].

The argument was written with AI assistance and then put through an adversarial ("hostile") referee pass by a different model. That pass found no broken step, and its five textual errata are already applied below. **It has not been peer reviewed by a human.** See the disclosure in the [README](../README.md).

Only the *unweighted* formula is proved here: every rook has weight one, and the board has row widths $w_j=\lambda_{j+1}-1$. The skew-shape and column-weighted versions on Alexandersson's page are **not** covered.

---

## Notation

Let $\lambda=(\lambda_1\ge\cdots\ge\lambda_n\ge1)$ and put $N=n+\lambda_1$. The **Schubert matroid** $M_\lambda$ on $[N]$ has as bases the sets $\{j_1<\cdots<j_n\}$ with $j_a\ge a+\lambda_1-\lambda_a$.

For $x\in\{0,1\}^N$ put $S_k=x_1+\cdots+x_k$, with $S_0=0$ and $S_N=n$. A basis is then a lattice path $S$ with steps $0$ or $1$. Put $U_k:=\#\{a: a+\lambda_1-\lambda_a\le k\}$. The bases are exactly the paths with $S_k\le U_k$ for all $k$.

**Board.** $B$ is the Ferrers board with rows $j=1,\dots,n-1$, where row $j$ has $w_j=\lambda_{j+1}-1$ boxes. A **non-nesting rook placement** is a set of rooks $(j_1,c_1),\dots,(j_s,c_s)$ with $j_1<\cdots<j_s$ and $c_1>\cdots>c_s$. For a set $E$ of rows, $W_B(E)$ is the number of such placements with every rook in a row of $E$.

**Paths.** $P$ ranges over Motzkin paths of length $n$. Write $h_j(P)$ for the height after step $j$, $U(P)$ for the number of up-steps, and
$E(P)=\{j\in[n-1]: h_j(P)>0\}$. Put
$$\mathrm{Mot}_r(y)=\sum_{P\text{ of length }r} y^{U(P)}=\sum_k\binom r{2k}\mathrm{Cat}_k\,y^k.$$

**Gamma expansion.** For a polynomial $Z$ of degree $n$ that is palindromic, $\Gamma$ is defined by $Z(t)=\sum_i\gamma_i\,t^i(1+t)^{n-2i}$ and $\Gamma(y)=\sum_i\gamma_iy^i$.

**Nested shapes.** We use the shape convention of the [README](../README.md#conventions). A loopless, coloop-free nested matroid of shape $((a_1,c_1),\dots,(a_k,c_k))$ has blocks $B_1,\dots,B_k$, where $B_l$ has size $a_l+c_l$, rank increment $a_l\ge1$ and nullity increment $c_l\ge1$. Order the elements as $B_1,B_2,\dots$. This matroid is $M_\lambda$ with
$$\lambda=(\rho_1^{a_1},\rho_2^{a_2},\dots,\rho_k^{a_k}),\qquad \rho_l=\sum_{l'\ge l}c_{l'}.$$
Write $F_l=B_1\cup\cdots\cup B_l$ and $R_l=a_1+\cdots+a_l$. To see this, take an index $i$ (a position $1\le i\le n$ in $\lambda$) in the $l$-th group. The threshold $i+\lambda_1-\lambda_i$ is at least $|F_{l-1}|+1$, with equality at the first $i$ of the group. So the Schubert condition says exactly $|X\cap F_{l-1}|\le R_{l-1}$ for every $l$, which is the nested independence condition. The board widths are $w_j=\lambda_{j+1}-1$.

## Theorem

> **Theorem (Alexandersson 2026; complete proof below).** For every $\lambda$ as above,
> $$\Gamma_{M_\lambda}(y)=\sum_P y^{U(P)}\,W_B(E(P)),\qquad\text{equivalently}\qquad Z_{M_\lambda}(t)=\sum_P t^{U(P)}(1+t)^{n-2U(P)}\,W_B(E(P)).$$

## Cited inputs (published; not re-proved here)

- **C1 — Valuativity of $Z$.** [FS24] Ferroni–Schröter: Def. 2.11 (matroid subdivision: finite, closed under faces, pairwise intersections are common faces; no regularity is required), Def. 2.13 (weak valuation), Thm. 2.17 (weak ⇔ strong, = Derksen–Fink [DF10] Thm. 3.5), and Thm. 9.3 ($M\mapsto P_M$ and $M\mapsto Z_M$ are valuative invariants). The loop convention is in §9.1.1, the sentence after Thm. 9.1: both invariants are set to zero for matroids with loops.
  Consequence used: for every matroid subdivision $\mathcal S$ of a matroid polytope $P(M)$,
  $$Z_M=\sum_{Q\in\mathcal S^{\rm int}}(-1)^{\dim P-\dim Q}Z_{M_Q},\qquad \mathcal S^{\rm int}=\{Q: Q\not\subseteq\partial P\}.$$
  Here $M_\lambda$ and every member of $\mathcal S^{\rm int}$ are loopless, so the loop convention never enters.
- **C2 — Uniform circuit.** [PXY18] Proudfoot–Xu–Young, Prop. 4.9, numbering of arXiv v1. There $M_d$ is the rank-$d$ uniform matroid on $d+1$ elements, and
  $$Z_{U_{d,d+1}}(t)=N_{d+1}(t):=\sum_i\frac1{d+1}\binom{d+1}{i}\binom{d+1}{i+1}t^i.$$
- **C3 — Deletion formula.** [BV20] Braden–Vysogorets, Thm. 2.8, eq. (6). Their standing hypothesis (§2.1, §2.4) is that $M$ is simple and $e$ is not a coloop. Their $M_{F\cup e}$ is the contraction $M/(F\cup e)$; their notation is the reverse of EPW's. Below it is applied only to a **simple** graphic matroid and a non-coloop $e$.
- **C4 — Basic properties.** [EPW16] for $P$ and [PXY18] for $Z$, both restated in [FS24] §9.1.1 after Thm. 9.1. $P$ and $Z$ are multiplicative on direct sums. $\deg P_N<\operatorname{rk}(N)/2$ if $\operatorname{rk}N>0$. $P$ and $Z$ depend only on the lattice of flats, so they do not change when a loopless matroid is simplified.
- **C5 — Total unimodularity.** [Sch86, Ch. 19]. A matrix whose rows are indicator vectors of intervals of $[N]$ (an interval matrix) is totally unimodular. If $A$ is totally unimodular and $b$ is integral, then $\{x:Ax\le b\}$ is integral.
- **C6 — Lattice path matroids.** [BdMN03] For lattice paths $L\le T$ with the same endpoints, the paths between them are the bases of a matroid $M[L,T]$.
- **C7 — Narayana gamma expansion (Coker's identity).** [Cok03, relation (4.4)]. This location is as stated by Chen–Yan–Yang [CYY], who reprove the identity as their Thm. 2.1, eq. (2.1). It also follows from Simion–Ullman (1991). For the gamma expansion of Narayana polynomials see also Petersen, *Eulerian Numbers* (2015), Ch. 4. The identity is
  $$\sum_{k=1}^{r+1}N(r+1,k)t^{k-1}=\sum_k\binom r{2k}\mathrm{Cat}_k\,t^k(1+t)^{r-2k},$$
  that is, $N_{r+1}(t)=\sum_k\binom r{2k}\mathrm{Cat}_kt^k(1+t)^{r-2k}$ and $\Gamma(N_{r+1})=\mathrm{Mot}_r$.
- **C8 — Matroid polytopes.** [GGMS87] A $0/1$ polytope is a matroid base polytope if and only if every edge is parallel to some $e_i-e_j$. Hence every face of a matroid polytope is a matroid polytope. Standard facts: $P(M_1\oplus M_2)=P(M_1)\times P(M_2)$, and $\dim P(M)=|E|-1$ for connected $M$ with $|E|\ge1$. So $\dim P(M)=|E|-c$ when $M$ has $c$ connected components.

---

## Step 1: polytopes of path sets

Let $lo\le hi$ be integer vectors on $\{0,\dots,N\}$ with $lo_0=hi_0=0$ and $lo_N=hi_N=n$. Put
$$Q(lo,hi)=\{x\in[0,1]^N:\textstyle\sum x=n,\ lo_k\le S_k(x)\le hi_k\}.$$
Every constraint row is an interval row, so $Q(lo,hi)$ is integral by C5. Its vertices are the $0/1$ points, that is, the lattice paths $S$ with $lo\le S\le hi$. Suppose there is at least one such path. The pointwise min and max of these paths are again paths, and every path between them satisfies the bounds. So by C6, $Q(lo,hi)=P(M[\min,\max])$ is a matroid polytope.

Let $P:=P(M_\lambda)=Q(0,U)$. $M_\lambda$ is connected: a nontrivial direct sum of loopless, coloop-free matroids has two incomparable cyclic flats, but the cyclic flats of a nested matroid form a chain. So $\dim P=N-1$, and none of the inequalities $x_i\ge0$, $x_i\le1$, $S_k\le U_k$ ($1\le k\le N-1$) is tight on all of $P$.

## Step 2: the snake subdivision

The hyperplanes $\{S_k=c\}$, for $1\le k\le N-1$ and $c\in\mathbb Z$, cut $P$ into a polyhedral subdivision $\mathcal S$. Its members are the nonempty sets $P\cap A\cap G$, where $G$ is a face of $P$ and $A$ is a closed face of the arrangement. Such an $A$ is a box $\prod_kI_k$, with each $I_k$ a unit interval $[c,c+1]$ or a point $\{c\}$.

Take $A$ a unit box $\prod_k[c_k,c_k+1]$. Then $P\cap A=Q(lo,hi)$ with $lo_k=\max(c_k,0)$ and $hi_k=\min(c_k+1,U_k)$, so it is a lattice path matroid polytope by Step 1. The full-dimensional sets of this form are the maximal members. Every member is a face of a maximal member, so every member is a matroid polytope by C8. Hence $\mathcal S$ is a matroid subdivision of $P$ in the sense of C1 ([FS24] Def. 2.11).

*Erratum E1, already applied.* Not every member is itself some $Q(lo,hi)$. For $\lambda=(2)$, i.e. $U_{1,3}$, the boundary member $\{x_2=0\}=\operatorname{conv}(e_1,e_3)$ is not of that form, because every $Q(lo,hi)$ containing $e_1$ and $e_3$ also contains $e_2$. Interior members are of the form $P\cap A=Q(lo,hi)$ (see below), so nothing later depends on this.

A member $Q$ is **interior** if and only if $Q=P\cap A$ and no defining inequality of $P$ is tight on all of $Q$; this is because a convex subset of $\partial P$ lies in a facet. Equivalently, $M_Q$ has no loops and no coloops, and $S_k$ is not identically $U_k$ on $Q$ for $1\le k\le N-1$.

## Cells and peaks

A **cell path** is an integer sequence $a=(a_0,\dots,a_N)$ such that:

- $a_0=a_1=0$, $a_{N-1}=n-1$ and $a_N=n$;
- every step $a_k-a_{k-1}$ is $0$ or $1$;
- $a_k+1\le U_k$ for $1\le k\le N-1$.

A **peak** of $a$ is a time $\kappa$ with $a_\kappa-a_{\kappa-1}=1$ and $a_{\kappa+1}-a_\kappa=0$, so $2\le\kappa\le N-2$. Its height is $a_\kappa\in[1,n-1]$. For a set $D$ of peaks let
$$R(a,D):=P\cap\{a_k\le S_k\le a_k+1\ (k\notin D),\ S_\kappa=a_\kappa\ (\kappa\in D)\}.$$

### Lemma 1 (ribbons)

> Let $a$ be a cell path and $D$ a set of peaks of $a$. Then $M_{R(a,D)}$ is the direct sum of $|D|+1$ connected *ribbon* lattice path matroids, cut at the times of $D$. The piece between consecutive cut heights $v<v'$ has rank $v'-v$. For $k\notin D$, $\operatorname{proj}_kR(a,D)=[a_k,a_k+1]$. $M_{R(a,D)}$ has no loops and no coloops, and $\dim R(a,D)=N-1-|D|$.

*Proof.* Write $\alpha_k=a_k-a_{k-1}$, so $\alpha_1=0$ and $\alpha_N=1$. A path $S$ with $a\le S\le a+1$ is the same as $d=S-a\in\{0,1\}$ with $d_0=d_N=0$ and $x_k=\alpha_k+d_k-d_{k-1}\in\{0,1\}$.

**Rises and falls.** On a maximal run of $\alpha=0$, $d$ can only rise, at most once. On a run of $\alpha=1$ it can only fall, at most once. So a path is an alternating sequence rise, fall, rise, fall, …. A rise happens in a 0-run. The next fall happens in the same or a later 1-run, and the next rise in a strictly later 0-run.

**Cutting at peaks.** A peak $\kappa$ is the last time of a 1-run that is followed by a 0-run. We have $S_\kappa=a_\kappa$ iff $d_\kappa=0$, which holds iff no rise is pending across $\kappa$. So the constraints at the times of $D$ split the event sequence into independent sequences on the stretches between consecutive cuts. Each stretch has the same form: it begins with a 0-run and ends with a 1-run. The path set is therefore a product: $M_R$ is a direct sum of ribbon lattice path matroids, and the piece between heights $v<v'$ has rank $v'-v$.

**Inside one piece.** Let $k$ be a time that is not an end of the piece. Both $d_k=0$ (no events) and $d_k=1$ occur; the second needs a rise at or before $k$ in a 0-run of the piece and a fall after $k$. So $\operatorname{proj}_k=[a_k,a_k+1]$. For every time $k$ both $x_k=0$ and $x_k=1$ occur, by placing the rise (resp. the fall) at $k$ or not. So there are no loops or coloops.

**Connectivity and dimension.** Each piece is connected, since by Lemma 3 it is the cycle matroid of a 2-connected graph. A matroid with $c$ connected components has a polytope of dimension $N-c$ (C8). ∎

### Lemma 2 (interior faces)

> The map $(a,D)\mapsto R(a,D)$ is a bijection from pairs (cell path $a$, $D\subseteq$ peaks$(a)$) onto $\mathcal S^{\rm int}$. Moreover $\operatorname{codim}R(a,D)=|D|$, and the cut heights are $\{a_\kappa:\kappa\in D\}$.

*Proof.*

**$R(a,D)$ is an interior member.** $R(a,D)=P\cap A$ for the box $A=\prod I_k$, with $I_k=[a_k,a_k+1]$ or $\{a_\kappa\}$. It is interior by Step 2 and Lemma 1: there are no loops or coloops, $S_k\le a_k+1\le U_k$, and $S_\kappa=a_\kappa<U_\kappa$ because $a_\kappa+1\le U_\kappa$.

**Injective.** By Lemma 1 the projections of $R(a,D)$ are the $I_k$, and these determine $a$ and $D$.

**Surjective.** Let $Q=P\cap A$ be interior, and let $I_k:=\operatorname{proj}_kQ$, an integer interval of length at most 1. Let $K=\{k: I_k\text{ is a point}\}$.

- No two consecutive times lie in $K$, since otherwise some $x_k$ would be constant. Also $1,N-1\notin K$, because $S_0=0$ and $S_N=n$.
- Take $\kappa\in K$ with $I_\kappa=\{v\}$. Then $x_\kappa$ and $x_{\kappa+1}$ are not constant. So $S_{\kappa-1}$ takes both values $v-1$ and $v$, and $S_{\kappa+1}$ takes both values $v$ and $v+1$.
- Define $a_k=\min I_k$ for $k\notin K$, and $a_\kappa=v$ for $\kappa\in K$.
- Take consecutive times $k-1,k\notin K$. A vertex with $S_{k-1}=a_{k-1}+1$ forces $a_k+1\ge a_{k-1}+1$. A vertex with $S_k=a_k+1$ forces $a_{k-1}+1\ge a_k$. Together with the values next to $K$, this shows:
  - $a$ has steps in $\{0,1\}$;
  - $a_1=0$ and $a_{N-1}=n-1$;
  - every $\kappa\in K$ is a peak of $a$ (a step 1, then a step 0).
- $a_k+1\le U_k$: for $k\notin K$, the value $a_k+1$ is attained in $Q\subseteq P$. For $\kappa\in K$, $a_\kappa=v<U_\kappa$, since $S_\kappa$ is not identically $U_\kappa$ on the interior face $Q$.

So $a$ is a cell path, and $Q\subseteq R(a,K)$ by construction. Conversely $R(a,K)=P\cap\prod I_k\subseteq P\cap A=Q$, since $I_k$ lies inside the $k$-th interval of $A$. Hence $Q=R(a,K)$. The codimension and cut heights come from Lemma 1. ∎

### Lemma 3 (ribbon theorem)

> Let $L$ be a connected ribbon lattice path matroid of rank $r$. That is, $L$ is the path set $a\le S\le a+1$ on $[N]$ with $a_1=0$ and $a_{N-1}=r-1$, so $S$ takes two values at every interior time. Then $Z_L=N_{r+1}$.

*Proof.*

**$L$ is a graphic matroid.** Let the runs of $\alpha$ be $0^{p_1}1^{q_1}\cdots0^{p_s}1^{q_s}$, all exponents at least 1, so $r=q_1+\cdots+q_s$. The elements of the $i$-th 0-run are pairwise parallel, since there is at most one rise per run; call this class $u_i$. Let $V_i$ be the $i$-th 1-run.

Define the **fan graph** $G_a$:
- vertices: a hub $h$ and vertices $y_0,\dots,y_{s-1}$, with $y_s:=h$;
- spokes: $u_i=hy_{i-1}$, with one parallel copy for each element of the $i$-th 0-run;
- paths: a path $V_i$ from $y_{i-1}$ to $y_i$ with $q_i$ edges.

$G_a-h$ is a path, so every cycle passes through $h$. The cycles are therefore
$$C_{i,j}=\{u_i,u_j\}\cup V_i\cup\cdots\cup V_{j-1}\qquad(1\le i<j\le s+1),$$
with $u_{s+1}:=\emptyset$.

In $L$, a set $X$ is independent iff some alternating rise/fall sequence has its rises at all the $u_i$ in $X$ and its falls outside $X$. Let $I=\{i:u_i\in X\}$. Such a sequence exists iff, between consecutive elements $i<i'$ of $I$ and after the last one, some $V_k$ with $i\le k<i'$ is not contained in $X$. That is, iff $X$ contains no $C_{i,j}$. So $L=M(G_a)$.

**$L$ is connected (erratum E3, already applied).** $u_1\cup V_1\cup\cdots\cup V_s$ is a Hamiltonian cycle of $G_a$. So for $r\ge2$ the loopless graph $G_a$, which has $r+1\ge3$ vertices, is 2-connected, and $M(G_a)$ is connected by Whitney's theorem. For $r=1$, $G_a$ is a bundle of $p_1+1\ge2$ parallel edges, and $L=U_{1,p_1+1}$ is connected. This is the connectivity used in Lemma 1.

**Deleting chords does not change $Z$.** Simplify first: identify the parallel spokes, and also $u_s$ with $V_s$ when $q_s=1$. Call a spoke $e=u_i=hy_{i-1}$ a **chord** when $i\ge2$ and $y_{i-1}$ has degree at least 3. Then $G=G_1\cup G_2$ with $G_1\cap G_2=\{e,h,y_{i-1}\}$, and $e$ lies on a cycle of each side ($C_{i-1,i}$ and $C_{i,i+1}$ respectively).

Let $F$ be such that $F$ and $F\cup e$ are flats. Contracting $e$ makes $G$ a 1-sum, so
$$M/(F\cup e)=M(G_1)/(F_1\cup e)\oplus M(G_2)/(F_2\cup e).$$
Suppose the first summand had rank 0. Then $F_1\cup e=E(G_1)$, a flat spanning $G_1$, so $e\in\operatorname{cl}(E(G_1)-e)=\operatorname{cl}(F_1)$. This contradicts $e\notin F=\operatorname{cl}F$. So both summands have positive ranks $s_1,s_2$. By C4,
$$\deg P_{M/(F\cup e)}\le\frac{s_1-1}2+\frac{s_2-1}2<\frac{s_1+s_2-1}2,$$
so the top-allowed coefficient $\tau(M/(F\cup e))$ is zero. Then C3, applied to the simple matroid $M(G)$ and the non-coloop $e$, gives $Z_{M(G)}=Z_{M(G-e)}$.

**Conclusion.** $G-e$ is again a simple fan of the same kind ($V_{i-1}$ and $V_i$ merge). Delete all chords this way. What remains is the cycle $u_1V_1\cdots V_s$ of length $r+1$, i.e. $U_{r,r+1}$, and C2 gives $N_{r+1}$.

*Erratum E2, already applied.* For $r=1$ the simplification has already merged $u_1$ with $V_1$, leaving a single edge, $U_{1,1}$. It has the same lattice of flats as $U_{1,2}$, so by C4 its $Z$ is $1+t=N_2$ as well. ∎

### Lemma 4 (cells are partitions inside $B$; peaks are corners)

> For $1\le j\le n-1$, let $\xi_j$ be the $x$-coordinate (time minus height) of the step of $a$ from height $j-1$ to $j$, and put $\eta_j:=\lambda_1-\xi_j$. Then $a\mapsto\eta$ is a bijection from cell paths onto partitions $\eta\subseteq B$, i.e. $\eta_1\ge\cdots\ge\eta_{n-1}\ge0$ with $\eta_j\le w_j$. Under it, the peak heights of $a$ are exactly the corner rows $C(\eta)=\{j:\eta_j>\eta_{j+1}\}$, with $\eta_n:=0$.

*Proof.*

- $a+1$, with first step N and last step E, is a lattice path. The condition $a_k+1\le U_k$ for all $k$ says it is a basis.
- Its $(j+1)$-st N-step is at time $\xi_j+j$. The basis condition puts this at time at least $j+1+\lambda_1-\lambda_{j+1}$, i.e. $\eta_j\le\lambda_{j+1}-1=w_j$.
- $\xi$ is nondecreasing, i.e. $\eta$ is nonincreasing. The bounds $\xi_1\ge1$ and $\xi_{n-1}\le\lambda_1$ hold automatically.
- The step to height $v$ is followed by an E-step iff $\xi_{v+1}>\xi_v$, i.e. iff $\eta_v>\eta_{v+1}$. Here $\xi_n:=\lambda_1$ accounts for the forced last N-step. ∎

**Rook placements and partitions.** Every rook has weight one. Let $\eta_j$ be the column of the first rook in a row $\ge j$, or 0 if there is none. This is a bijection from non-nesting placements on $B$ onto partitions $\eta\subseteq B$, under which the rook rows are exactly $C(\eta)$. This uses the Ferrers property: $w$ is nonincreasing. Hence
$$W_B(E)=\#\{\eta\subseteq B: C(\eta)\subseteq E\}.$$

## Proof of the theorem

All members of $\mathcal S$ have rank $n$, and $\Gamma$ is $\mathbb Q$-linear in $Z$ at fixed rank. So C1 also holds for $\Gamma$. By Lemmas 2, 1 and 3, together with C4 (multiplicativity) and C7,
$$
\begin{aligned}
\Gamma_{M_\lambda}
&=\sum_{(a,D)}(-1)^{|D|}\prod_{\text{pieces}}\mathrm{Mot}_{\rm rank}
 =\sum_{(a,D)}(-1)^{|D|}\sum_{P:\ h_v(P)=0\ \forall v\in{\rm ht}(D)}y^{U(P)}\\
&=\sum_Py^{U(P)}\sum_a\ \sum_{D\subseteq{\rm peaks}(a),\ {\rm ht}(D)\subseteq Z(P)}(-1)^{|D|}
 =\sum_Py^{U(P)}\,\#\{a:{\rm ht}({\rm peaks}(a))\cap Z(P)=\emptyset\}.
\end{aligned}
$$
Here $Z(P)=[n-1]\setminus E(P)$. The product of $\mathrm{Mot}$ over the pieces counts the Motzkin paths of length $n$ that return to 0 at the cut heights. The collapse of the alternating sum uses that the peak heights of $a$ are distinct. By Lemma 4 the last count is $\#\{\eta\subseteq B:C(\eta)\subseteq E(P)\}=W_B(E(P))$. ∎

---

## Machine checks

`verify/verify_motzkin_formula.py` is an independent implementation, written by the referee, that shares no code with the authoring scripts. It checks:

| Check | Statement | Default run | `--full` (referee's run) |
|---|---|---|---|
| R1 | brute-force $Z(M_\lambda)$, from the lattice of flats and the KL recursion, equals the right-hand side of the theorem | every $\lambda$ with $N\le 10$ | every $\lambda$ with $N\le11$, plus 80 random $\lambda$ with $N\le13$ (1103/1103) |
| R2 | every connected ribbon is a connected matroid with $Z=N_{r+1}$ (Lemma 3) | $N\le 10$ | $N\le12$ (1024/1024) |
| R3 | every (chord, $F$) pair of the simplified fan graph has $\tau=0$ and at least 2 positive-rank components | $N\le 10$ | $N\le11$ (10,410 pairs) |
| R4 | brute-force enumeration of all boxes, deduplicated by vertex set; the interior faces equal the $R(a,D)$, codim $=\lvert D\rvert$, and the signed valuation sum equals $Z(M_\lambda)$ | $N\le7$ | $N\le9$ (254/254 $\lambda$, 5708 interior faces) |
| C7 | $\Gamma(N_{r+1})=\mathrm{Mot}_r$ | $r\le200$ | $r\le200$ |

The machine checks are finite. The all-parameter statement rests on the written proof.

## References

- [Ale26] P. Alexandersson, *Z-polynomials of Schubert matroids*, web page, 2026. <https://www.symmetricfunctions.com/schubertMatroidZ.htm>
- [BKV23] C. Benedetti, K. Knauer, J. Valencia-Porras, On lattice path matroid polytopes: alcoved triangulations and snake decompositions, [arXiv:2303.10458](https://arxiv.org/abs/2303.10458).
- [BdMN03] J. Bonin, A. de Mier, M. Noy, Lattice path matroids: enumerative aspects and Tutte polynomials, *J. Combin. Theory Ser. A* 104 (2003).
- [BV20] T. Braden, A. Vysogorets, Kazhdan–Lusztig polynomials of matroids under deletion, *Electron. J. Combin.* 27 (2020) P1.17, [arXiv:1909.09888](https://arxiv.org/abs/1909.09888).
- [Cok03] C. Coker, Enumerating a class of lattice paths, *Discrete Math.* 271 (2003) 13–28.
- [CYY] W. Y. C. Chen, S. H. F. Yan, L. L. M. Yang, Weighted 2-Motzkin paths, [arXiv:math/0410200](https://arxiv.org/abs/math/0410200).
- [DF10] H. Derksen, A. Fink, Valuative invariants for polymatroids, *Adv. Math.* 225 (2010).
- [EPW16] B. Elias, N. Proudfoot, M. Wakefield, The Kazhdan–Lusztig polynomial of a matroid, *Adv. Math.* 299 (2016).
- [FS24] L. Ferroni, B. Schröter, Valuative invariants for large classes of matroids, *J. London Math. Soc.* 110(3) (2024) e12984, [arXiv:2208.04893](https://arxiv.org/abs/2208.04893).
- [GGMS87] I. M. Gelfand, R. M. Goresky, R. D. MacPherson, V. V. Serganova, Combinatorial geometries, convex polyhedra, and Schubert cells, *Adv. Math.* 63 (1987).
- [PXY18] N. Proudfoot, Y. Xu, B. Young, The Z-polynomial of a matroid, *Electron. J. Combin.* 25 (2018), [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
- [Pro26] ProgramComputer, The ribbon matroid conjecture, proof write-up with partial Lean verification, open-math-research repository, 2026 (as cited on [Ale26]).
- [Raj26] S. Raj, Outerplanarity from the Z-polynomial of a graphic matroid, working draft, 2026 (as cited on [Ale26]).
- [Sch86] A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986.
