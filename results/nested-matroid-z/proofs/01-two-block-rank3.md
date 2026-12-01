# Two-block nested matroids with first-block rank two or three

**Status.** This note proves real-rootedness of $Z_M$ for two infinite families of two-block nested matroids. In both, the first block has rank two or three, and the rank, the tail size and both nullities are unbounded. It also proves the three-block corollaries that follow by parallel-class reduction. The proofs are pure closed-form algebra: a deletion formula, an Euler-operator identity, residue signs of Poisson transforms, and a multiplier-sequence transfer. They do **not** use the Motzkin formula of [02](02-motzkin-formula.md).

The proofs were written with AI assistance and passed an adversarial referee audit by a different model, with only citation repairs required; those repairs are applied below. **They have not been peer reviewed by a human.** See the disclosure in the [README](../README.md).

The full nested-matroid conjecture remains **open**.

**Conventions.** A shape $((a_1,c_1),\dots,(a_k,c_k))$ lists, for each block, its rank increment $a_i$ and its nullity increment $c_i$; the block has $a_i+c_i$ elements. $\Gamma_M$ is the gamma polynomial of $Z_M$: $Z_M(t)=\sum_i\gamma_it^i(1+t)^{r-2i}$ and $\Gamma_M(x)=\sum_i\gamma_ix^i$. If $\Gamma_M$ has only negative real zeros, then $Z_M$ is real-rooted: every negative root $x_0$ gives the real quadratic factor $t^2+(2-1/x_0)t+1$.

**Accepted baseline results.**
- The uniform case: [Xie–Zhang, Theorem 1.3](https://arxiv.org/abs/2609.07636).
- Coloops multiply $Z$ by $(1+t)$, and parallel elements do not change $Z$, because $Z$ depends only on the lattice of flats.
- The Braden–Vysogorets deletion formula.

[Braden and Vysogorets](https://arxiv.org/abs/1909.09888) state their deletion formula (Theorem 2.8: eq. (5) for $P$, eq. (6) for $Z$) under the standing hypothesis that $M$ is **simple**, for an element $e$ that is **not a coloop**. In their notation $M_{F\cup e}$ is the contraction $M/(F\cup e)$. Every matroid to which the formula is applied below satisfies both hypotheses:
- Each one either is uniform or has subset rank $\min(r,\min(u,k)+v)$ with $k\in\{2,3\}$, and its rank is at least 3. So every pair of elements has rank $\min(r,2)=2$, and there are no loops and no parallel elements.
- The deleted element always lies in a first block of size at least $k+1$, or in a uniform matroid of positive corank, so it is not a coloop.

---

## 1. Two blocks with first-block rank two

> **Theorem 1.** Let $r\ge3$, $s\ge1$ and $b\ge1$. Let $M$ have disjoint blocks $D,A$ of sizes $2+b$ and $r+s-2$. Its bases are the $r$-subsets containing at most two elements of $D$. Then $\Gamma_M$ has only negative real zeros, and $Z_M$ is real-rooted. In shape notation these are all shapes $((2,b),(r-2,s))$.

### 1.1 The deletion correction

Write $G_{s,r}=\Gamma_{U_{r,r+s}}$ and let $G_{0,r}=1$. For $s\ge1$, let $D_{s,r}$ be the change in gamma when the size of the rank-two block increases by one, starting from size two. This change does not depend on the size of the block. Explicitly, with $\theta=x\,d/dx$,
$$
\Gamma_M=G_{s,r}+bD_{s,r},\qquad
D_{s,r}=\frac{2\theta+s-1}{r+s-1}\bigl(G_{s,r}-G_{s-1,r}\bigr).
\tag{1}
$$

**Which flats pair up.** A set with $u$ elements in $D$ and $v$ elements in $A$ has rank $\min(r,\min(u,2)+v)$. Choose $e\in D$ with $|D|\ge3$. Below full rank a flat contains zero, one, or all of the elements of $D$. The pairs $F,F\cup\{e\}$ of flats in the deletion formula are exactly the choices $F\subseteq A$ of size $j\le r-2$:
- Adding $e$ to a set with one element of $D$ would force the rest of $D$ into its closure.
- A set with no elements of $D$ and $j=r-1$ would reach full rank on adjoining $e$, with other elements still outside it.

**The terms of the correction.** For each eligible $F$, the restriction $M|F$ is free of rank $j$. In $M/(F\cup\{e\})$, the remaining elements of $D$ form a parallel class. Keeping one representative gives the uniform matroid of rank $r-j-1$ and corank $s$. So the correction from [Braden–Vysogorets, Theorem 2.8, eq. (6)](https://arxiv.org/abs/1909.09888), applied to the simple matroid $M$ and the non-coloop $e$ and written in gamma coordinates, has coefficients
$$
[x^h]D_{s,r}=\binom{r+s-2}{r-2h}\,\tau\bigl(U_{2h-1,\,2h-1+s}\bigr),\qquad 1\le h\le\lfloor r/2\rfloor.
$$
Here $\tau$ is the top-allowed KL coefficient in odd rank, and it is zero in even rank.

**Comparison with the uniform case.** The same deletion formula for $U_{r,r+s}$ gives $[x^h](G_{s,r}-G_{s-1,r})$ with $\binom{r+s-2}{r-2h}$ replaced by $\binom{r+s-1}{r-2h}$. The ratio of the two is $(2h+s-1)/(r+s-1)$. When $|D|=2$ the constraint on $D$ is redundant, and the matroid is uniform of corank $s$. This proves (1).

### 1.2 Common Euler operator

For $j\ge0$, write $(y)_j=y(y+1)\cdots(y+j-1)$, with $(y)_0=1$. Put
$$
f_i=\frac{r!}{(r-2i)!\,i!\,(i+s)!},\qquad
N(y)=\sum_{j=0}^{s-1}(s-j)!\binom{r+s}{j}(y)_j,\qquad
C(y)=(2y+s-1)(y)_{s-1}.
$$

**Uniform coefficients.** By [Xie–Zhang, Proposition 2.1, eq. (2.2), with $N$ defined in (2.1)](https://arxiv.org/html/2609.07636v1#S2.SS1), $[x^i]G_{s,r}=f_iN(i)$. Here $N=N_{s,r}$ is their $N_{m,d}$, with $m$ the corank and $d$ the rank.

**Uniform increment.** In the same normalization, the coefficient of $x^i$ in $G_{s,r}-G_{s-1,r}$ is $f_i\binom{r+s-1}{s-1}(i)_{s-1}$ for $s\ge2$. This follows from their corank recursion (2.3),
$$N_{m+1,d}=(y+m+1)N_{m,d}+\binom{m+d}{m}(y)_m,$$
with $m=s-1$ and $d=r$, because the coefficient of $x^i$ in $G_{s-1,r}$ is $f_i(i+s)N_{s-1,r}(i)$. For $s=1$ the formula is needed only for $i>0$, because the operator $2\theta$ kills the constant term.

Equation (1) now gives
$$
\Gamma_M(x)=\sum_{i=0}^{\lfloor r/2\rfloor} f_i\bigl(N(i)+\lambda C(i)\bigr)x^i,
\qquad
\lambda=b\frac{\binom{r+s-1}{s-1}}{r+s-1}.
\tag{2}
$$

### 1.3 Positive residues for the Poisson transforms

Let $\mathcal T$ be the Poisson transform, which sends the falling factorial $y(y-1)\cdots(y-j+1)$ to $z^j$. Set $A=\mathcal T[(y)_s]$, $B=\mathcal T[C]$ and $U=\mathcal T[N]$.

**The identity (3).**
$$
B=A+\frac{z}{s}A'.
\tag{3}
$$
This follows from three facts:
- $C(y)=(y)_s+y(y)_{s-1}$;
- $(y)_s-(y-1)_s=s(y)_{s-1}$;
- the Poisson-transform identity $\mathcal T[y(Q(y)-Q(y-1))]=z(\mathcal T[Q])'$ ([Xie–Zhang, eq. (3.10)](https://arxiv.org/html/2609.07636v1#S3.SS2), in the proof of their Lemma 3.3).

**The case $s=1$.** Here $U=1$ and $B=2z$.

**The zeros of $A$ and $B$ ($s\ge2$).** By [Xie–Zhang, Lemma 3.1](https://arxiv.org/html/2609.07636v1#S3.SS1), $A=(s-1)!\,zL_{s-1}^{(1)}(-z)$. The zeros $0<a_1<\cdots<a_{s-1}$ of $L_{s-1}^{(1)}$ are positive and simple ([NIST DLMF §18.16(iv)](https://dlmf.nist.gov/18.16.iv), eq. (18.16.9); this is the source Xie–Zhang cite in their §3.2). Since $L_{s-1}^{(1)}(0)=s\ne0$, $A$ has simple zeros at $0$ and at each $-a_i$. Equation (3) gives
$$
\frac{B}{A}=1+\frac1s+\frac{z}{s}\sum_{i=1}^{s-1}\frac{1}{z+a_i},\qquad
\left(\frac{B}{A}\right)'=\frac1s\sum_{i=1}^{s-1}\frac{a_i}{(z+a_i)^2}>0.
\tag{4}
$$
The one-sided limits in (4) give one zero of $B/A$ between each pair of consecutive negative poles. There is one more zero in $(-a_1,0)$: the limit at $-a_1$ from the right is $-\infty$, and the value at zero, after cancellation, is $1+1/s$. These zeros are simple, and they are all $s-1$ nonzero zeros of $B$. The remaining zero of $B$ is a simple zero at $0$, with $B'(0)=(1+1/s)A'(0)>0$.

**Residue expansion of the basis.** Use the basis $R_j(y)=(y)_s/(y+j)$ for $0\le j\le s-1$, and write $S_j=\mathcal T[R_j]$.
- The coefficients of $N$ in this basis are $(s-j)\binom{r+j-1}{j}>0$. This is [Xie–Zhang, Proposition 3.2, eq. (3.4)](https://arxiv.org/html/2609.07636v1#S3.SS2), where the coefficients are written $(m-j)(d)_j/j!$ under the hypothesis $m\ge2$, i.e. $s\ge2$.
- $S_0/A$ has residue $1/s$ at each of its poles, so $S_0/A=A'/(sA)$.
- For each $j\ge1$,
$$
\frac{S_j(z)}{A(z)}=\sum_{i=1}^{s-1}\frac{c_{i,j}}{z+a_i},
\quad 0<c_{1,j}\le\cdots\le c_{s-1,j}.
$$
These are the interpolation and residue results of [Xie–Zhang, Proposition 3.2 and Lemma 3.3](https://arxiv.org/html/2609.07636v1#S3.SS2), stated there for $m\ge2$, i.e. $s\ge2$. Xie–Zhang call the residues $b_{i,j}$, so $c_{i,j}=b_{i,j}$ and $a_i=x_i$. Their Lemma 3.3 gives $b_{i,1}=1/(m-1)$ for all $i$, and strict increase in $i$ for $j\ge2$; this implies the weak monotonicity used here.

**Signs at the negative zeros of $B$.** Let $w$ be a negative zero of $B$.
- By (3), $S_0(w)/A(w)=-1/w>0$.
- By (4), $\sum_i1/(w+a_i)=-(s+1)/w>0$.
- For $j\ge1$, choose $c>0$ between the weights $c_{i,j}$ of the negative and the positive denominators, in order of increasing $i$; if all denominators are positive, take the minimum weight. Each quotient $(c_{i,j}-c)/(w+a_i)$ is nonnegative. Therefore $S_j(w)/A(w)\ge c\sum_i1/(w+a_i)>0$.
- The positive expansion of $N$ now gives $U(w)/A(w)>0$.
- By (4), the residue of $U/B$ at $w$, which equals $(U(w)/A(w))/(B/A)'(w)$, is positive.

At zero the residue is also positive, since $U(0)=s!$ and $B'(0)>0$.

**Zeros of $U+\lambda B$.** The quotient $U/B$ is proper and has only simple poles, all with positive residues. So $U+\lambda B$ has at least one zero between each pair of consecutive zeros of $B$. For $\lambda>0$, $\lambda+U/B$ tends to $\lambda$ at $-\infty$ and to $-\infty$ just left of the leftmost pole, which gives one more negative zero. That makes $s$ zeros for $\lambda>0$ and $s-1$ for $\lambda=0$, which is the full degree in each case. For $s=1$ the same conclusion follows directly from $1+2\lambda z$.

### 1.4 Transfer to gamma

Put $F=N+\lambda C$. The exponential generating function of the sequence $F(i)$ is $e^z(U+\lambda B)$. So the Jensen polynomials of this sequence are real-rooted, by Jensen's theorem. For $\lambda\ge0$, $F(i)>0$ for every integer $i\ge0$, so every Jensen polynomial has negative zeros.

The finite multiplier-sequence criterion then allows coefficientwise multiplication by $F(i)$ on $H=\sum_{i=0}^{\lfloor r/2\rfloor}f_ix^i$. This polynomial has negative real zeros by the Jacobi result of Xie–Zhang. Applying the criterion to $H$ and using (2) shows that $\Gamma_M$ is real-rooted. Its coefficients are positive, so its zeros are negative. The gamma change of variables gives the conclusion for $Z_M$. The results used are [Xie–Zhang, Lemma 2.3 and Theorems 2.5–2.6](https://arxiv.org/html/2609.07636v1#S2). ∎

The sign argument works for every real $\lambda\ge0$ in (2).

### 1.5 Corollaries by parallel-class reduction

> **Corollary 1.1.** The conjecture holds for every shape $((1,a),(1,b),(q,s))$ with $a,b,q,s\ge1$.

All elements of the first block are parallel; keep one representative. The rank-one constraint on that singleton is then automatic, and the next cumulative rank constraint is two. The resulting shape is $((2,b),(q,s))$, which Theorem 1 covers. Parallel deletion preserves $Z$.

> **Corollary 1.2.** Every two-block shape $((1,a),(q,s))$ has real-rooted $Z$.

Keep one representative of the first block. What remains is the uniform matroid of rank $q+1$ and corank $s$, since its only proper prefix constraint was the rank-one constraint on that singleton. The accepted uniform result covers it.

---

## 2. Two blocks with first-block rank three and arbitrary tail nullity

> **Theorem 2.** Every shape $((3,b),(r-3,s))$ with $r\ge4$, $b\ge1$ and $s\ge1$ has a real-rooted $Z$-polynomial. More precisely, $\Gamma_M$ has only negative real zeros.

### 2.1 The rank-three deletion correction

Keep the notation $G_{s,r}$, $f_i$, $N$, $C$ of §1. Set $p(y)=(y)_{s-1}$, so that $C(y)=(2y+s-1)p(y)$, and define
$$
C_1(y)=(2r+s-2-2y)C(y),\qquad
C_2(y)=p(y)\bigl(-y^2+(2r-3)y+(r-2)(s-1)\bigr).
$$
The goal of this subsection is the coefficient formula
$$
\Gamma_M(x)=\sum_{i=0}^{\lfloor r/2\rfloor}f_i F(i)x^i,\qquad
F=N+\frac{\binom{r+s-1}{s-1}}{(r+s-1)(r+s-2)}\left(bC_1+\binom{b+1}{2}C_2\right).
\tag{5}
$$

**Two KL coefficients.** For $h\ge2$ put $\tau_h=[t^{h-1}]P_{U_{2h-1,2h-1+s}}$ and $\kappa_h=[t^{h-2}]P_{U_{2h-2,2h-2+s}}$, and put $\tau_1=1$. The uniform KL formula gives
$$
\tau_h=\frac{1}{h}\binom{2h+s-1}{h-1}\binom{h+s-2}{s-1},\qquad
\kappa_h=\frac{\binom{2h+s-2}{h-2}}{h}
\left(h\binom{h+s-3}{s-1}+(h-2)\binom{h+s-3}{s-2}\right).
$$
A binomial coefficient with negative lower index is zero.

These two expressions come from summing $\binom{h-2+j}{j}$ (odd rank) and $(h+j)\binom{h-3+j}{j}$ (even rank) over $0\le j<s$. In rank two, i.e. $h=2$ in the even formula, the constant KL coefficient is one. The source is the manifestly positive formula of [Gao, Lu, Xie, Yang and Zhang, The Kazhdan–Lusztig polynomials of uniform matroids, Theorem 1.4](https://arxiv.org/abs/1806.10852):
$$c^i_{m,d}=\frac{1}{d-i}\binom{d+m}{i}\sum_{h=0}^{m-1}\binom{d-i+h}{h+i+1}\binom{i-1+h}{h}.$$
Here $U_{m,d}$ has corank $m$ and rank $d$. Specialize at $m=s$, $d=2h-1$, $i=h-1$ for $\tau_h$, and at $m=s$, $d=2h-2$, $i=h-2$ for $\kappa_h$. (Their Theorem 1.3 is the alternating-sum formula.)

**Top KL coefficient of the rank-two family.** Take a first block of rank two at total rank $2h-1$, and write its top KL coefficient as $\tau_h+b\eta_h$. The KL part of the deletion formula gives
$$\eta_h=(2h+s-3)\tau_{h-1}-\kappa_h\qquad(h\ge2).$$
- The paired flats described in §1.1 are free. To contribute at degree $h-1$, the paired flat must have rank one, and there are $2h+s-3$ such choices outside the first block.
- The negative term $-tP_{M/e}$ contributes $-\kappa_h$, because the residual first block is parallel.

For $h=1$ set $\eta_1=0$. The binomial formulas above simplify to
$$
\frac{\eta_h}{\tau_h}=\frac{(h-1)(3h+2s-2)}{(2h+s-1)(2h+s-2)}.
\tag{6}
$$

**Deleting from a first block of rank three.** Now let the first block have rank three and size $3+b$, and delete one of its elements $e$. A paired flat $F$ contains $u=0$ or $1$ first-block elements and $v$ tail elements, with $u+v\le r-2$. These conditions follow from the subset rank $\min(r,\min(u,3)+v)$. The restriction to $F$ is free.
- For $u=0$, the contraction by $F\cup\{e\}$ is the rank-two first-block family with the same $b,s$, or a rank-one uniform matroid when the residual rank is one.
- For $u=1$, the remaining first-block elements are parallel. Keeping one representative gives the uniform matroid of rank $r-u-v-1$ and corank $s$.

**The increment ratio.** For $h\ge1$, put $j=r-2h$. The gamma coefficient added at degree $h$ is therefore
$$
\binom{r+s-3}{j}(\tau_h+b\eta_h)+(b+2)\binom{r+s-3}{j-1}\tau_h.
$$
The corresponding uniform increment $[x^h](G_{s,r}-G_{s-1,r})$ is $\binom{r+s-1}{j}\tau_h$. Divide by it. The two binomial ratios have numerators $(2h+s-1)(2h+s-2)$ and $(2h+s-1)(r-2h)$, over the common denominator $(r+s-1)(r+s-2)$. Using (6), the numerator of the ratio of increments is
$$
(2r+s-2-2h)(2h+s-1)+b\bigl(-h^2+(2r-3)h+(r-2)(s-1)\bigr).
$$

**Summing the increments.** The uniform increment at $h\ge1$ is $f_h\binom{r+s-1}{s-1}(h)_{s-1}$, as in (2). Sum the single-element increments starting from first-block size three, where the matroid is uniform; this gives (5). Both corrections vanish at index zero.

### 2.2 Residue signs for the two corrections

Use the same $A=\mathcal T[(y)_s]$, $B=\mathcal T[C]$ and $U=\mathcal T[N]$ as in (3)–(4), and let $\phi=B/A$. At each nonzero zero $w$ of $B$ we have $w<0$, $A(w)\ne0$ and $\phi'(w)>0$.

**The correction $C_1$.** Differentiating the exponential generating function gives $\mathcal T[yQ]=z(\mathcal T[Q]+(\mathcal T[Q])')$. Since $C_1=(2r+s-2-2y)C$, the residue of $\mathcal T[C_1]/B$ at $w$ is $-2w>0$.

**The correction $C_2$.** The polynomial identities
$$
4C_2=(-2y+4r+s-7)C-(s^2-1)p,\qquad
B=2A-(s-1)\mathcal T[p]
$$
imply that the residue of $\mathcal T[C_2]/B$ at $w$ is
$$
-\frac{w}{2}-\frac{s+1}{2\phi'(w)}.
\tag{7}
$$
For $s\ge2$, put $P=A/z$. The reflected Laguerre equation gives $zP''+(2+z)P'-(s-1)P=0$ ([NIST DLMF, Table 18.8.1, row 8](https://dlmf.nist.gov/18.8.T1)). At $w$, the equation $\phi(w)=0$ gives $P'(w)/P(w)=-(s+1)/w$. Substitute these into the derivative of $\phi=1+1/s+zP'/(sP)$:
$$
\phi'(w)=\frac{1}{s}\left(s-1-(1+w)\frac{P'(w)}{P(w)}-w\left(\frac{P'(w)}{P(w)}\right)^2\right)=2-\frac{s+1}{w}.
$$
So (7) equals $-w/\phi'(w)>0$.
- For $s=1$, $B=2z$ and there are no nonzero poles.
- For every $s$, $\mathcal T[C_1]$ and $\mathcal T[C_2]$ vanish at zero, so their quotients by $B$ have no residue there.

**Zeros of $\mathcal T[F]$.** By the residue argument of §1.3, $U/B$ has positive residues at every pole, including zero. Equation (5) adds positive multiples of the two quotients just studied. So $\mathcal T[F]/B$ has only positive residues, and its polynomial part is linear with negative slope: the leading coefficients of $C_1$ and $C_2$ are $-4$ and $-1$, and $\mathcal T$ preserves leading coefficients. There is one zero between each consecutive pair of poles. Because the slope is negative, the limits on the outer sides of the outermost poles give one more zero in each of the two unbounded intervals. These $s+1$ zeros are the full degree of $\mathcal T[F]$.

**Transfer to gamma.** For $0\le i\le\lfloor r/2\rfloor$, both corrections $C_1(i),C_2(i)$ are nonnegative and $N(i)>0$. So the Jensen polynomials through degree $\lfloor r/2\rfloor$ have positive coefficients and real zeros. Jensen's theorem gives this from the real-rootedness of $\mathcal T[F]$, and it allows $\mathcal T[F]$ to have zeros of either sign. For $s=1$, $\mathcal T[F]$ has exactly one positive zero, and this is harmless for the same reason. The finite multiplier criterion and the Jacobi polynomial $H$ of §1.4 now give negative real zeros of (5). ∎

### 2.3 Three-block corollary

> **Corollary 2.1.** A shape $((1,a),(2,b),(q,s))$ with $a,b,q,s\ge1$ has real-rooted $Z$.

Keeping one element of the first parallel class reduces it to $((3,b),(q,s))$, which Theorem 2 covers.

**Special case.** Theorem 2 with $s=1$ gives the shapes $((3,b),(r-3,1))$. A second, independent proof of this case through the Motzkin formula of [02](02-motzkin-formula.md) appears in the authors' working notes. It is omitted here because Theorem 2 subsumes it.

---

## Machine checks

`verify/verify_two_block.py` checks, in exact arithmetic (python-flint):

- **Oracle.** An independent brute-force basis and flat-lattice oracle agrees with the flat-type recursion that the script uses as its reference.
- **Theorem 1.**
  - The paired-flat classification and the contraction ranks.
  - Equations (1) and (2) on every shape $((2,b),(r-2,s))$ up to the size limit.
  - The residue cone for $s<25$: (3), simple zeros, and interlacing of each $\mathcal T[R_j]$ with $B$.
  - The multiplier evaluations.
- **Theorem 2.**
  - $\tau_h$, $\kappa_h$, $\eta_h$ and (6) against the KL oracle.
  - (5) on every shape $((3,b),(r-3,s))$ up to the size limit.
  - The residue congruences behind (7) and $\phi'(w)=2-(s+1)/w$.
  - The zero counts of $\mathcal T[F]$.
  - The Jensen and gamma real-rootedness.
- **Corollaries.** Parallel-class reductions on exhaustive and random benchmark shapes.

The default run uses smaller ranges. `--full` reproduces the referee-audited ranges. The checks are finite; the all-parameter statements rest on the written proofs.
