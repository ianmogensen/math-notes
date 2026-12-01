# Residue families and the circuit interlacer

**Status.** This note contains five theorems, all built on the Motzkin and non-nesting rook formula. That formula is due to Alexandersson (2026) and is proved in full from published results in [02](02-motzkin-formula.md).

- **Theorem A.** Every loopless, coloop-free Schubert (nested) matroid whose board has at most fourteen nonempty rows has real-rooted $Z$. The rank and the widths are unbounded.
- **Theorem B.** Every single-column board, in every rank, has real-rooted $Z$ for every nonnegative column weight.
- **Theorems C, D, E.** These are statements about the residue condition (1) below, not about whole matroid families. They show that (1) is strict, in every rank, for three families of cutoff vectors:
  - consecutive cutoffs $(1,\dots,q)$ (Theorem C);
  - every vector of $r-2$ cutoffs, i.e. one omission (Theorem D);
  - the two-column vector $(1,r-1)$ (Theorem E).

  Condition (1) for **all** cutoff vectors would imply the full conjecture. That general statement remains **open**.

The proofs were written with AI assistance and audited by an adversarial ("hostile") referee of a different model, in two rounds. The first round covered the common interlacer and the certificate behind Theorem A; the second round covered Theorems B–E. Every audited section passed with no broken step. **These proofs have not been peer reviewed by a human.** See the disclosure and audit scope in the [README](../README.md).

**Conventions.** A shape $((a_1,c_1),\dots,(a_k,c_k))$ lists rank increments $a_i$ and nullity increments $c_i$. Polynomial coefficients are listed from low degree to high. $D=x\,d/dx$.

---

## 0. Setup: the weighted gamma polynomial and condition (1)

Let $M_\lambda$ be a loopless, coloop-free Schubert matroid of rank $r$, with board $B$ of row widths $w_j=\lambda_{j+1}-1$ for $1\le j<r$. By the theorem of [02](02-motzkin-formula.md), $\Gamma_{M_\lambda}(x)=\sum_P x^{U(P)}W_B(E(P))$. Give each rook column of $B$ a nonnegative weight. The **weighted gamma polynomial** is the same sum, with each placement weighted by the product of the weights of its columns. With unit weights it is $\Gamma_{M_\lambda}$.

Write
$$G_r(x)=\sum_{p=0}^{\lfloor r/2\rfloor}\binom r{2p}C_px^p,$$
where $C_p$ is the $p$-th Catalan number. It counts Motzkin paths of length $r$ by up-steps: choose the $2p$ non-horizontal positions, then a Dyck path on them. In the Motzkin formula, $G_r$ is the gamma polynomial of the empty board, which corresponds to the rank-$r$ circuit $U_{r,r+1}$. Its roots are simple and negative by the fixed-corank strict interlacing theorem of [Xie–Zhang, Theorem 1.3(i)](https://arxiv.org/abs/2609.07636).

**Column monomials.** Take a nonempty set of rook columns, listed in decreasing column order, with column heights $s_1\le\cdots\le s_q$. Define $H_{r,\mathbf s}(x)$ as a sum with one copy of $x^{\#\mathrm{up}}$ for each Motzkin path and each placement of these columns in rows $1\le j_1<\cdots<j_q$ with $j_i\le s_i$, such that the path has positive height at every cut $j_i$. This is exactly the coefficient of the chosen column monomial in the weighted gamma polynomial. Its constant term is zero.

**Effective cutoffs.** Replace the bounds, from right to left, by $e_q=s_q$ and $e_i=\min(s_i,e_{i+1}-1)$. Every admissible row tuple satisfies the new bounds, by strict increase, and every tuple satisfying the new bounds satisfies the old ones. If $e_1<1$ there are no placements. Otherwise the effective bounds strictly increase. So for maximum bound $h$ there are $2^{h-1}$ distinct **types**, one for each subset of $[h-1]$ followed by $h$.

For a cutoff vector $\mathbf e$, the **residue condition** is
$$
\frac{H_{r,\mathbf e}(\alpha)}{\alpha G_r'(\alpha)}\ \ge 0
\qquad\text{at every root }\alpha\text{ of }G_r .
\tag{1}
$$

## 1. The common interlacer

> **Lemma 1.** Fix $r$ and a board. Suppose (1) holds for the effective cutoff vector of every column monomial of the board. Then for every choice of nonnegative column weights, the weighted gamma polynomial has only negative real roots. With unit weights this makes $Z_{M_\lambda}$ real-rooted.

*Proof.* The weights of the column monomials are nonnegative, so the ratios of the correction terms add with nonnegative coefficients. Let $P$ be the weighted gamma polynomial.

**Perturbation.** Take $\epsilon>0$. The polynomial $P+\epsilon xG_r'$ has constant term 1 and degree $\lfloor r/2\rfloor$. At each root $\alpha$ of $G_r$ it has the sign of $\alpha G_r'(\alpha)$. These signs alternate, and the sign at the largest root is negative. So there is a root between each pair of adjacent roots of $G_r$, and another between the largest root and 0. That is the whole degree.

**Limit.** Let $\epsilon\to0$. The degree is preserved, because $G_r$ has a positive leading coefficient and the corrections have nonnegative coefficients. Real-rootedness survives the limit, and the constant term 1 rules out a root at 0. The degree-zero case is the constant 1. The usual gamma substitution gives the claim about $Z$. ∎

## 2. Theorem A: boards with at most fourteen nonempty rows

> **Theorem A.** Let $M_\lambda$ be a loopless, coloop-free Schubert matroid of rank $r$, with Ferrers shape $\lambda_1\ge\cdots\ge\lambda_r\ge1$. Let $B$ have row widths $w_j=\lambda_{j+1}-1$ for $1\le j<r$. If at most fourteen of the $w_j$ are positive, then $Z_{M_\lambda}$ is real-rooted. For every choice of nonnegative rook-column weights, the weighted gamma polynomial also has only negative real roots.

The rank and the widths are unbounded. In block notation, Theorem A covers every shape whose final nullity increment is $c_k=1$ and whose preceding ranks satisfy $\sum_{i<k}a_i\le15$. The preceding nullities are arbitrary positive numbers, and the final rank increment is arbitrary. In particular this includes two-block and three-block families of unbounded rank and corank. Coloops can be added using the factor $(1+t)$.

By Lemma 1, it suffices to prove (1) for every cutoff vector with maximum $h\le14$, in every rank $r\ge h+1$.

### 2.1 Exact finite certificate for (1)

**Inclusion–exclusion.** Fix a cut set $T=\{t_1<\cdots<t_b\}$. Requiring height zero at every cut in $T$ splits the path into pieces of lengths $t_1,\ t_2-t_1,\ \ldots,\ r-t_b$. So the enumerator is the product of the corresponding $G$'s. Inclusion–exclusion over $T\subseteq\{j_1,\ldots,j_q\}$ counts the paths that are positive at all the rook rows. Summing over legal increasing row tuples gives $H_{r,\mathbf e}$.

**Two identities.** Put $(r)_j=r(r-1)\cdots(r-j+1)$. Comparing coefficients in the formula for $G_r$ gives
$$
G_{r-j}=\frac{\prod_{i=0}^{j-1}(r-i-2D)}{(r)_j}G_r,\qquad
D(D+1)G_r=x(2D-r)(2D-r+1)G_r .
\tag{2}
$$
The first follows from $\binom r{2p}(r-2p)_j=(r)_j\binom{r-j}{2p}$. For the second, the coefficients $g_p=[x^p]G_r$ satisfy $p(p+1)g_p=(r-2p+2)(r-2p+1)g_{p-1}$ for $p\ge1$, and they vanish outside the degree range.

**Recursion in the $y$ variable.** Set $y=-x$, $d=1+4y$, $u=(4r-2)y-1$ and $v=-r(r-1)y$. Then $D=y\,d/dy$, and $D^2G_r=(uDG_r+vG_r)/d$. For $m\ge1$ write
$$D^mG_r=\frac{A_mG_r+B_mDG_r}{d^{m-1}},$$
starting from $A_1=0$, $B_1=1$. Applying $D$ gives
$$
\begin{aligned}
  A_{m+1} &= d\,DA_m -(m-1)(Dd)A_m + vB_m,\\
  B_{m+1} &= dA_m + d\,DB_m -(m-1)(Dd)B_m + uB_m .
\end{aligned}
$$

**The reduced numerators.** Take a nonempty zero-cut term whose last cut is $j$, and apply (2) to its last factor $G_{r-j}$. At a root of $G_r$ the $A_m$ terms vanish, and each $D^mG_r/DG_r$ becomes $B_m/d^{m-1}$. The empty zero-cut term is $G_r$, which vanishes there. The common denominator is $(r)_hd^{h-1}$, which is positive at every circuit root. Write $r=2h+1+R$. The resulting numerator is an integer polynomial $N_{\mathbf e}(R,y)$; the computation is `cutoff_numerators` in [`verify/verify_residue_families.py`](../verify/verify_residue_families.py).

**Ranks $r\ge2h+1$.** For $h=1,\ldots,14$ the certificate covers all 16,383 effective cutoff vectors. It expands each $N_{\mathbf e}$ in powers of $R$ and checks two things:
- the coefficient of $R^0$ is nonzero;
- each nonzero coefficient, as a polynomial in $y$, is positive on $y>0$. This is checked by removing powers of $y$, checking the sign at 0, and counting positive roots with exact rational Sturm sequences.

So $N_{\mathbf e}(R,y)>0$ for every $R\ge0$ and $y>0$, which proves (1) for all $r\ge2h+1$.

**Ranks $h+1\le r\le2h$.** For these finitely many ranks, compute $H_{r,\mathbf e}$ by inclusion–exclusion and cumulative sums over increasing row tuples. For each tuple length, sum over one coordinate at a time, from right to left. At coordinate $i$, the earlier coordinates are still fixed and the later ones have already been summed up to their bounds. So reducing the current coordinate by one gives the partial sum to add, whenever the reduction keeps the tuple strictly increasing.

**The Sturm check at finite ranks.** Write $f=H_{r,\mathbf e}/x$. The certificate starts the signed remainder sequence with $G_r,f$ and subtracts the number of sign variations at $+\infty$ from the number at $-\infty$.
- Factoring a common divisor out of every term leaves the variations at either infinity unchanged.
- After this cancellation, at a simple root $\alpha$ of $G_r$ the first two signs contribute a decrease of one when $f(\alpha)/G_r'(\alpha)>0$, and an increase of one when that ratio is negative.
- Roots of later terms leave the variations unchanged, since their two neighboring terms have opposite signs.
- The degree of the last nonzero term is the degree of the common divisor.

So the difference in variations equals $\deg G_r-\deg\gcd(G_r,f)$ exactly when every nonzero ratio is positive. The computation verifies this equality, which gives (1), including zero ratios at common roots.

**Running the certificate.**
```sh
python verify/verify_residue_families.py --full      # heights 1..14 (all 16,383 vectors)
```
The same run also checks:
- (2) and the reduced-numerator identity modulo $G_r$ at every rank it uses;
- the cumulative formula against a direct height and rook-count dynamic program, for single-column and full-height column selections.

The symbolic sign check and the finite remaining ranks together cover unbounded rank. ∎

---

## 3. Analytic toolkit

The following lemmas are used by Theorems B–E. They come from the authors' "middle-cut" and "end-cut" sections, of which only the parts used below are reproduced.

**Audit scope.**
- §3.1–3.4 were re-traced in the first referee round.
- §3.5–3.6 are inputs that the second round used. The referee independently recomputed the $c_k,d_k$ and tested each region's conclusions at every root, but gave no separate verdict on these two lemmas.
- The verifier checks the identities in §3.5–3.6 exactly.

### 3.1 Full-column and full-excursion identities

**Full column.** For a cut $j$, the polynomial counting paths that are positive at $j$ is $C_{r,j}=G_r-G_jG_{r-j}$; this follows by splitting at a zero at $j$. The single-column polynomial is $S_h=H_{r,(h)}=\sum_{j=1}^hC_{r,j}$. Since $C_{r,j}=C_{r,r-j}$, one has $S_{r-1-s}=S_{r-1}-S_s$.

Splitting a Motzkin path at its first horizontal step or its first excursion gives $G(z)=1+zG(z)+xz^2G(z)^2$, where $G(z)=\sum_{m\ge0}G_m(x)z^m$. In particular,
$$xS_{r-1}=(r+1)xG_r-(G_{r+2}-G_{r+1}).$$

The same recursion gives the **three-term recurrence**
$$(r+3)G_{r+1}=(2r+3)G_r-r(1-4x)G_{r-1}.$$
To obtain it, write $U=1-z-2xz^2G(z)=\sqrt{1-2z+(1-4x)z^2}$. Differentiate to get $(1-2z+(1-4x)z^2)U'=((1-4x)z-1)U$, and compare coefficients of $z^{r+2}$.

At a root $\alpha$ of $G_r$, the first identity in (2) with $j=1$ gives $G_{r-1}(\alpha)=-2DG_r(\alpha)/r$. Using the three-term recurrence at ranks $r$ and $r+1$,
$$
\frac{S_{r-1}(\alpha)}{DG_r(\alpha)}=\frac{2(r+1)(1-4\alpha)}{(r+3)(r+4)(-\alpha)}>0 .
\tag{3}
$$
So the full-height column satisfies (1) strictly.

**Full excursion.** Take $q=r-1$ and $\mathbf e=(1,\ldots,r-1)$, so every cut must be positive. An excursion with its first and last steps removed is an arbitrary Motzkin path, so $H=I_r:=xG_{r-2}$. At any circuit root, by the circuit recurrence,
$$
\frac{I_r(\alpha)}{\alpha G'_r(\alpha)}=\frac{-2(2r+1)\alpha}{r(r-1)(1-4\alpha)}>0 .
\tag{4}
$$
Set $I_1=1$ for a horizontal singleton. At a circuit root and for $r\ge4$, also
$$
\frac{I_{r-1}}{I_r}=\frac{2r-1}{(r-2)(1-4\alpha)}-\frac{r^2-1}{(r-2)(2r+1)} .
\tag{5}
$$

### 3.2 Normalized Gegenbauer form

Write $p_n(z)=2P'_{n+1}(z)/((n+1)(n+2))=z^nG_n(x)$, where $z=(1-4x)^{-1/2}$ and $P_{n+1}$ is the Legendre polynomial. So $p_n(1)=1$.

**Single column.** Fix a positive zero $z$ of $p_r$ and put $T=\sum_{j=1}^{r-1}p_jp_{r-j}$, with all values taken at $z$. The full-column identity and $(1-z^2)p'_r=r(p_{r-1}-zp_r)$ give
$$
T=\frac{4(r+1)}{(r+3)(r+4)}\,z\,p_r'(z).
$$
The prefix sum $\sum_{j=1}^hp_jp_{r-j}$ must have the sign of $p'_r(z)$, with zero allowed. This is because the prefix equals $-z^rH_{r,(h)}(\alpha)$, and $dz/dx=2z^3>0$. Let $a=\min(h,r-1-h)$ and $L=\sum_{a<j<r-a}p_jp_{r-j}$. The two complementary prefix sums are $(T-L)/2$ and $(T+L)/2$.

**Consecutive cutoffs.** For $\mathbf e=(1,\ldots,q)$, the first $q$ cuts must all be positive. Split the path at its first return to zero. The initial excursion has length at least $q+1$, and the suffix is arbitrary. So
$$H_{r,(1,\ldots,q)}=x\sum_{j=0}^{r-q-1}G_jG_{r-2-j}.$$
By first return, the complete convolution satisfies $x\sum_{j=0}^{r-2}G_jG_{r-2-j}=G_r-G_{r-1}$. At a positive zero of $p_r$, its normalized value is
$$
T=\sum_{j=0}^{r-2}p_jp_{r-2-j}=\frac{4z}{1-z^2}p_{r-1}=\frac4r\,z\,p'_r .
$$
Again the required prefix is $(T+L)/2$ or $(T-L)/2$, where $L$ is a sum of central products of convolution degree $r-2$. The factor $x$ in $H$ cancels the factor $\alpha$ in the denominator of (1).

### 3.3 Angle spacing and energy bounds

Set $z=\cos\theta$, $s=\sin\theta$, $N_n=n+3/2$ and $v_n=s^{3/2}p_n(\cos\theta)$. The Gegenbauer differential equation gives $v_n''+Q_nv_n=0$, with $Q_n=N_n^2-3/(4s^2)$.

**Angle spacing.** In the angle coordinate, consecutive zeros are more than $\pi/N_r$ apart. The same holds for the interval from 0 to the first zero of $v_r$. Indeed, on each such interval of length $b$, integration by parts and the Dirichlet Wirtinger inequality give
$$(\pi/b)^2\int v_r^2\le\int (v'_r)^2=\int Q_rv_r^2<N_r^2\int v_r^2 .$$
At 0 the boundary term vanishes, since $v_r=O(\theta^{3/2})$.

**Energy.** Let $E_n=(v_n')^2+Q_nv_n^2$. Then $E_n'=Q_n'v_n^2$ and $(E_n/Q_n)'=-Q_n'(v_n')^2/Q_n^2$. On the interval from $\theta$ to the equator, $Q_n'\ge0$. Writing $K_n=E_n(\pi/2)/Q_n(\pi/2)$, we obtain
$$
|p_n(z)|^2\le\frac{Q_n(\pi/2)K_n}{Q_n(\theta)s^3},\qquad
|p_r'(z)|^2\ge\frac{Q_r(\theta)K_r}{s^5}.
$$
The first inequality applies when $Q_n(\theta)>0$. The second uses $v_r(\theta)=0$.

**Equatorial data.** For $m=\lfloor n/2\rfloor$ put $\nu_m=\binom{2m}m/4^m$. Then:
- $\sqrt{K_n}=\nu_m/(m+1)$ for even $n$;
- for odd $n$ there is an extra factor $n/\sqrt{n(n+3)+3/2}$.

Both follow from the values of $p_{2m}(0)$ and the derivative identity above. The bounds $(4m+1)^{-1/2}\le\nu_m\le(3m+1)^{-1/2}$ follow by induction, using $\nu_{m+1}/\nu_m=(2m+1)/(2m+2)$.

### 3.4 Equatorial cosine approximation

For $0<z\le1/2$ put $u=\arcsin z$, so $s=\cos u$ and $0<u\le\pi/6$. In this coordinate the equation for $v_j$ becomes $v_j''+N_j^2v_j=Vv_j$, where $V=3/(4\cos^2u)\le1$.

**Amplitudes.** Set $a_{2m}=\nu_m/(m+1)$ and $a_{2m+1}=a_{2m}(2m+1)/N_{2m+1}$. The equatorial initial values give
$$
v_j(u)/a_j=\cos(N_ju-j\pi/2)+\epsilon_j(u),\qquad
\epsilon_j(u)=\int_0^u\frac{\sin(N_j(u-t))}{N_j}V(t)\frac{v_j(t)}{a_j}\,dt .
$$
The supremum of $|v_j|/a_j$ on $[0,u]$ is at most $1/(1-u/N_j)$. So whenever $u/N_j\le1/2$, this supremum is at most 2, and
$$|\epsilon_j|\le 2u/N_j .$$
At the reference zero this gives $|\cos(N_ru-r\pi/2)|\le2u/N_r$.

*Editorial note.* The source states this estimate for the large indices used in its middle-cut theorem. The proof above needs only $u/N_j\le1/2$. Theorems B and C use it for central indices ($N_j>100$). Theorem D uses it for all $j\ge0$, where $u/N_j\le(\pi/6)/1.5<1/2$, as the source's one-omission section also notes.

**Monotone weights.** The amplitudes satisfy $a_j\le\sqrt{K_j}$. The ratios $a_{j+1}/a_j$ increase with $j$: they equal $(2j+2)/(2j+5)$ at even $j$ and $(2j+3)/(2j+6)$ at odd $j$. Write $w_j=a_ja_{n-j}$. Since $w_{j+1}/w_j$ is the ratio of the corresponding amplitude ratios at $j$ and $n-j-1$, the sequence $w_j$ first decreases and then increases.

### 3.5 Backward recurrence and the Chebyshev reduction

**Backward recurrence.** Put $b_{-1}=0$, $b_0=1$ and
$$(r-j)b_j=(2r-2j+3)zb_{j-1}-(r-j+3)b_{j-2}.$$
At a zero of $p_r$, the backward recurrence gives $p_{r-j}=p_{r-1}b_{j-1}$. Define
$$
A_h=\sum_{j=1}^h p_jb_{j-1}=\sum_{k=1}^h c_kU_{2k-1},\qquad
d_k=c_k-2c_{k+1}+c_{k+2},
$$
with zero padding beyond $h$. Here $U_i$ is the Chebyshev polynomial of the second kind.

**Normalized prefixes.** At the root, divide the shorter prefix and the full prefix by $zp'_r/r$. This gives $(1-z^2)A_h/z$ and $C_r=4r(r+1)/((r+3)(r+4))$, respectively. By reflection, it is enough to place the shorter value strictly between zero and $C_r$.

**Chebyshev reduction.** The Chebyshev recurrence gives
$$
2(1-z^2)\sum_{i=1}^k(k+1-i)U_{2i-1}(z)=z\bigl(k+1-U_k(2z^2-1)\bigr).
$$
Multiplying by $d_k$ and summing recovers $2(1-z^2)A_h$ on the left. By the finite geometric sum for $U_k$ on the unit circle, each factor $k+1-U_k(2z^2-1)$ lies in $[0,2(k+1)]$, and the factor at $k=1$ is $4(1-z^2)>0$. So two conditions suffice for both cutoffs:
$$d_k>0\qquad\text{and}\qquad\sum_k(k+1)d_k=2c_1-c_2<C_r.$$

**Laurent coefficients.** Write $z=(w+w^{-1})/2$. Then $(w-w^{-1})U_{2k-1}(z)=w^{2k}-w^{-2k}$, so $c_k=[w^{2k}](w-w^{-1})A_h$. The verifier computes the $c_k$ this way.

### 3.6 Beta representation

Let $t$ have the beta distribution with parameters $3/2,3/2$. The coefficient of $w^{2k-j}$ in $p_j$ is $\mathbb E\bigl[\binom jkt^k(1-t)^{j-k}\bigr]$. Indeed:
- the Gegenbauer generating function factors as $(1-wv)^{-3/2}(1-w^{-1}v)^{-3/2}$;
- the normalization divides its degree-$j$ coefficient by $(3)_j/j!$, written with rising factorials.

So the Laurent coefficients of $p_j$ are nonnegative and sum to $p_j(1)=1$. In particular $|p_j(z)|\le1$ for $z\in[-1,1]$, where $|w|=1$.

---

## 4. Theorem B: single-column boards in all ranks

> **Theorem B.** For $r\ge2$ and $1\le h<r$, the residue in (1) for the single cutoff $h$ is strictly positive at every circuit root. Consequently, every single-column board has a real-rooted $Z$-polynomial for every nonnegative column weight. In block notation this covers the two-block shapes $((a,1),(b,1))$, whose board is a single column of height $a-1$, with arbitrary $a,b\ge1$.

*Proof.* Write $a=\min(h,r-1-h)$. The full cutoff $a=0$ follows from the full-column formula (3). Recall the shorter prefix $A_a$, the complete convolution $T$, the central sum $L$ over $a<j<r-a$, and $C_r=4r(r+1)/((r+3)(r+4))$. At each positive zero $z=\cos\theta$ of $p_r$, reflection gives two sufficient tests:
$$
|L|<|T|,\qquad 0<(1-z^2)A_a/z<C_r.
$$
All terminating decimals below are exact rationals.

**Finite certificates.** The end-cut tests of §3.5 are $d_k>0$ and $2c_1-c_2<C_r$.
- **$3\le r\le799$.** The tests pass for all 159,201 shorter nonempty prefixes in this range.
- **$1\le a\le100$, all integer ranks.** Multiply $d_k$ and $4r(r+1)-(r+3)(r+4)(2c_1-c_2)$ by the positive factor $2^{3a}(a+2)!\prod_{i=1}^{a-1}(r-i)$. The results are polynomials in $R=r-2a-1$ of degree at most $a-1$ and $a+1$, respectively: clearing the first $j$ denominators in the backward recurrence for $b_j$ gives degree at most $j$, by induction, and the remaining operations on $A_a$ are linear and rank-independent. Evaluate at $R=0,\ldots,a+1$. In every case the forward differences at 0 are nonnegative and the constant Newton coefficients are positive. Newton's expansion in $\binom Rk$ then proves the claimed signs at every nonnegative integer $R$.

`python verify/verify_residue_families.py --full` reproduces both certificates.

It remains to treat $r\ge800$ and $a\ge101$. Put $s=\sin\theta$, $\beta=a/r$ and $N_j=j+3/2$.

**The largest zero.** At the largest zero of $p_r$, every $p_j$ with $j<r$ is positive, by strict interlacing of consecutive orthogonal polynomials and $p_j(1)=1$. Both nonempty prefixes are then positive, and $p'_r>0$.

**Other zeros.** At any other positive zero, the angle spacing of §3.3 gives $\theta>2\pi/N_r$, hence $rs>6.2$. For this numerical bound use $\sin t\ge t(1-t^2/6)$ at $2\pi/N_r$, and $6.25<2\pi<7$.

**Energy bounds.** In the notation of §3.3,
$$
\sqrt{K_j}<1.6j^{-3/2}\ (j\ge101),\qquad
\sqrt{K_r}>1.58r^{-3/2},\qquad C_r>3.97.
$$
For the first two, use $\nu_m=4^{-m}\binom{2m}m$:
- For $m\ge50$, $\nu_m^2(m+1/2)<.32$ and $\nu_m^2(m+1/4)>.563^2$. The first sequence decreases and the second increases, by the ratio $\nu_{m+1}/\nu_m=(m+1/2)/(m+1)$. The verifier checks the initial values.
- For the upper bound use $m+1\ge j/2$ and $m+1/2\ge j/2$.
- For the lower bound use $m+1\le(r+2)/2$, $m+1/4\le(r+.5)/2$, and an odd-degree amplitude factor of at least $r/N_r$.

Consequently, if $M_j=1-3/(4j^2s^2)>0$, the energy bounds give
$$
|p_j|\le\frac{1.6}{j^{3/2}s^{3/2}\sqrt{M_j}},\qquad
|T|>\frac{Dz}{r^{3/2}s^{5/2}}.
$$
Here $D=6$ for $rs\ge6.2$ and $D=6.24$ for $rs\ge12.4$, since $D<C_r\,1.58\sqrt{M_r}$.

**The central sum.** Let $S=\sum_{a<j<r-a}[j(r-j)]^{-3/2}$. Convexity, and integration over the disjoint unit intervals centered at the summation points, give
$$
r^{3/2}S\le\frac{4(1-2\beta)}{\sqrt{a(1-\beta)}}\le\frac4{\sqrt a}.
$$
The integral here is over $[a,r-a]$; after scaling to $t=j/r$ the antiderivative is $2(2t-1)/\sqrt{t(1-t)}$. Write $B=\max(M_jM_{r-j})^{-1/2}$ over the central sum, whenever these factors are positive. An empty sum already satisfies the claim. Then
$$|L/T|<2.56B\,r^{3/2}S/(Dz\sqrt s).$$

**Regions with $z\ge.5$.**
- **$.5\le z\le.99$.** Here $as>14$ and $B<1.01$, and $4(2.56)(1.01)<6(.5)\sqrt{14}$.
- **$z\ge.99$, $\beta\ge1/4$.** Split the smaller of $j,r-j$ at $r/3$. Up to order, the pair $js,(r-j)s$ is bounded below by either $(1.55,6.2(2/3))$ or $(6.2/3,3.1)$. So $B<1.24$. Here $r^{3/2}S\le8/\sqrt{3r}$, and $2.56(1.24)8<6(.99)\sqrt{3(6.2)}$.
- **$z\ge.99$, $\beta\le1/4$, $as\ge3.1$.** Here $rs\ge12.4$. The smaller index times $s$ is at least 3.1 and the larger is at least 6.2. So $B<1.055$, and $4(2.56)(1.055)<6.24(.99)\sqrt{3.1}$.

**The remaining region near 1.** Assume $z\ge.99$, $a\le r/4$ and $as<3.1$.
- **Positivity.** $(a+1)\theta<\pi$, since $s<.031$, $\theta\le s/\sqrt{1-s^2}<s/.999$ and $1+1/a<1.01$. So all $U_i(z)$ with $0\le i\le a$ are positive.
- **Normalized families.** Normalize either $p_i$ or $b_i$ to have leading coefficient $2^i$, and call the result $F_i$. The normalized three-term recurrence is $F_j=2zF_{j-1}-(1-\eta_j)F_{j-2}$, with $F_0=1$ and $F_1=2z$. Subtracting the Chebyshev recurrence gives, by induction, the exact formula
$$F_j=U_j+\sum_{i=2}^j\eta_iF_{i-2}U_{j-i}.$$
For $p_i$, $\eta_i=3/((2i-1)(2i+1))$. For $b_i$, $\eta_i=3/((2r-2i+3)(2r-2i+5))$. So both families are positive in this range, and $A_a>0$.
- **Error bound.** For the backward family put $\delta=3/(4(r-a)^2)$. Using $|U_i|\le i+1$, the kernel bounds sum to at most $\eta=\delta a(a+1)/2<1/20$. Also $|U_i|\le1/s$. Hence $\max_{j<a}|F_j|\le1/(s(1-\eta))$ and $|F_j-U_j|\le1/(19s)$.
- **Recovering $b_j$.** The factor recovering $b_j$ from $F_j$ is $\prod_{i=1}^j(1+3/(2(r-i)))\le(r/(r-a))^{3/2}<1.54$ for $j<a$. This follows by comparing the sum of $1/(r-i)$ with the integral of $1/t$.
- **Conclusion.** The beta representation (§3.6) gives $|p_j|\le1$, and the geometric sum gives $s\sum_{j=1}^a\sin(j\theta)\le2$. Therefore
$$
0<s^2A_a/z\le\frac{1.54}{.99}(2+3.1/19)<3.97<C_r.
$$

**The equatorial region.** Let $z\le.5$, $u=\arcsin z$, $s=\cos u$. Use the amplitudes $a_j$ and the cosine approximation of §3.4.
- **Errors.** On all central indices the error is at most $2u/N_j<.02u$ in absolute value. At the reference root, $|\cos D_0|\le2u/N_r$, where $D_0=ru-r\pi/2+3u/2$.
- **Weights.** Set $w_j=a_ja_{r-j}$ and $W=\max w_j$. The energy bounds give
$$
\sum w_j\le10.24/(r^{3/2}\sqrt a),\qquad
W<7.25/(r^{3/2}a^{3/2}).
$$
- **The constant part.** The constant-in-$j$ part of the cosine product, together with the error terms, contributes at most $.85u\sum w_j$ to $s^3|L|$.
- **The oscillating part.** For the other half of the product, put $d=ru-r\pi/2$. Its cosine is $(-1)^j\cos(2ju-d)$. A discrete primitive is
$$
B_j=\frac{(-1)^j\cos((2j-1)u-d)}{2s},\qquad
B_j-B_{j+1}=(-1)^j\cos(2ju-d).
$$
For $j\ge1$, $|B_j|\le(2j+1)u/(2s)$. This follows from $|\cos D_0|\le2u/N_r$ and the difference of the two angles, using that cosine is even.
- **Summation by parts.** Split the central interval into two halves, reflect the second, and count a central site once. On each half the weights decrease from index $a+1$. Summation by parts on $[a+1,m]$ bounds the absolute sum by $u((4a+6)W+2\sum_{j=a+1}^mw_j)/(2s)$, including the last endpoint. Combining the halves, with the product factor $1/2$, gives
$$
s^3|L|\le u\left[(.85+1/(2s))\sum w_j+(2a+3)W/s\right].
$$
- **Conclusion.** Using $u/z\le\pi/3<1.05$, $s>.8$ and $\sqrt s>.9$, the lower bound on $|T|$ gives $|L/T|<7/\sqrt a<1$.

This covers all positive zeros and all shorter cutoffs. Lemma 1 then proves the weighted matroid consequence. ∎

## 5. Theorem C: consecutive cutoff vectors in all ranks

> **Theorem C.** For every $1\le q<r$, all residues in (1) for $\mathbf e=(1,\ldots,q)$ are strictly positive.

*Proof.* Put $n=r-2$. By first return (§3.2), the given polynomial is a prefix of $\sum_{j=0}^np_jp_{n-j}$ with $r-q$ terms, and the full sum at a circuit root is $T=4zp'_r/r$. The shorter of the prefix and its reflection has $m=\min(r-q,q-1)$ terms. If $m=0$, the given prefix is the full sum. Otherwise let $a=m-1$. At the root, the shorter prefix divided by $p_{r-1}$ is
$$
A=\sum_{j=0}^{a}p_jb_{j+1}.
$$
The two sufficient alternatives are $|L|<|T|$ and $0<s^2A/z<4$, where $L=\sum_{a<j<n-a}p_jp_{n-j}$.

**Finite certificates.** The Chebyshev argument for $A$, which has degree $2m-1$, uses exactly the same tests: $d_i>0$ and $2c_1-c_2<4$.
- **$r\le799$.** The tests pass for all 159,201 shorter lengths through rank 799.
- **$m\le201$, all ranks.** Clear the common rank denominator $\prod_{i=1}^m(r-i)$ and a rank-independent factor $2^{3m}(m+2)!$, as in Theorem B. The differences and the slack then have degree at most $m$ in $r-2m-1$. The same forward-difference verification gives positive constants and nonnegative Newton coefficients.

`python verify/verify_residue_families.py --full` runs both computations.

**Large ranks.** Suppose $r\ge800$ and $a\ge201$.
- **The largest zero.** The argument by ordinary orthogonal-polynomial interlacing applies unchanged.
- **Other zeros.** At every other positive zero $ns>6.2$, since
$$
2\pi\,\frac{798}{800}\frac{1-49/(6\cdot800^2)}{1+1.5/800}>6.2 .
$$
- **Central sum.** Use $n$ in place of $r$ in the central-sum estimates, and write $\beta=a/n$. In particular the bound on $|T|$ from below is $|T|>Dz/(n^{3/2}s^{5/2})$, with $D=6$ at $ns\ge6.2$ and $D=6.24$ at $ns\ge12.4$. Indeed $D<4(1.58)(798/800)^{3/2}\sqrt{M_r}$ at both thresholds. The product estimates, the convex sum bound, and the three regions with $z\ge.5$ from Theorem B now use only $n,\beta,a,s$, and they give the same strict comparisons.

**The region near 1.** Here $a\le n/4$ and $as<3.1$.
- All $U_i$ through $i=a+1$ are positive, since $(a+2)\theta<3.1(1.01)/.999<\pi$.
- For the backward kernel up to $l=a+1$ we still have $3l(l+1)/(8(r-l)^2)<1/20$.
- The factor recovering $b_l$ is less than $1.56$, since $r/(r-l-1)\le1/(1-1/4-2/800)$.
- The sum of the $U_{j+1}$ now uses consecutive angles from $2\theta$ to $(a+2)\theta$, with the same geometric bound $2/s^2$.
- The error terms use $s(a+1)<3.116$.

Thus $0<s^2A/z<(1.56/.99)(2+3.116/19)<4$.

**The equatorial region.** For $z\le.5$ use the equatorial proof with weights $a_ja_{n-j}$.
- The constant cosine phase $(n+3)u-n\pi/2$ is within $.5u$ of the reference phase modulo $\pi$.
- For the oscillating part use the same primitive with $d=nu-n\pi/2$. Its bound becomes $|B_j|\le(2j+3)u/(2s)$, since the reference phase differs from $d$ by $3.5u$ modulo $\pi$.
- So the factor $2a+3$ in the bound on the two halves becomes $2a+5$. Since $2+5/a<2.04$, the same strict bound $7/\sqrt a$ applies.

This completes the angular cover. ∎

## 6. Theorem D: every cutoff vector with one omission

> **Theorem D.** For every $r\ge3$, all cutoff vectors of length $q=r-2$ have strictly positive residues in (1). In fact, for every $1\le k<r$, the polynomial of paths that are positive at every cut other than $k$ already has strictly positive residues.

*Proof.* Write $I_1=1$ and $I_j=xG_{j-2}$ for $j\ge2$.

**Reduction to fixed placements.** The fixed-placement polynomial is $J_k=I_r+I_kI_{r-k}$: a path either has a single excursion or splits at $k$ into two excursions. A vector of $r-2$ bounds omitting $m$ sums the $J_k$ over $k\ge m$, because a row tuple omitting $k$ lies below the bounds exactly when $k\ge m$. The residue of $I_r$ is strictly positive by (4). So it suffices to show that each $J_k$ has strictly positive residues, and by reflection we may take $k\le r/2$.

**The case $k=1$.** The ratio (5) is greater than $-1$ for $r\ge4$, since $r^2-1<(r-2)(2r+1)$. The low ranks are also covered by the finite verification below.

**The ratio identity ($k\ge2$).** Put $j=k-2$ and $l=k+1$. At a circuit root, the backward recurrence gives $p_{r-2}=(2r+1)zp_{r-1}/(r-1)$, and
$$
\frac{I_kI_{r-k}}{I_r}=-\frac{r-1}{4(2r+1)}\frac{s^2}{z}p_jb_l .
$$
It suffices to show $s^2|p_jb_l|/z<8$. The verifier checks the residues of $J_k/x$, and its gcd with $G_r$, directly for $3\le r\le130$. For the estimates that follow, take $r\ge128$.

**Coefficient-sum bound for $b_l$.** Let $F_l$ be $b_l$ normalized to leading coefficient $2^l$. Use its expansion $U_l+\sum_{i=2}^l\eta_iF_{i-2}U_{l-i}$ from Theorem B. The product rule $U_iU_j=\sum_{d=0}^{\min(i,j)}U_{i+j-2d}$ gives a nonnegative $U$-expansion of $F_l$, supported in degrees $l,l-2,\ldots$. Put $\delta=3/(4(r-l)^2)$. The coefficient sum of this expansion is at most $\sum_d\binom l{2d}\delta^d$. Indeed:
- a product with $U_{l-i}$ multiplies the coefficient sum by at most $l-i+1$;
- $\sum_{i=2d}^l(l-i+1)\binom{i-2}{2d-2}=\binom l{2d}$.

Write $d_0=l/(r-l)$. Bounding $\binom l{2d}\le l^{2d}/(2d)!$ and summing a geometric tail shows that the bound is at most $1+3d_0^2/(8(1-d_0^2/8))$.

**The constant $K$.** The factor recovering $b_l$ is at most $(r/(r-l-1))^{3/2}$. Since $l/r\le65/128$, the coefficient sum for $b_l$ itself is less than $K=4.5$. For $j<16$, use $l\le18$ and $K=1.35$. The verifier checks both rational margins after squaring.

**Pointwise bounds.** In particular $|b_l|\le K/s$. For odd $l$ we also have $|b_l|\le K(l+1)u/s$, where $u=\arcsin z$. This follows term by term from $\sin((m+1)\theta)/s$ for $m$ of the specified parity.

**The case $z\ge.5$.** Here $s/z\le\sqrt3$, so $s^2|p_jb_l|/z\le4.5\sqrt3<8$.

**The case $z\le.5$.** Use $u/z<1.05$ and $\sqrt s>.9$ as before. The equatorial estimate $|\epsilon_j|\le2u/N_j$ of §3.4 holds even at $j=0$, since $u/N_j<1/2$.
- **Even $j$.** Then $l$ is odd, which gives
$$
\frac{s^2}{z}|p_jb_l|\le\frac{1.05K}{.9}(j+4)a_j(1+1.06/N_j).
$$
- **Odd $j$.** The equatorial cosine vanishes at $u=0$, so the corresponding bound is $1.05Ka_j(N_j+2/N_j)/.9$.
- **$j=0$.** Use $p_0=1$ directly to obtain $4(1.05)K$.
- **$1\le j<16$.** Substituting the explicit amplitudes gives values below 8, using $K=1.35$.
- **$j\ge16$.** Here $a_j\le(5/3)j^{-3/2}$, from $\nu_m\le(3m+1)^{-1/2}$. Both factors multiplying $a_j$ inside the parity bounds are at most $1.25(1.07)j$. So the bound is at most $(1.05/.9)4.5(5/3)(1.25)(1.07)/4<8$.

This proves strict positivity at every root, first for each $J_k$ and then for every allowable suffix sum. ∎

The odd-rank vector $[r-1]\setminus\{(r+1)/2\}$ is the special case $q=r-2$ with the middle cut omitted.

## 7. Theorem E: two columns with extremal cutoffs

> **Theorem E.** Equation (1) is strict for $\mathbf e=(1,r-1)$ at every rank $r\ge3$. Here the first mark is fixed and the second may occupy any later row.

The individual fixed placements can have negative residues, for example the pair of end cuts at rank 7 (see [OBSTRUCTIONS](../OBSTRUCTIONS.md)).

*Proof.* Write $H=H_{r,(1,r-1)}$ and fix a circuit root $x=\alpha$.

**Closed formula.** Let the second mark be at $k$. Subtracting the paths at zero at $k$ from the paths positive at 1 gives the polynomial $G_r-G_{r-1}-(G_k-G_{k-1})G_{r-k}$. Sum this from $k=2$ to $r-1$, using the full single-column formula and $x\sum_{j=0}^{r-1}G_jG_{r-1-j}=G_{r+1}-G_r$. This gives
$$
\frac{H}{G_{r-1}}=-(r-1)-\frac{3r(1-4\alpha)}{(r+3)(r+4)\alpha}
=-(r-1)+\frac{12r}{(r+3)(r+4)s^2}.
$$
The recurrence at the root gives $G_{r-1}=-2\alpha G_r'/r$. So it suffices to exclude positive Gegenbauer zeros with
$$s^2\le\frac{12r}{(r-1)(r+3)(r+4)}.$$

**Small ranks.** Ranks up to 19 pass exact Cauchy-index and gcd checks.

**Ranks $r\ge20$.** Suppose the displayed bound on $s^2$ holds. Then $z>.98$. With $R=r(r+3)$, put $t=R(1-z)/2$. Then
$$
0<t\le\frac{6r^2}{(r-1)(r+4)(1+z)}<3.1.
$$
By the Gegenbauer differential equation and $p_r(1)=1$, the Taylor polynomial $p_r(1-2t/R)$ has alternating terms starting with 1. The ratio of the magnitudes of the terms with indices $j$ and $j+1$ is $t(1-j(j+3)/R)/((j+1)(j+2))$, which is less than 1 for $j\ge1$. Truncating after the cubic term, and using $1-4/R>.99$, gives
$$
p_r(z)\ \ge\ 1-t/2+.99t^2/12-t^3/144>0.
$$
The cubic is decreasing, because its derivative has negative discriminant and negative leading coefficient, and it is positive at $3.1$. This excludes the entire interval at once, which proves the sign at every root. ∎

---

## Machine checks

`verify/verify_residue_families.py`, in exact arithmetic (python-flint):

| Item | Default run | `--full` |
|---|---|---|
| Theorem A certificate (all effective cutoff vectors of max height $h$) | $h\le10$ | $h\le14$ (16,383 vectors) |
| Motzkin DP vs flat-lattice recursion (weighted-gamma reconstruction) | shapes with $n\le9$ | $n\le11$ |
| Theorem B finite loop ($d_k>0$, $2c_1-c_2<C_r$) | $r\le200$ | $r\le799$ (159,201 prefixes) |
| Theorem B Newton bridge | $a\le40$ | $a\le100$ |
| Theorem C finite loop | $r\le200$ | $r\le799$ (159,201 prefixes) |
| Theorem C Newton bridge | $m\le60$ | $m\le201$ |
| Rational margins of the angular cover (B, C), Chebyshev and Duhamel identities | all | all |
| Theorem D: $J_k$ residues and gcd, ratio identity, constants $K$ | $r\le60$ | $r\le130$ |
| Theorem E: closed formula mod $G_r$, residues, Taylor coefficients, cubic | $r\le60$ | $r\le120$ |

The machine checks are finite. The all-rank statements rest on the written proofs.

## References

- P. Alexandersson, *Real-rooted open problems* (conjNestedMatroidZ) and *Z-polynomials of Schubert matroids*, <https://www.symmetricfunctions.com/>, 2026.
- T. Braden, A. Vysogorets, Kazhdan–Lusztig polynomials of matroids under deletion, *Electron. J. Combin.* 27 (2020), [arXiv:1909.09888](https://arxiv.org/abs/1909.09888).
- N. Proudfoot, Y. Xu, B. Young, The Z-polynomial of a matroid, *Electron. J. Combin.* 25 (2018), [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
- M. H. Y. Xie, P. B. Zhang, Real-rootedness of the Z-polynomials of sparse paving matroids and strict interlacing for uniform matroids, [arXiv:2609.07636](https://arxiv.org/abs/2609.07636).
- NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/>.
