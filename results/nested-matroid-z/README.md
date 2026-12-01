# Real-rooted $Z$-polynomials of nested matroids: partial results

> **The full conjecture is OPEN.** This directory proves real-rootedness for several infinite families of nested matroids. It also proves residue statements for several families of cutoff vectors, and documents fifteen proof strategies that provably fail. It does **not** prove the conjecture `conjNestedMatroidZ` in general.

## The conjecture

**Conjecture (conjNestedMatroidZ; P. Alexandersson, 2026).** For every nested matroid $M$, the $Z$-polynomial $Z_M(t)$ has only real zeros.

Source: Per Alexandersson's catalogue of real-rootedness problems, <https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjNestedMatroidZ>. The $Z$-polynomial was introduced by Proudfoot, Xu and Young ([arXiv:1706.05575](https://arxiv.org/abs/1706.05575)). It is palindromic, so it has a gamma expansion
$$Z_M(t)=\sum_i\gamma_i\,t^i(1+t)^{r-2i},\qquad \Gamma_M(x)=\sum_i\gamma_ix^i .$$
If $\Gamma_M$ has only negative real zeros, then $Z_M$ is real-rooted.

**Known before this work.** The uniform case and strict interlacing for uniform matroids are due to Xie and Zhang, who also handled sparse paving matroids ([arXiv:2609.07636](https://arxiv.org/abs/2609.07636)). Loops and parallel elements do not change $Z$. Coloops multiply $Z$ by $(1+t)$.

## Conventions

A loopless nested matroid is given by its **shape** $((a_1,c_1),\dots,(a_k,c_k))$:
- block $B_i$ has $a_i+c_i$ elements;
- $a_i\ge1$ is its rank increment, and $c_i\ge1$ its nullity increment;
- a set $X$ is independent iff $|X\cap(B_1\cup\dots\cup B_j)|\le a_1+\dots+a_j$ for every $j$, and $|X|\le r=\sum a_i$.

The same matroid is the Schubert matroid $M_\lambda$ with $\lambda=(\rho_1^{a_1},\dots,\rho_k^{a_k})$, $\rho_l=\sum_{l'\ge l}c_{l'}$. Its **board** has row widths $w_j=\lambda_{j+1}-1$ for $1\le j<r$. All files use this convention.

## What is proved

| # | Statement | Scope | File |
|---|---|---|---|
| **Thm 1** | $Z_M$ real-rooted ($\Gamma_M$ has negative real zeros) for every shape $((2,b),(r-2,s))$ | all $r\ge3$, $b,s\ge1$ | [proofs/01](proofs/01-two-block-rank3.md) §1 |
| Cor 1.1, 1.2 | shapes $((1,a),(1,b),(q,s))$ and $((1,a),(q,s))$ | all parameters $\ge1$ | [proofs/01](proofs/01-two-block-rank3.md) §1.5 |
| **Thm 2** | $Z_M$ real-rooted for every shape $((3,b),(r-3,s))$ | all $r\ge4$, $b,s\ge1$ | [proofs/01](proofs/01-two-block-rank3.md) §2 |
| Cor 2.1 | shapes $((1,a),(2,b),(q,s))$ | all parameters $\ge1$ | [proofs/01](proofs/01-two-block-rank3.md) §2.3 |
| **Motzkin formula** | $\Gamma_{M_\lambda}=\sum_P y^{U(P)}W_B(E(P))$ for every loopless, coloop-free Schubert matroid (unweighted version) | all $\lambda$ | [proofs/02](proofs/02-motzkin-formula.md) |
| **Thm A** | $Z_M$ real-rooted whenever the board has $\le14$ nonempty rows. This includes every shape with $c_k=1$ and $\sum_{i<k}a_i\le15$ | unbounded rank and widths | [proofs/03](proofs/03-residue-families.md) §2 |
| **Thm B** | $Z_M$ real-rooted for every single-column board, for any nonnegative column weight. This includes all shapes $((a,1),(b,1))$ | all ranks | [proofs/03](proofs/03-residue-families.md) §4 |
| Thm C | residue condition (1) strict for cutoffs $(1,\dots,q)$ | all $1\le q<r$ | [proofs/03](proofs/03-residue-families.md) §5 |
| Thm D | (1) strict for every cutoff vector of length $r-2$ (one omission) | all $r\ge3$ | [proofs/03](proofs/03-residue-families.md) §6 |
| Thm E | (1) strict for the two-column vector $(1,r-1)$ | all $r\ge3$ | [proofs/03](proofs/03-residue-families.md) §7 |

Every result extends to added coloops (a factor $(1+t)^c$) and to parallel elements.

**Credit for the Motzkin formula.** The formula, and the outline of its proof, are due to **Per Alexandersson (2026)**, who posted them as a theorem with a proof sketch on <https://www.symmetricfunctions.com/schubertMatroidZ.htm#schubertMatroidZMotzkin>, citing unpublished notes. [proofs/02](proofs/02-motzkin-formula.md) is a self-contained writeup of that sketch. It uses only published inputs:
- **[FS24]** Ferroni–Schröter, valuativity of $Z$;
- **[BV20]** Braden–Vysogorets, the deletion formula;
- **[PXY18]** Proudfoot–Xu–Young, $Z$ of the uniform circuit;
- standard polytope, lattice-path-matroid and Narayana-gamma facts.

Theorems A and B depend on this formula. Theorems 1 and 2 do not.

The ribbon theorem used inside that proof (proofs/02, Lemma 3) was proved earlier, and independently, by S. Raj and by ProgramComputer, both on 25 November 2026. Alexandersson's page cites both proofs in its 26 November update. Snake decompositions of lattice path matroid polytopes are due to Benedetti–Knauer–Valencia-Porras ([arXiv:2303.10458](https://arxiv.org/abs/2303.10458)). proofs/02 makes no claim of novelty.

**Prior computational evidence.** Alexandersson's open-problems page (1 December 2026) reports that the conjecture holds for nested matroids with at most 24 elements and for rank at most 20. His Schubert-matroid page cites unpublished notes for rank at most 27. Theorems A, B, 1 and 2 go beyond these checks, because they hold in **unbounded** rank. We are not aware of earlier proofs of them.

## What is *not* claimed

- **The general conjecture.** It is open. In particular, condition (1) for **all** cutoff vectors would imply the conjecture, by the common-interlacer lemma in [proofs/03](proofs/03-residue-families.md) §1. That general statement is **not** proved.
- **Theorems C, D, E.** These are residue statements about specific cutoff vectors. By themselves they are not real-rootedness theorems for new matroid families, because a board's other column monomials also need (1).
- **Machine checks.** They are finite. Every all-parameter statement rests on the written proof.
- **Variants of the Motzkin formula.** Alexandersson's page also has skew-shape and column-weighted versions; these are not covered.
- **Unaudited material.** The authors' working notebooks contain further sections that were **not** hostile-refereed. These include an exact induction identity for arbitrary cutoff vectors, two-column endpoint offsets, rightmost-root bounds, a rank $\le7$ Hermite-certificate theorem, and a row-append reduction. They are deliberately **excluded** here.

## AI & Verification Disclosure

- **How the proofs were made.** All proofs in this directory were generated by AI models: **GPT-6.2** (OpenAI) and **Claude Opus 5.5** (Anthropic). Each proof was developed alongside exact-arithmetic machine checks.
- **How they were audited.** Each included section was then audited by an **independent, cross-model "hostile referee"**, a separate model session with no shared history with the authoring sessions. The referee was instructed to break the argument. It re-derived steps, re-checked citations against the source texts, and wrote its own independent verification code.
- **What the audits found.** Every section included here **survived** the audit, with no broken step found. The required corrections were citation repairs and five textual errata in [proofs/02](proofs/02-motzkin-formula.md), and they have been applied.
- **No human peer review.** **These proofs have NOT undergone human peer review.** Treat them as carefully checked preprint-quality arguments, not as established results.

### Audit scope (what each referee pass covered)

| Material | Referee pass | Verdict | Notes |
|---|---|---|---|
| [proofs/01](proofs/01-two-block-rank3.md) Thm 1, Cor 1.1–1.2 | round 1 | correct | citation fixes applied (GLXYZ Thm 1.4; XZ eq. numbers; BV simplicity hypothesis) |
| [proofs/01](proofs/01-two-block-rank3.md) Thm 2, Cor 2.1 | round 1 | correct, including the $s=1$ boundary | — |
| [proofs/02](proofs/02-motzkin-formula.md) | dedicated pass | survived | errata E1–E5 applied; independent code R1–R4, C7 |
| [proofs/03](proofs/03-residue-families.md) §1–2 (interlacer, Thm A certificate) | round 1 | correct; was conditional on the Motzkin formula, now proved in 02 | the referee reran the certificate to height 6 and checked $h\le7$ independently; the height-14 certificate was run by the authors' code and by `verify/ --full` |
| [proofs/03](proofs/03-residue-families.md) §3.1–3.4 toolkit | rounds 1–2 | no error found | re-traced in the round-1 middle-band audit, and used and re-checked in the round-2 audit |
| [proofs/03](proofs/03-residue-families.md) §3.5–3.6 (Chebyshev reduction, beta representation) | round 2, indirectly | no error found | inputs to Thms B–D; the referee recomputed $c_k,d_k$ independently for $r\le40$ and checked the conclusions at every root numerically, but issued no separate verdict on these two lemmas; `verify/` checks the identities exactly |
| [proofs/03](proofs/03-residue-families.md) Thms B, C, D, E | round 2 | survived, no broken step | the referee reran the $r\le799$ loops; high-precision checks at every root for $r=800,801,820,1200$ |

**Editorial changes made while packaging** (no mathematical content added):
- removed the superseded Motzkin-route proof of the $s=1$ case from proofs/01;
- unified the shape convention across files;
- renamed the central-binomial ratio to $\nu_m$ to avoid a symbol clash;
- stated the equatorial error bound (proofs/03 §3.4) in the generality its proof gives;
- removed session notes, local paths and references to internal tooling.

## Reproducing the machine checks

**Requirements:** Python ≥ 3.10 and [python-flint](https://pypi.org/project/python-flint/) ≥ 0.7. The Motzkin-formula checker needs only the standard library.

```sh
pip install -r requirements.txt
python verify.py                               # runs all three below; add --full for the exhaustive runs
python verify/verify_two_block.py              # proofs/01   default ~10 s;  --full ~1 min
python verify/verify_motzkin_formula.py        # proofs/02   default ~15 s;  --full ~5 min
python verify/verify_residue_families.py       # proofs/03   default ~10 s;  --full ~10 min (height <= 14, r <= 799)
```

- **Default runs.** Each script finishes in under 30 s on a typical laptop and exits with code 0 if every check passes.
- **`--full`.** This reproduces the exhaustive certificates and the referee-audited ranges: Theorem A for all 16,383 cutoff vectors of height $\le14$, and Theorems B and C for all 159,201 prefixes through rank 799 together with the Newton bridges.
- **Assertions.** Run without `python -O`; the checks use assertions.

## Layout

```
README.md                      this file
OBSTRUCTIONS.md                15 falsified global proof mechanisms, with exact smallest witnesses
requirements.txt
proofs/
  01-two-block-rank3.md        Theorems 1, 2 (+ corollaries): first-block rank two or three
  02-motzkin-formula.md        Alexandersson's Motzkin + non-nesting rook formula, full proof
  03-residue-families.md       common interlacer; Theorems A-E
verify/
  verify_two_block.py          checks for proofs/01
  verify_motzkin_formula.py    independent checks for proofs/02 (stdlib only)
  verify_residue_families.py   checks for proofs/03 and selected OBSTRUCTIONS witnesses
```

This package supersedes an earlier note on two-block nested matroids. That note's family, an $(r-1)$-set together with an $m$-set of which at most two elements may appear in a basis, is the shape $((2,m-2),(r-2,1))$, the case $s=1$ of Theorem 1.

## References

- P. Alexandersson, *Real-rooted open problems* and *Z-polynomials of Schubert matroids*, <https://www.symmetricfunctions.com/>, 2026.
- T. Braden, A. Vysogorets, Kazhdan–Lusztig polynomials of matroids under deletion, *Electron. J. Combin.* 27 (2020) P1.17, [arXiv:1909.09888](https://arxiv.org/abs/1909.09888).
- L. Ferroni, B. Schröter, Valuative invariants for large classes of matroids, *J. London Math. Soc.* 110(3) (2024) e12984, [arXiv:2208.04893](https://arxiv.org/abs/2208.04893).
- A. L. L. Gao, L. Lu, M. H. Y. Xie, A. L. B. Yang, P. B. Zhang, The Kazhdan–Lusztig polynomials of uniform matroids, [arXiv:1806.10852](https://arxiv.org/abs/1806.10852).
- N. Proudfoot, Y. Xu, B. Young, The Z-polynomial of a matroid, *Electron. J. Combin.* 25 (2018), [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
- M. H. Y. Xie, P. B. Zhang, Real-rootedness of the Z-polynomials of sparse paving matroids and strict interlacing for uniform matroids, [arXiv:2609.07636](https://arxiv.org/abs/2609.07636).
