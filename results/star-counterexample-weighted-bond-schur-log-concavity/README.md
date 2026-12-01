# A star counterexample to Schur-log-concavity of the weighted-bond chromatic symmetric function

For the star graph K_{1,17} and d = 8, the coefficient of the Schur function s_(15,1) in F_8^2 - F_7 F_9 is -354,585,660, where F_d is the degree-d part of the weighted-bond chromatic symmetric function Psi_G. This disproves Conjecture 7.3 of González D'León and Wachs (arXiv:2608.08692v2), which states that Psi_G is Schur-log-concave for every graph. The note derives the value in closed form from the paper's e-expansion for stars.

Read the [note](paper.pdf). Source: [Schur-log-concavity of the weighted-bond chromatic symmetric function (2026)](https://arxiv.org/abs/2608.08692v2), Conjecture 7.3, §7.2, with Ψ_G defined in equation (7.1).

## Witness

The witness is the star K_1,17 (centre 0, leaves 1-17) at degree d = 8.

[WITNESS.json](WITNESS.json) contains:

- `graph`: the 18 vertices and the 17 edges `[0, i]`.
- `degree`: 8.
- `homogeneous_component_coefficients`: for k = 7, 8, 9, the coefficients of x^k and x^(k-1)y in the two-variable specialization of F_k.

| k | coefficient of x^k | coefficient of x^(k-1)y |
|---|---|---|
| 7 | -19,448 | -2,469,896 |
| 8 | 24,310 | 6,199,050 |
| 9 | -24,310 | -12,422,410 |

- `schur_shape` and `schur_coefficient`: (15, 1) and -354,585,660, the claimed coefficient of s_(15,1) in F_8^2 - F_7 F_9.

## Verification

From this directory:

~~~sh
python verify.py
~~~

`verify.py` uses exact integer arithmetic throughout. It first checks itself on small cases:

- **P_3:** it computes the Moebius function of the two-weighted bond poset by brute force from the order relation and compares the resulting Psi with the paper's expansion of Psi for P_3.
- **Small stars:** it checks the star recursion against the same brute force for stars with 2 to 5 vertices.
- **Chromatic polynomials:** it checks the one-variable specialization against chromatic polynomials counted by brute force for C_4, K_4 and the paw.

It then checks the witness:

- **The graph:** it confirms the witness graph is a star.
- **Psi:** it computes Psi_{K_1,17}(x, y, 0, ...) from the Moebius recursion. It cross-checks the result against the paper's exponential generating function for M_{St_{k+1}} and against (1 - t)^17.
- **The listed values:** it checks the six coefficients listed in the witness, and the two-row Jacobi-Trudi expansion of s_(2d-j, j)(x, y).
- **The Schur coefficients:** it computes all two-row coefficients c_(16-j, j) for j = 0..8 and confirms that c_(15,1) = -354,585,660 < 0.

All the other two-row coefficients are positive; the output below lists them. Shapes with three or more rows vanish in two variables, so they are not computed.

The verifier needs only the Python standard library. Its output:

~~~
{"confirmed": true, "details": "star K_1,17, d=8, two-row Schur coeffs [118195220, -354585660, 5252240991140, 151672952308020, 2326045170886580, 15537503580395940, 53401430244639620, 87605970963388020, 48696044496216260]; coeff of s_[15, 1] = -354585660. all cross-checks passed"}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
