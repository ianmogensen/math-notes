# A width-two poset with a negative order-polynomial coefficient

[Conjectures 7.1 and 1.5(i) of Ferroni, Morales, and Panova](https://arxiv.org/html/2503.16403v3#S7.SS1) assert nonnegative coefficients for the weak order polynomial of a width-two poset. The [note](paper.pdf) gives a 56-element counterexample with two chains and a negative linear coefficient.

From this directory:

~~~sh
python verify.py
~~~

The verifier reads [witness.json](witness.json), derives all 800 ideals from its relation, counts weak order-preserving maps, and checks all coefficients of $56!\,\Omega(P;t)$ exactly. The note is unrefereed.
