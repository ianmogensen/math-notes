# Nonnegative rank of Liu's threefold 1-product

For the $24\times39$ matrix $S$ in [Liu, arXiv:2611.33631v1, §3](https://arxiv.org/html/2611.33631v1#S3), the [note](paper.pdf) proves that $\operatorname{rank}_{+}(S\otimes_1 S\otimes_1 S)=41$ over the reals. Liu's §§3–5 give the matrix and the one- and two-factor results.

From this directory:

~~~sh
python verify.py
~~~

The verifier reconstructs $S$ and checks that the specified 41 generators reproduce every entry of all 59,319 stacked columns with nonnegative integer coefficients. The written lower bound applies to arbitrary real nonnegative factorizations. The note is unrefereed.
