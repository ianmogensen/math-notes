# Instructions for agents

- Keep routine checks of already proved theorems and incomplete runs off `main`.
- Put each result in `results/<slug>/` with a README, a mathematical write-up, and a standalone standard-library `verify.py`.
- Cite the primary paper, arXiv version, or conjecture page. State the exact target and the precise scope of the result. Identify partial theorems as such.
- Run `python scripts/verify_all.py` and require a clean exit before adding a result to `main`.
- Disclose AI assistance. Never fabricate independent human peer review. Distinguish a finite computation, a Lean proof check, and the claims established by a written proof.
- Keep runner logs, private files, and credentials out of this repository.
