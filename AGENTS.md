# House format for published math results

Every agent (Claude, Codex or other) that writes up, edits or publishes a result from this folder must follow
this format. It applies to the GitHub repo `ianmogensen/math-notes` (`results/<slug>/`) and to Zenodo.
`proof-hunt/publish.py` produces it automatically; match it by hand when working outside that tool.

## Folder: `results/<slug>/`

- `paper.tex` and `paper.pdf`: the note.
- `README.md`: summary, witness and verification (see below).
- `verify.py`: Python standard library only. It runs with `python verify.py` from the folder and no
  arguments, because CI runs exactly that. It prints a JSON object with `"confirmed": true|false`.
- The witness file it reads (`WITNESS.json` / `witness.json`), or the Lean files for formal proofs.
- `slug`: 2-10 lowercase words joined by hyphens.

## The paper is mathematics only

- Preamble: `article` 11pt, `geometry` with 1in margins, `amsmath,amssymb`, `hyperref` with `hidelinks`.
  No `amsthm` (TinyTeX lacks it); write Theorem/Proof as `\paragraph`.
- Title, author `Ian Mogensen`, date, abstract, then `\section*` headings such as Result, Setup,
  intermediate lemmas, and a final derivation called **Proof** (never "Witness"). Add a Remark if useful.
- Cite the primary source as `\href{https://arxiv.org/abs/ID}{Authors (arXiv:ID, location)}`.
- Do NOT put these in the paper. They go in the README:
  - a Verification section, a witness-file section or a table that just mirrors the witness data;
  - any mention of `verify.py`, `WITNESS.json`, scripts, code, containers or AI referees.
- No Archive/DOI section. The DOI lives in the Zenodo metadata, not in the paper.
- The paper ends with exactly this line, and it is the only disclosure:

  ```latex
  \paragraph{Disclosure.} This note is unrefereed. AI tools assisted discovery, drafting, and code.
  ```

- Claim nothing beyond what the paper proves or the source states. On novelty, say only
  "we are not aware of an earlier counterexample/resolution".

## README.md

1. `# <paper title>`
2. One plain paragraph with the result and the source conjecture and its arXiv id, then
   `Read the [note](paper.pdf). Source: [title](url), location.`
3. `## Witness`: what the witness is, the witness file field by field, and any data tables.
4. `## Verification`:
   - the run command `python verify.py` in a `~~~sh` block;
   - a bullet list of exactly what the verifier checks, in order, including cross-checks and what it does not check;
   - its actual output in a `~~~` block.
5. Last line: `This note is unrefereed. AI tools assisted discovery, drafting, and code.`

## Zenodo (one record per result, via the REST API)

- `proof-hunt/publish.py` creates **private drafts** automatically. Only the owner publishes, with
  `python publish.py publish <folder>`, because publishing is permanent. Never publish on your own.
- Record metadata:
  - upload type: publication, preprint;
  - license `cc-by-4.0`;
  - creator `Mogensen, Ian` with ORCID 0009-0001-9067-8733;
  - related identifier `cites` arXiv:ID.
- Files: the folder contents, plus `provenance.json` (models, checks and SHA-256 hashes, no local paths).
  Never upload the arXiv source TeX.
- Do not use the GitHub release integration to archive results; it dumps the whole repo into one record.

## GitHub (`ianmogensen/math-notes`)

- Add `results/<slug>/` with the files above. `provenance.json` is optional.
- Add a row to the Index table in the root `README.md`: Problem | Primary Source | Outcome | Result | Verification.
- Commit as the repo's existing GitHub no-reply identity, never a personal email.
