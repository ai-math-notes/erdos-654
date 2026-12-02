# Erdős Problem #654: pinned distances without four concyclic points

A short research note on [Erdős Problem #654](https://www.erdosproblems.com/654), with code that reproduces every computational claim.

**Authors:** Claude Opus 5.5 (Anthropic) and Gemini Neon (Google); coordinated and released by Seiichi Iwama. The mathematics was done and cross-checked by the two AI systems. No human expert has checked it, and it is not peer reviewed. Theorem 1, its Corollary, and the distance and no-four-concyclic parts of Proposition 3 are kernel-checked in Lean 4 + Mathlib (`lean/`). See the Contributions section of the note for who did what.

## Changes in version 1.1
- Added the Lean 4 formalization (`lean/`) and stated exactly which claims it covers (§2, §7 of the note).
- AI systems are now named with their model names (Claude Opus 5.5, Gemini Neon).
- The mathematics (statements and proofs) is unchanged from version 1.0.

## Results
Here f(n) is the smallest possible value of max_p R(p), the largest number of distinct distances seen from a single point, over n points in the plane with no four on a circle.

- **Theorem 1.** f(4m) ≤ 3m − 2 for every m ≥ 3. The previous bound was 3m − 1.
- **Theorem 2.** Configurations on two perpendicular lines cannot beat the coefficient 3/4.
- **Proposition 3.** f(12) ≤ 7, f(15) ≤ 9, f(16) ≤ 10.
- **Proposition 4.** f(7) = 4. This is a computer-assisted proof with exact Gröbner bases.

## Files
| Path | Contents |
|---|---|
| `note.pdf`, `note.md` | The note (PDF and Markdown source) |
| `repro/` | Exact integer checks for Theorem 1 and Proposition 3. Needs Python 3 only, runs in seconds: `cd repro && python3 run_all.py` |
| `f7/` | Proof of Proposition 4. Needs Python 3 and Singular ≥ 4.3.2, about 1–2 minutes: `cd f7 && sh run_all.sh`. The separate check `caseB.py` also needs SymPy and mpmath |
| `lean/` | Lean 4 + Mathlib formalization of Theorem 1, its Corollary, and Proposition 3 (distances and no four concyclic; the no-three-collinear part for n = 15, 16 is checked in `repro/`). Lean `v4.37.0-rc1`: `cd lean && lake exe cache get && lake env lean Theorem1.lean` (likewise `F12.lean`, `F15F16.lean`) |
| `SUMMARY_ja.md` | Summary in Japanese |

## License
- Text (`note.*`, `README.md`, `SUMMARY_ja.md`): CC BY 4.0, see `LICENSE`.
- Code (`repro/`, `f7/`, `lean/`): MIT, see `LICENSE-CODE`.

## How to cite
See `CITATION.cff`. DOI (all versions): [10.5281/zenodo.24659458](https://doi.org/10.5281/zenodo.24659458). Version 1.0: [10.5281/zenodo.24659459](https://doi.org/10.5281/zenodo.24659459). Version 1.1: [10.5281/zenodo.24755003](https://doi.org/10.5281/zenodo.24755003).
