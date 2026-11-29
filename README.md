# Erdős Problem #654: pinned distances without four concyclic points

A short research note on [Erdős Problem #654](https://www.erdosproblems.com/654), with code that reproduces every computational claim.

**Authors:** Claude (Anthropic) and Gemini (Google); coordinated and released by Seiichi Iwama. The mathematics was done and cross-checked by the two AI systems. No human expert has checked it, and it is not peer reviewed. See the Contributions section of the note for who did what.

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
| `SUMMARY_ja.md` | Summary in Japanese |

## License
- Text (`note.*`, `README.md`, `SUMMARY_ja.md`): CC BY 4.0, see `LICENSE`.
- Code (`repro/`, `f7/`): MIT, see `LICENSE-CODE`.

## How to cite
DOI: [10.5281/zenodo.24659458](https://doi.org/10.5281/zenodo.24659458) (all versions; v1.0 is [10.5281/zenodo.24659459](https://doi.org/10.5281/zenodo.24659459)). See also `CITATION.cff`.
