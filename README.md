# A Lower Bound of 22 for $3 \times 3$ Matrix Multiplication over Every Field

**Author:** Xiangtian Guan (Student, Beijing Institute of Technology, Beijing, China) · **Email:** `1120262005@bit.edu.cn` · **ORCID:** [0009-0003-5750-4998](https://orcid.org/0009-0003-5750-4998)  
[Read the manuscript (PDF, 145 pages)](01_paper/main.pdf) · [Proof map](CLAIMS_MAP.md) · [Lean replay](03_lean_formalization/README.md) · [Verification records](05_verification_records/) · [Repository](https://github.com/Kisketch/mmrank22-all-fields)

**Status:** Research manuscript and accompanying code (December 2026). The result concerns exact bilinear rank over arbitrary fields; whether 22 products suffice over $\mathbb{Q}$ or $\mathbb{C}$ remains open.

---

## Revision 1.2.0

The December 28 revision expands the descent proof in Appendix D, clarifies the support and dimension counts in Section 4 and Appendix B, and makes the coordinate convention for the Koszul map explicit. The rank interval, Lean sources and archived kernel replay logs are unchanged. Section 7.5 retains the current two-sentence disclosure. The DOI in Section 7 identifies the earlier archive of the formalization and verification records.

## Main Result & Significance

We prove over **every** field $k$ (arbitrary characteristic, finite or infinite, perfect or imperfect, including $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$, and every finite field $\mathbb{F}_q$) that the exact bilinear tensor rank of $3 \times 3$ matrix multiplication satisfies

$$22 \le R_k(\langle 3, 3, 3 \rangle) \le 23.$$

- **Historical & theoretical significance:** Narrows the 50-year general-field problem between Laderman (1976, $\le 23$) and Bläser (2003, $\ge 19$) / Ivanov (2026, $\ge 21$) to $\{22, 23\}$ in every characteristic, lifting prior restricted-domain bounds ($\ge 22$ over $\mathbb{Z}$, $= 23$ over $\mathbb{F}_2$ and $\mathbb{Z}$) to the universal all-fields quantifier $\forall k$.
- **Strassen direct-recursion threshold & search impact:** Fix a field $k$ and a length-$r$ exact bilinear formula for $3\times 3$ matrix multiplication over $k$. For $n = 3^m$, direct block recursion over $k$ (or any unital associative $k$-algebra) makes $r^m = (3^m)^{\log_3 r} = n^{\log_3 r}$ scalar multiplication calls. Because $\log_3 21 \approx 2.7712 < \log_2 7 \approx 2.8074 < \log_3 22 \approx 2.8136$ ($3^{\log_2 7} \approx 21.85$), ruling out $r = 21$ over every field shows that no fixed exact bilinear $3 \times 3$ base formula over any field can beat Strassen's $2\times 2$ direct-recursion exponent $\log_2 7$, and rules out exact bilinear $3\times 3$ searches of length $\le 21$ over every field. This concerns direct recursion with a fixed base formula and gives no general lower bound on $\omega$.

The manuscript (`01_paper/main.pdf`, 145 pages) is **completely self-contained**: every theorem, capacity minor ($26\times 26$ unimodular $\mathbb{Z}$-Koszul pivots), cross-slot intersection case ($35$ zero-set cells and $17$ boundary tuples), pencil disjunction, algebraic descent calculation, terminal projection contradiction, and Laderman's $23$-term integral upper-bound table appears in full in the paper without external file dependencies.

### Relation to Prior & Contemporaneous Work

- **Written proof & separate Lean formalization:** We give a complete, self-contained written mathematical proof that $R_k(\langle 3,3,3\rangle) \ge 22$ over every field—using fixed-representative six-orientation classification under $G_6$, two unimodular $\mathbb{Z}$-Koszul $26\times 26$ minors certifying the $4$-dimensional capacity bound uniformly over $\operatorname{Spec}\mathbb{Z}$, and the upfront cross-slot intersection theorem $D_0$—accompanied by a separate, independently verifiable Lean 4.37.1 formalization (`Root33` and `Ext`) of the full interval $[22, 23]$ using only `[propext, Classical.choice, Quot.sound]`.
- **Length $\le 20$ foundation:** Both the written proof (Appendix A) and the Lean 4.37.1 formalization build on Andrey Ivanov's conductor spaces and Apache-2.0 Lean 4 library [`AIV5/mmrank21`](https://github.com/AIV5/mmrank21) (commit `bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777`, DOI `10.5281/zenodo.23324839`).
- **Contemporaneous Lean 4 repository (`AIV5/mmrank22`):** Contemporaneously (December 15, 2026), A. Ivanov also obtained the all-fields lower bound $R_k(\langle 3,3,3\rangle) \ge 22$ in an unreviewed Lean 4 repository [`AIV5/mmrank22`](https://github.com/AIV5/mmrank22/tree/155017bf97c13f192d23ec5da7fecf4e01deab46) (commit `155017bf97c13f192d23ec5da7fecf4e01deab46`, without a companion written paper) via a different $16$-index two-check rectangle reduction ($\ge 13$). Both works await community peer review; Section 7.1 of the manuscript compares the approaches in detail.

### Acknowledgments

The author is a student at Beijing Institute of Technology and thanks Beijing Institute of Technology for his education and academic training.

---

## Complete Directory Layout

| Path | Contents |
|---|---|
| `01_paper/main.pdf` | Compiled 145-page self-contained manuscript (0 LaTeX/BibTeX errors; 0 undefined references or citations; embedded PDF title/author/ORCID metadata) |
| `01_paper/main.tex`, `references.bib`, `main.bbl`, `00README.json`, `figures/` | Complete LaTeX source, 51 verified BibTeX references, and 6 exact-data vector PDF figures |
| `01_paper/scripts/` | Exact figure generator (`generate_figures.py`) and worked-example verifier (`verify_examples.py`) |
| `03_lean_formalization/` | Pinned Lean 4.37.1 proof sources (2,278 `.lean` files total): `01_core_noExact21_Root33/Root33/src/` (1,133 `.lean` files, `noExact21`), `01_core_noExact21_Root33/Type33/` (2 `.lean` files, specification bridge), and `02_unified_22_to_23_Ext/` (1,143 `.lean` files transitively imported by `Unified`, `rank333_in_22_23`) |
| `04_verification_scripts/` | Standalone offline verification suite (`verify_all_offline.py`, `minors.py`, `verify_joins.py`, `verify_examples.py`, `35.csv`, `17.csv`, `laderman23.json`) |
| `05_verification_records/` | Recorded `#print axioms` verification outputs (`root33_axioms.log`, `unified_axioms.log`) |
| `CLAIMS_MAP.md` | Exact mapping from every theorem, table, and figure in `main.pdf` to scripts and Lean declarations |
| `CITATION.cff`, `LICENSE`, `LICENSE-MANUSCRIPT.txt`, `NOTICE`, `THIRD_PARTY_NOTICES.md` | Citation metadata (with ORCID) and Apache-2.0 / manuscript / upstream attribution files |
| `SHA256SUMS.txt` | Cryptographic SHA-256 manifest covering all distributed files except the manifest itself |

---

## Offline Verification

Run these checks from a clean checkout with Python 3.13 and SymPy 1.14.0 (`pip install -r requirements.txt`). The offline checks cover finite computations and file integrity; the Lean replay is separate and follows its own proof chain (see `03_lean_formalization/README.md`).

```bash
python 04_verification_scripts/verify_all_offline.py
```

This checks in a few seconds:
1. **Unimodular $\mathbb{Z}$-Koszul $26\times 26$ minors (`minors.py`):** Exact integer singleton-pivot Laplace expansions yielding $\det M_1 = -1$ and $\det M_2 = +1$ (Theorem 3.4, Table 3).
2. **Finite interfaces (`verify_joins.py`):** Acyclicity of the 18-node dependency graph, independence of $D_0$, all $6 \times 9^3 = 4{,}374$ $G_6$-orientation Brent trace-unit identities, $12 \to 8$ conductor reduction, and exhaustive $8^6 = 262{,}143 + 1$ profile split (Lemma 2.1, Theorem 5.1, Table 5).
3. **Exact $\mathbb{Q}$ worked examples (`verify_examples.py`):** Strassen's $\langle 2,2,2\rangle$ length-7 conductors $(d,e,z) = (3,3,1)$; all 729 Brent equations of Laderman's length-23 algorithm; all 18 disjoint support sets ($d,e \ge 3$); and exact rational row reduction at $\eta = (1,2,4)^\top$ giving stacked ranks $(20, 23)$ and $(d,e,z) = (3,3,0)$ across all six orientations (Example 2.3; coefficient table in Appendix F).
4. **Archived $D_0$ enumeration tables:** Checks row counts and file integrity of `35.csv` (35 zero-set cells) and `17.csv` (17 boundary dimension tuples); the mathematical justifications for all cases appear in Appendix B of `01_paper/main.pdf`.
5. **Integrity & hygiene:** Verifies 100% of entries in `SHA256SUMS.txt` across the entire package (including all 2,278 Lean 4.37.1 source files) and confirms zero local-path, retracted-link, or internal-document leaks.

---

## Lean 4.37.1 Formal Verification Replay

Both Lean workspaces pin `leanprover/lean4:v4.37.1` and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (see `03_lean_formalization/README.md` for details):

```bash
# 1. Core length-21 exclusion (noExact21; 9,053 Lake jobs)
cd 03_lean_formalization/01_core_noExact21_Root33/Root33/src
lake exe cache get R21.Final
lake build R21
lake env leanchecker --fresh -v R21.Final

# 2. Unified all-field interval [22, 23] (rank333_in_22_23; 9,081 Lake jobs)
cd ../../../02_unified_22_to_23_Ext
lake exe cache get Unified
lake build Unified
lake env leanchecker --fresh -v Unified
```

The archived verification records show that both workspaces (`Root33` and pruned `Ext`) were cold-replayed end-to-end, exiting `0` on `lake build` and `lake env leanchecker --fresh -v`. Checking `#print axioms` on `noExact21`, `rootMatchesStandard`, `bilinearLengthAtLeast22`, `Rank333.laderman_is_valid`, and `rank333_in_22_23` returns only `[propext, Classical.choice, Quot.sound]` (full cold-replay transcripts recorded in `05_verification_records/`). On Windows, extract to a short path (e.g., `C:\mmrank22\`) to avoid the 260-character path limit; see `03_lean_formalization/README.md` for details.

---

## Licensing

- Code, Lean 4 formalizations, and verification scripts: **Apache License 2.0** (`LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES.md`).
- Manuscript prose and figures: **All rights reserved** (`LICENSE-MANUSCRIPT.txt`).
