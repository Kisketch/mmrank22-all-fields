# A Lower Bound of 22 for $3 \times 3$ Matrix Multiplication over Every Field

**Author:** Xiangtian Guan (Student, Beijing Institute of Technology, Beijing, China)  
[Read the manuscript (PDF, 141 pages)](01_paper/main.pdf) · [Proof map](CLAIMS_MAP.md) · [Lean replay](03_lean_formalization/README.md) · [Verification records](05_verification_records/) · [Repository](https://github.com/Kisketch/mmrank22-all-fields)

**Status** · Research manuscript and accompanying code. The result concerns exact bilinear rank. Whether 22 products suffice in general remains open here.

---

## Main Result & Significance

We prove over **every** field $k$ (arbitrary characteristic, finite or infinite, perfect or imperfect, including $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$, and every finite field $\mathbb{F}_q$) that the exact bilinear tensor rank of $3 \times 3$ matrix multiplication satisfies

$$22 \le R_k(\langle 3, 3, 3 \rangle) \le 23.$$

- **Historical & theoretical significance:** Narrows the 50-year general-field problem between Laderman (1976, $\le 23$) and Bläser (2003, $\ge 19$) / Ivanov (2026, $\ge 21$) to $\{22, 23\}$ in every characteristic, lifting prior restricted-domain bounds ($\ge 22$ over $\mathbb{Z}$, $= 23$ over $\mathbb{F}_2$ and $\mathbb{Z}$) to the universal all-fields quantifier $\forall k$.
- **Strassen threshold & practical impact:** Because $\log_3 21 \approx 2.7712 < \log_2 7 \approx 2.8074 < \log_3 22 \approx 2.8136$ ($3^{\log_2 7} \approx 21.85$), ruling out $r = 21$ over every field proves that **no exact bilinear $3 \times 3$ base kernel over any field can surpass Strassen's $2\times 2$ asymptotic exponent $\log_2 7$**, closing the exact bilinear search space $r \le 21$ for automated discovery systems (RL, SAT, flip-graph search).

The manuscript (`01_paper/main.pdf`, 141 pages) is **completely self-contained**: every theorem, capacity minor ($26\times 26$ unimodular $\mathbb{Z}$-Koszul pivots), cross-slot intersection case ($35$ zero-set cells and $17$ boundary tuples), pencil disjunction, algebraic descent calculation, terminal projection contradiction, and Laderman's $23$-term integral upper-bound table appears in full in the paper without external file dependencies.

### Relation to Prior & Independent Work

- **Priority & core contribution:** To the best of our knowledge, this work provides the **first complete, self-contained human-readable mathematical proof** that $R_k(\langle 3,3,3\rangle) \ge 22$ over every field, together with an **independently verifiable Lean~4.37.1 formalization** (`Root33` and `Ext`) verifying the full interval $[22, 23]$ using only the three standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Length $\le 20$ foundation:** Both the mathematical proof (Appendix A) and the Lean~4.37.1 formalization build on Andrey Ivanov's conductor spaces and Apache-2.0 Lean~4 library [`AIV5/mmrank21`](https://github.com/AIV5/mmrank21) (commit `bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777`, DOI `10.5281/zenodo.23324839`).
- **Contemporaneous independent Lean~4 repository (`AIV5/mmrank22`):** Contemporaneously and independently (December 15, 2026), A.~Ivanov released an unreviewed Lean~4 repository [`AIV5/mmrank22`](https://github.com/AIV5/mmrank22) (commit `155017bf97c13f192d23ec5da7fecf4e01deab46`, without a human-readable paper) proving $R_k(\langle 3,3,3\rangle) \ge 22$ via a different $16$-index two-check rectangle reduction ($\ge 13$). Both developments await full community peer review; our architecture (fixed-representative $G_6$ classification, unimodular $\mathbb{Z}$-Koszul minors, upfront $D_0$, and the `Root33` fiber-squeeze formalization) is independent.

### Acknowledgments

The author is a student at Beijing Institute of Technology and gratefully acknowledges Beijing Institute of Technology for its academic training, supportive research environment, and institutional resources.

---

## Complete Directory Layout

| Path | Contents |
|---|---|
| `01_paper/main.pdf` | Compiled 141-page self-contained manuscript (0 LaTeX/BibTeX errors; 0 undefined references or citations) |
| `01_paper/main.tex`, `references.bib`, `main.bbl`, `00README.json`, `figures/` | Complete LaTeX source, 51 verified BibTeX references, and 6 exact-data vector PDF figures |
| `01_paper/scripts/` | Exact figure generator (`generate_figures.py`) and worked-example verifier (`verify_examples.py`) |
| `03_lean_formalization/` | Pinned Lean 4.37.1 proof sources: `01_core_noExact21_Root33/Root33/src/` (1,133 `.lean` files, `noExact21`), `01_core_noExact21_Root33/Type33/` (2 `.lean` files, specification bridge), and `02_unified_22_to_23_Ext/` (1,143 `.lean` files, `rank333_in_22_23`) |
| `04_verification_scripts/` | Standalone offline verification suite (`verify_all_offline.py`, `minors.py`, `verify_joins.py`, `verify_examples.py`, `35.csv`, `17.csv`, `laderman23.json`) |
| `05_verification_records/` | Recorded `#print axioms` verification outputs (`root33_axioms.log`, `unified_axioms.log`) |
| `CLAIMS_MAP.md` | Exact mapping from every theorem, table, and figure in `main.pdf` to scripts and Lean declarations |
| `CITATION.cff`, `LICENSE`, `LICENSE-MANUSCRIPT.txt`, `NOTICE`, `THIRD_PARTY_NOTICES.md` | Citation metadata and Apache-2.0 / manuscript / upstream attribution files |
| `SHA256SUMS.txt` | Cryptographic SHA-256 manifest covering all distributed files except the manifest itself |

---

## Offline Verification

Run these checks from a clean checkout with Python 3.13 and SymPy 1.14.0. Use the pinned requirements for figure generation. The offline checks cover finite computations and file integrity. The Lean replay is separate and follows its own proof of the theorem. See [the formalization notes](03_lean_formalization/README.md) for the exact source scope.

Install the pinned Python dependencies (`pip install -r requirements.txt`) and run:

```bash
python 04_verification_scripts/verify_all_offline.py
```

This checks in a few seconds:
1. **Unimodular $\mathbb{Z}$-Koszul $26\times 26$ minors (`minors.py`):** Exact integer singleton-pivot Laplace expansions yielding $\det M_1 = -1$ and $\det M_2 = +1$ (Theorem 3.4, Table 3).
2. **Finite interfaces (`verify_joins.py`):** Acyclicity of the 18-node dependency graph, independence of $D_0$, all $6 \times 9^3 = 4{,}374$ $G_6$-orientation Brent trace-unit identities, $12 \to 8$ conductor reduction, and exhaustive $8^6 = 262{,}143 + 1$ profile split (Lemma 2.1, Theorem 5.1, Table 5).
3. **Exact $\mathbb{Q}$ worked examples (`verify_examples.py`):** Strassen's $\langle 2,2,2\rangle$ length-7 conductors $(d,e,z) = (3,3,1)$; all 729 Brent equations of Laderman's length-23 algorithm; all 18 disjoint support sets ($d,e \ge 3$); and exact rational row reduction at $\eta = (1,2,4)^\top$ giving stacked ranks $(20, 23)$ and $(d,e,z) = (3,3,0)$ across all six orientations (Example 2.3; coefficient table in Appendix F).
4. **Archived $D_0$ enumeration tables:** Checks the row counts of `35.csv` (35 zero-set cells) and `17.csv` (17 boundary dimension tuples) matching Figure 18 and Appendix B.2.
5. **Integrity & hygiene:** Verifies 100% of entries in `SHA256SUMS.txt` across the entire package (including all Lean 4.37.1 source files) and confirms no matches for the listed legacy path and URL patterns.

---

## Lean 4.37.1 Formal Verification Replay

The first build needs Git, Lean and access to the dependencies. Both Lean workspaces pin `leanprover/lean4:v4.37.1` and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (see `03_lean_formalization/README.md` for full details):

```bash
# 1. Core length-21 exclusion (noExact21)
cd 03_lean_formalization/01_core_noExact21_Root33/Root33/src
lake exe cache get
lake build R21.Final
lake env leanchecker --fresh -v R21.Final

# 2. Unified all-field interval [22, 23] (rank333_in_22_23)
cd ../../../02_unified_22_to_23_Ext
lake exe cache get
lake build Unified
lake env leanchecker --fresh -v Unified
```

Checking `#print axioms noExact21`, `#print axioms bilinearLengthAtLeast22`, and `#print axioms rank333_in_22_23` returns only `[propext, Classical.choice, Quot.sound]` (recorded in `05_verification_records/`).

---

## Licensing

- Code, Lean 4 formalizations, and verification scripts: **Apache License 2.0** (`LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES.md`).
- Manuscript prose and figures: **All rights reserved** (`LICENSE-MANUSCRIPT.txt`).
