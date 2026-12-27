# Third-Party Notices & Upstream Attribution

The companion Lean 4.37.1 formalization (`Root33` and `Ext`) integrates and adapts the open-source Lean 4 library **`mmrank21`** (closing all $r \le 20$, proving $R_K(\langle 3,3,3\rangle) \ge 21$ over every field $K$).

## `mmrank21` (Apache License, Version 2.0)

- **Upstream pin:** `https://github.com/AIV5/mmrank21` at commit `bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777` (upstream v0.1.1 DOI `10.5281/zenodo.23324839`).
- **Exact upstream `NOTICE` text:**
  > A lower bound of 21 for 3 x 3 matrix multiplication over every field  
  > Copyright 2026 Andrey Ivanov  
  >
  > This project is licensed under the Apache License, Version 2.0.  
  > See LICENSE for the complete terms.  
  >
  > Lean, mathlib, and other separately installed dependencies retain their  
  > own copyright notices and licenses.
- **Modifications for Lean `4.37.1` / Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (Apache-2.0 §4(b)):**
  - `Root33/src/MMRank/` (`194` files; omits `PublicTheorem.lean`) and `Ext/MMRank/` (`195` files; all `194` shared files identical between `Root33` and `Ext`):
    - `183` files: added `set_option autoImplicit false` only.
    - `11` files (`BasisFrameMatrices`, `CoordinateProductGrowth`, `JointSymmetrizerPairCapacity`, `LinearRankSum`, `ProjectiveFrameCoordinates`, `QuadraticHyperplane`, `RankFactorization`, `RankOneFourSpace`, `RegularMatrixPencil`, `SupportedTestSpace`, `TwoDimensionalResolventGeometry`): minimal Lean `4.37.1` / Mathlib API compatibility adjustments (e.g., `Matrix.finrank_range_mulVecLin`, explicit imports instead of `Mathlib.Tactic`, `Matrix.single_apply`).
    - `MMRank/PublicTheorem.lean`: public statement unchanged; unused by `Root33` and `Bound33a.lean`, and imported inside `Ext` via `Rank333Unified/Range21To23.lean`.
- **Downstream wiring inside `Root33` and `Ext`:**
  - `R21/Length.lean` invokes `MMRank.ExactAlgorithm.length_bound_twenty_one` (`R21.length_ge_21`), closing all $r \le 20$.
  - `Ext/Bound33a.lean` combines `R21.length_ge_21` with `noExact21` (`R21/Final.lean`) to prove `bilinearLengthAtLeast22`.
  - `Ext/Unified.lean` joins `bilinearLengthAtLeast22`, `Rank333/Laderman23.lean` (`by decide`), and `Rank333Unified/Range21To23.lean` to prove `rank333_in_22_23` ($22 \le R_K(\langle 3,3,3\rangle) \le 23$).
