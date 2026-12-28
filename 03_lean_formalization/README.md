# Lean 4.37.1 Formalization Workspaces

This directory contains the Lean 4.37.1 source modules for the formalization described in Section 6 of `../01_paper/main.pdf` (build caches `.lake/` excluded).

The Core (`Root33`) and `Type33` workspaces are preserved in full. The `Ext` workspace includes exactly the 1,143 local modules transitively imported by the `Unified` entry point (including `Unified.lean` itself), omitting 83 unimported auxiliary modules. All 2,278 retained `.lean` files are byte-identical to the original verified sources, and **both packaged workspaces (`Root33` and pruned `Ext`) have been cold-replayed end-to-end directly from the release archive** via `lake exe cache get`, `lake build`, `lake env leanchecker --fresh -v`, and `#print axioms`, exiting `0` with only `[propext, Classical.choice, Quot.sound]` (transcripts in `../05_verification_records/`).

## Toolchain Pins

- **Lean:** `leanprover/lean4:v4.37.1`
- **Mathlib:** commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`

## Workspaces

| Path | Files | Root Entry Point | Main Theorem |
|---|---:|---|---|
| `01_core_noExact21_Root33/Root33/src/` | 1,133 `.lean` + manifests | `R21.Final` | `noExact21` ($R_K(\langle 3,3,3\rangle) \neq 21$ in trace-paired $BA$ form over every field $K$) |
| `01_core_noExact21_Root33/Type33/` | 2 `.lean` + logs | `Type33/Bridge.lean` | Definitional equivalence between `noExact21` and a Mathlib-only target statement |
| `02_unified_22_to_23_Ext/` | 1,143 `.lean` + manifests | `Unified` | `rank333_in_22_23` ($22 \le R_K(\langle 3,3,3\rangle) \le 23$ in ordinary $AB$ linear-form model over every field $K$) |

## Replay Commands

Prerequisites: [elan](https://github.com/leanprover/elan) (which automatically installs `leanprover/lean4:v4.37.1` from `lean-toolchain`) and `git`. Both `lake-manifest.json` files pin all 9 upstream packages via public Git URLs (zero local path dependencies). Using targeted `lake exe cache get <Target>` fetches only the 3,380 prebuilt Mathlib `.olean` artifacts required by the proof instead of the full Mathlib tree.

Note: `01_core_noExact21_Root33/Type33/StandardRankClaim.lean` and `Bridge.lean` are also included directly inside `02_unified_22_to_23_Ext/` and built automatically as part of `Unified`.

Start in the directory containing this README:

```bash
# 1. Core length-21 exclusion (default target R21 builds R21.Final and prints axioms; 9,053 jobs)
cd 01_core_noExact21_Root33/Root33/src
lake exe cache get R21.Final
lake build R21
lake env leanchecker --fresh -v R21.Final

# 2. Unified [22, 23] interval (default target Unified builds r <= 20, r != 21, Bridge, and Laderman r <= 23; 9,081 jobs)
cd ../../../02_unified_22_to_23_Ext
lake exe cache get Unified
lake build Unified
lake env leanchecker --fresh -v Unified
```

### Platform Tips (Windows / 16 GB RAM)

- **Windows path length:** Clone or extract the repository to a short root path (e.g., `C:\mmrank22\`) or enable Windows `LongPathsEnabled` so nested `.lake/packages/mathlib/...` paths stay below the 260-character limit.
- **16 GB RAM on high-core-count CPUs:** Lake schedules ready modules across all logical CPU threads; if a 16 GB machine encounters memory-allocation errors during peak leaf parallelism, simply build stage-by-stage (`lake build MMRank`, `lake build Cap`, `lake build R21.Final`, `lake build Unified`) or re-run `lake build` incrementally.

Recorded cold-replay and `#print axioms` transcripts confirming `[propext, Classical.choice, Quot.sound]` only are stored in `../05_verification_records/`.
