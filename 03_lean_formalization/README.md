# Lean 4.37.1 Formalization Workspaces

This directory contains the Lean 4.37.1 source modules for the formalization described in Section 6 of `../01_paper/main.pdf` (build caches `.lake/` excluded).

The Core (`Root33`) and `Type33` workspaces are preserved in full. The `Ext` workspace includes exactly the 1,143 local modules transitively imported by the `Unified` entry point (including `Unified.lean` itself), omitting 83 unimported auxiliary and exploratory modules. All retained Lean sources are byte-identical to the original verified files. The export sets `Unified` as the default Lake target and omits auxiliary targets outside its imports. Note: the supplied `#print axioms` logs in `../05_verification_records/` predate this 83-module export pruning; running a fresh `lake build` and `leanchecker --fresh -v` on the pruned `Ext` workspace before public release is recommended.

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

Prerequisites: [elan](https://github.com/leanprover/elan) (which automatically installs the pinned `leanprover/lean4:v4.37.1` toolchain from `lean-toolchain`) and `git`. Both `lake-manifest.json` files pin all 9 upstream packages via public Git URLs (zero local path dependencies), and `lake exe cache get` downloads prebuilt Mathlib `.olean` artifacts so you do not need to compile Mathlib from source.

Note: `01_core_noExact21_Root33/Type33/StandardRankClaim.lean` and `Bridge.lean` are also included directly inside `02_unified_22_to_23_Ext/` and built automatically as part of `Unified`.

Start in the directory containing this README:

```bash
# 1. Core length-21 exclusion (default target R21 builds R21.Final and prints axioms)
cd 01_core_noExact21_Root33/Root33/src
lake exe cache get
lake build R21.Final
lake env leanchecker --fresh -v R21.Final

# 2. Unified [22, 23] interval (default target Unified builds r <= 20, r != 21, Bridge, and Laderman r <= 23)
cd ../../../02_unified_22_to_23_Ext
lake exe cache get
lake build Unified
lake env leanchecker --fresh -v Unified
```

Recorded `#print axioms` transcripts confirming `[propext, Classical.choice, Quot.sound]` only are stored in `../05_verification_records/`.
