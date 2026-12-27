# Lean 4.37.1 Formalization Workspaces

This directory contains the Lean 4.37.1 source modules for the formalization described in Section 6 of `../01_paper/main.pdf` (build caches `.lake/` excluded).

The Core and Type33 workspaces are preserved. The Ext workspace includes exactly the 1,143 local modules transitively imported by the Unified entry point (including Unified itself). All retained Lean sources are byte-identical to the submission snapshot. The export sets Unified as the default Lake target and omits auxiliary targets outside its imports. The supplied logs predate this packaging step.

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

Start in the directory containing this README. You need Git and the pinned Lean toolchain. The first build needs network access for the dependencies unless they are already cached.

```bash
# Core length-21 exclusion
cd 01_core_noExact21_Root33/Root33/src
lake exe cache get
lake build R21.Final
lake env leanchecker --fresh -v R21.Final

# Unified [22, 23] interval (r <= 20 ported mmrank21 + r != 21 Root33 + r <= 23 Laderman by decide)
cd ../../../02_unified_22_to_23_Ext
lake exe cache get
lake build Unified
lake env leanchecker --fresh -v Unified
```

Recorded `#print axioms` transcripts confirming `[propext, Classical.choice, Quot.sound]` only are stored in `../05_verification_records/`.
