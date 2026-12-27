import R21.D333Core

set_option autoImplicit false
open Module

namespace Kernel21.D0

/-- Multiplication into a one-dimensional extension preserves a subspace of dimension at least four. -/
theorem finrank_inf_comap_mulLeft_ge_four
    {K J : Type*} [Field K] [Fintype J]
    (P R : Submodule K (J → K)) (f : J → K)
    (hP : finrank K P = 5) (hR : finrank K R = 6) (hPR : P ≤ R)
    (hmul : ∀ w ∈ P, f * w ∈ R) :
    4 ≤ finrank K (P ⊓ P.comap (LinearMap.mulLeft K f) : Submodule K (J → K)) := by
  classical
  let L := LinearMap.mulLeft K f
  have hquot := MMRank.finrank_map_mkQ_add P R
  rw [sup_eq_right.mpr hPR, hP, hR] at hquot
  have hrange : ((P.mkQ.comp L).domRestrict P).range ≤ R.map P.mkQ := by
    rintro _ ⟨w, rfl⟩
    exact ⟨L w, hmul w w.property, rfl⟩
  have hbound := Submodule.finrank_mono hrange
  have hrank := ((P.mkQ.comp L).domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, LinearMap.ker_comp, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq P, Submodule.map_comap_subtype, hP] at hrank
  change 4 ≤ finrank K (P ⊓ P.comap L : Submodule K (J → K))
  omega

#print axioms Kernel21.D0.finrank_inf_comap_mulLeft_ge_four

end Kernel21.D0
