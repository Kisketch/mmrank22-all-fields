import Cap.PlaneSixTestDimension

set_option autoImplicit false

open Module

namespace D4R21

/-- At least two active indices have zero coefficient on the second axis. -/
theorem axis_pure_card {K J : Type*} [Field K] [Fintype J]
    (a b l : J → K) (p : J → Fin 3 → K) (f : Fin 3 → K)
    (hp : ∀ i, b i • p i = l i • f)
    (hspan : Submodule.span K (p '' {i | a i ≠ 0}) = ⊤) :
    2 ≤ ({i | a i ≠ 0 ∧ b i = 0} : Set J).ncard := by
  classical
  let pure : Set J := {i | a i ≠ 0 ∧ b i = 0}
  let generators : Set (Fin 3 → K) := insert f (p '' pure)
  let S := Submodule.span K generators
  have hf : f ∈ S := Submodule.subset_span (Set.mem_insert f (p '' pure))
  have hle : Submodule.span K (p '' {i | a i ≠ 0}) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hai, rfl⟩
    change p i ∈ S
    by_cases hbi : b i = 0
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, ⟨hai, hbi⟩, rfl⟩)
    · have hscaled : b i • p i ∈ S := by
        rw [hp i]
        exact S.smul_mem (l i) hf
      simpa only [smul_smul, inv_mul_cancel₀ hbi, one_smul] using
        S.smul_mem (b i)⁻¹ hscaled
  have htop : S = ⊤ := by
    rw [hspan] at hle
    exact top_unique hle
  have hdim : 3 ≤ generators.ncard := by
    have h := finrank_span_le_card (R := K) generators
    simp only [Set.toFinset_card, Set.fintypeCard_eq_ncard] at h
    change finrank K S ≤ generators.ncard at h
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  have hinsert : generators.ncard ≤ (p '' pure).ncard + 1 :=
    Set.ncard_insert_le f (p '' pure)
  have himage : (p '' pure).ncard ≤ pure.ncard :=
    Set.ncard_image_le (Set.toFinite pure)
  change 2 ≤ pure.ncard
  omega

#print axioms axis_pure_card

end D4R21
