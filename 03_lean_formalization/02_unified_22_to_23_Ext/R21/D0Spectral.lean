import MMRank.CoordinateDecomposition

set_option autoImplicit false

open Module MMRank
open scoped BigOperators

namespace Kernel21.D0

variable {K I E : Type*} [Field K] [Fintype I] [AddCommGroup E] [Module K E]

theorem fiber_stable (R : Submodule K (I → K)) (f : I → K)
    (stable : ∀ x ∈ R, f * x ∈ R) (a : K) (x : I → K) (hx : x ∈ R) :
    coordinateProjection K {i | f i = a} x ∈ R := by
  classical
  have eliminate (s : Finset I) : ∃ y ∈ R, (∀ i, f i = a → y i = x i) ∧
      ∀ i ∈ s, f i ≠ a → y i = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, fun _ _ => rfl, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨y, hy, old, van⟩ := ih
      by_cases hj : f j = a
      · refine ⟨y, hy, old, ?_⟩
        intro i hi hn
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact (hn hj).elim
        · exact van i h hn
      · refine ⟨(a - f j)⁻¹ • (f * y - f j • y),
          R.smul_mem _ (R.sub_mem (stable y hy) (R.smul_mem _ hy)), ?_, ?_⟩
        · intro i hi
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, hi, ← sub_mul,
            ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hj)), one_mul, old i hi]
        · intro i hi hn
          rcases Finset.mem_insert.mp hi with rfl | h
          · simp
          · simp [van i h hn]
  obtain ⟨y, hy, old, van⟩ := eliminate Finset.univ
  have he : coordinateProjection K {i | f i = a} x = y := by
    ext i
    by_cases hi : f i = a
    · simp [hi, old i hi]
    · simp [hi, van i (Finset.mem_univ i) hi]
  exact he.symm ▸ hy

theorem fiber_rank (R : Submodule K (I → K)) (f : I → K)
    (stable : ∀ x ∈ R, f * x ∈ R) (a : K) :
    finrank K (coordinateSection K R {i | f i = a}) +
      finrank K (coordinateSection K R {i | f i = a}ᶜ) = finrank K R :=
  finrank_coordinateSection_add_compl R _ (fiber_stable R f stable a)

theorem split_output (L : (I → K) →ₗ[K] E) (s : Set I)
    (stable : ∀ x ∈ L.ker, coordinateProjection K s x ∈ L.ker) :
    Disjoint (L.comp (coordinateProjection K s)).range
      (L.comp (coordinateProjection K sᶜ)).range ∧
    (L.comp (coordinateProjection K s)).range ⊔
      (L.comp (coordinateProjection K sᶜ)).range = L.range := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    simp only [LinearMap.comp_apply] at he ⊢
    have hk : coordinateProjection K s x - coordinateProjection K sᶜ y ∈ L.ker := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    have h := stable _ hk
    have eq : coordinateProjection K s (coordinateProjection K s x - coordinateProjection K sᶜ y) =
        coordinateProjection K s x := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [eq] at h
    exact LinearMap.mem_ker.mp h
  · apply le_antisymm
    · exact sup_le (LinearMap.range_comp_le_range _ _) (LinearMap.range_comp_le_range _ _)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, by
        simp only [LinearMap.comp_apply, ← map_add, coordinateProjection_add_compl]⟩

theorem fiber_output (L : (I → K) →ₗ[K] E) (f : I → K)
    (stable : ∀ x ∈ L.ker, f * x ∈ L.ker) (a : K) :
    Disjoint (L.comp (coordinateProjection K {i | f i = a})).range
      (L.comp (coordinateProjection K {i | f i = a}ᶜ)).range ∧
    (L.comp (coordinateProjection K {i | f i = a})).range ⊔
      (L.comp (coordinateProjection K {i | f i = a}ᶜ)).range = L.range :=
  split_output L _ (fiber_stable L.ker f stable a)

end Kernel21.D0