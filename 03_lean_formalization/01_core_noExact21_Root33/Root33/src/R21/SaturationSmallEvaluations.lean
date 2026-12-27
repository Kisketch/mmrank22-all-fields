import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
set_option autoImplicit false




namespace SaturationSmallEvaluations

open Module

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]

def evaluate (L : Submodule K (X →ₗ[K] Y)) (v : X) : L →ₗ[K] Y where
  toFun f := f.val v
  map_add' f g := by rfl
  map_smul' t f := by rfl

/-- Two independent small evaluation vectors would force a nonzero map of rank at most one. -/
theorem small_evaluations_not_independent (L : Submodule K (X →ₗ[K] Y))
    (hX : finrank K X = 3) (hL : finrank K L = 3)
    (hRank : ∀ f ∈ L, finrank K (LinearMap.range f) ≤ 1 → f = 0)
    (v w : X) (hv : finrank K (evaluate L v).range ≤ 1)
    (hw : finrank K (evaluate L w).range ≤ 1) :
    ¬ LinearIndependent K ![v, w] := by
  intro hind
  let E := (evaluate L v).ker
  let F := (evaluate L w).ker
  have hdv := (evaluate L v).finrank_range_add_finrank_ker
  have hdw := (evaluate L w).finrank_range_add_finrank_ker
  have hsv := Submodule.finrank_sup_add_finrank_inf_eq E F
  have hu := Submodule.finrank_le (E ⊔ F)
  change finrank K (evaluate L v).range + finrank K E = finrank K L at hdv
  change finrank K (evaluate L w).range + finrank K F = finrank K L at hdw
  have hnonbot : E ⊓ F ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsv
    omega
  obtain ⟨g, hg, hg0⟩ := (E ⊓ F).ne_bot_iff.mp hnonbot
  have hSpan : Submodule.span K (Set.range (![v, w] : Fin 2 → X)) ≤ g.val.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hg.1
    · exact hg.2
  have hDim := finrank_span_eq_card hind
  have hKer := Submodule.finrank_mono hSpan
  have hSum := g.val.finrank_range_add_finrank_ker
  simp only [Fintype.card_fin] at hDim
  exact hg0 (Subtype.ext (hRank g.val g.property (by omega)))

/-- A family of small evaluations cannot distinguish every member of `L`.
The index set need not be finite. -/
theorem nonzero_map_annihilating_small_evaluations (L : Submodule K (X →ₗ[K] Y))
    (hX : finrank K X = 3) (hL : finrank K L = 3)
    (hRank : ∀ f ∈ L, finrank K (LinearMap.range f) ≤ 1 → f = 0)
    {I : Type*} (v : I → X) (hSmall : ∀ i, finrank K (evaluate L (v i)).range ≤ 1) :
    ∃ f ∈ L, f ≠ 0 ∧ ∀ i, f (v i) = 0 := by
  classical
  by_cases h : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hDim := (evaluate L (v i)).finrank_range_add_finrank_ker
    have hn : (evaluate L (v i)).ker ≠ ⊥ := by
      intro hz
      rw [hz, finrank_bot] at hDim
      have hSmalli := hSmall i
      omega
    obtain ⟨f, hf, hf0⟩ := (evaluate L (v i)).ker.ne_bot_iff.mp hn
    refine ⟨f.val, f.property, fun hzero ↦ hf0 (Subtype.ext hzero), ?_⟩
    intro j
    have hd := small_evaluations_not_independent L hX hL hRank
      (v i) (v j) (hSmall i) (hSmall j)
    rw [LinearIndependent.pair_iff' hi, not_forall] at hd
    obtain ⟨a, ha⟩ := hd
    change f.val (v i) = 0 at hf
    rw [← not_not.mp ha, map_smul, hf, smul_zero]
  · have hn : L ≠ ⊥ := by
      intro hz
      rw [hz, finrank_bot] at hL
      omega
    obtain ⟨f, hf, hf0⟩ := L.ne_bot_iff.mp hn
    refine ⟨f, hf, hf0, ?_⟩
    intro i
    have hi : v i = 0 := by
      by_contra hv
      exact h ⟨i, hv⟩
    rw [hi, map_zero]

end SaturationSmallEvaluations
