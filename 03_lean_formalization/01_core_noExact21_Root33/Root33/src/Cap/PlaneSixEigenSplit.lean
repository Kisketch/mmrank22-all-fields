import Cap.PlaneSixFirstFactorBasis
import MMRank.TwoDimensionalResolventGeometry

set_option autoImplicit false


namespace MMRank

open Matrix Module
open scoped Classical

variable {K J : Type*} [Field K] [IsAlgClosed K] [Fintype J]

/-- Six independent 2-by-3 matrices satisfying one non-scalar eigen-equation
    occupy exactly three labels on each of two distinct eigenvalues. -/
theorem six_independent_matrices_eigen_split
    (X : J → Matrix (Fin 2) (Fin 3) K) (t : J → K)
    (H : Matrix (Fin 2) (Fin 2) K) (hJ : Fintype.card J = 6)
    (hX : LinearIndependent K X) (hH : ∀ a : K, H ≠ a • 1)
    (he : ∀ i, (t i • (1 : Matrix (Fin 2) (Fin 2) K) - H) * X i = 0) :
    ∃ a b : K, a ≠ b ∧
      (∀ i, t i = a ∨ t i = b) ∧
      {i | t i = a}.ncard = 3 ∧ {i | t i = b}.ncard = 3 := by
  classical
  have hline (p : Fin 2 → K) (hp : p ≠ 0) :
      {i | X i ∈ fixedColumnSpace p}.ncard ≤ 3 := by
    let A : Set J := {i | X i ∈ fixedColumnSpace p}
    have hi : LinearIndependent K (fun i : A ↦ X i) := hX.comp Subtype.val Subtype.val_injective
    have hle : Submodule.span K (Set.range (fun i : A ↦ X i)) ≤ fixedColumnSpace p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact i.property
    have hm := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hi, finrank_fixedColumnSpace hp] at hm
    simpa only [Fintype.card_fin, Set.fintypeCard_eq_ncard] using hm
  obtain ⟨a, b, hdet, _, hra, hrb⟩ := exists_twoDimensional_resolvent_roots H hH
  obtain ⟨pa, hpa, hka⟩ := twoDimensional_rank_one_kernel _ hra
  obtain ⟨pb, hpb, hkb⟩ := twoDimensional_rank_one_kernel _ hrb
  have hroot (i : J) : t i = a ∨ t i = b := by
    by_cases ha : t i = a
    · exact Or.inl ha
    by_cases hb : t i = b
    · exact Or.inr hb
    obtain ⟨v, hv⟩ := exists_outerFactor_of_isUnit_mul _
      (isUnit_resolvent_shift_of_det_factorization H a b (t i) (hdet _) ha hb)
      (X i) (0 : Fin 2 → K) (0 : Fin 3 → K) 0 (by simpa using he i)
    have hz : X i = 0 := by rw [← hv]; ext x y; simp [Matrix.vecMulVec]
    exact (hX.ne_zero i hz).elim
  have ha_mem (i : J) (hi : t i = a) : X i ∈ fixedColumnSpace pa :=
    matrix_mem_fixedColumnSpace_of_mul_eq_zero _ pa hka (X i) (by simpa [hi] using he i)
  have hb_mem (i : J) (hi : t i = b) : X i ∈ fixedColumnSpace pb :=
    matrix_mem_fixedColumnSpace_of_mul_eq_zero _ pb hkb (X i) (by simpa [hi] using he i)
  have ha_card : {i | t i = a}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (fun i hi ↦ ha_mem i hi)).trans (hline pa hpa)
  have hb_card : {i | t i = b}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (fun i hi ↦ hb_mem i hi)).trans (hline pb hpb)
  have hsum : 6 ≤ {i | t i = a}.ncard + {i | t i = b}.ncard := by
    have hu : (Set.univ : Set J) ⊆ {i | t i = a} ∪ {i | t i = b} := by
      intro i hi
      exact hroot i
    have hn := (Set.ncard_le_ncard hu).trans (Set.ncard_union_le _ _)
    simpa [hJ] using hn
  have hab : a ≠ b := by
    intro hab
    subst b
    have hu : (Set.univ : Set J) ⊆ {i | t i = a} := by
      intro i hi
      rcases hroot i with hh | hh <;> exact hh
    have hn := Set.ncard_le_ncard hu
    simp only [Set.ncard_univ, Nat.card_eq_fintype_card] at hn
    omega
  exact ⟨a, b, hab, hroot, by omega, by omega⟩

end MMRank

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical

variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

/-- For the same actual label set G, two supported tests have exactly two
    distinct readout ratios, each attained on three real visible labels. -/
theorem six_visible_actual_readout_three_plus_three
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    ∃ C ∈ alg.toCoefficients.supportedTests G,
      ∃ D ∈ alg.toCoefficients.supportedTests G, ∃ a b : K,
        C.rank = 2 ∧ a ≠ b ∧
        (∀ i ∈ alg.visibleTestLabels G, alg.toCoefficients.gamma C i ≠ 0) ∧
        (∀ i : alg.visibleTestLabels G,
          alg.toCoefficients.gamma D i = a * alg.toCoefficients.gamma C i ∨
          alg.toCoefficients.gamma D i = b * alg.toCoefficients.gamma C i) ∧
        {i : alg.visibleTestLabels G |
          alg.toCoefficients.gamma D i = a * alg.toCoefficients.gamma C i}.ncard = 3 ∧
        {i : alg.visibleTestLabels G |
          alg.toCoefficients.gamma D i = b * alg.toCoefficients.gamma C i}.ncard = 3 := by
  classical
  obtain ⟨E, L, C, D, H, hLE, hret, hU, hX, hC, hD, hr, hc, hH, hLD, he⟩ :=
    alg.six_visible_independent_common_eigen hl G hT hvis
  let V := alg.visibleTestLabels G
  let X : V → Matrix (Fin 2) (Fin 3) K := fun i ↦ L * alg.U i
  let t : V → K := fun i ↦ alg.toCoefficients.gamma D i / alg.toCoefficients.gamma C i
  have hV : Fintype.card V = 6 := by
    rw [Set.fintypeCard_eq_ncard]
    exact (alg.six_visible_two_tests_saturation hl G hT hvis).1
  have hEq (i : V) : (t i • (1 : Matrix (Fin 2) (Fin 2) K) - H) * X i = 0 := by
    have hz := congrArg (fun A : Matrix (Fin 2) (Fin 3) K ↦
      (alg.toCoefficients.gamma C i)⁻¹ • A) (he i)
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ (hc i i.property), one_smul, smul_zero] at hz
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    simpa only [X, t, div_eq_mul_inv, mul_comm] using hz
  obtain ⟨a, b, hab, hroot, ha, hb⟩ :=
    six_independent_matrices_eigen_split X t H hV hX hH hEq
  have hiff (i : V) (s : K) : t i = s ↔
      alg.toCoefficients.gamma D i = s * alg.toCoefficients.gamma C i := by
    exact div_eq_iff (hc i i.property)
  refine ⟨C, hC, D, hD, a, b, hr, hab, hc, ?_, ?_, ?_⟩
  · intro i
    rcases hroot i with hh | hh
    · exact Or.inl ((hiff i a).mp hh)
    · exact Or.inr ((hiff i b).mp hh)
  · have hs : {i : V | alg.toCoefficients.gamma D i = a * alg.toCoefficients.gamma C i} =
        {i : V | t i = a} := by ext i; exact (hiff i a).symm
    rw [hs]
    exact ha
  · have hs : {i : V | alg.toCoefficients.gamma D i = b * alg.toCoefficients.gamma C i} =
        {i : V | t i = b} := by ext i; exact (hiff i b).symm
    rw [hs]
    exact hb

end MMRank.ExactAlgorithm
