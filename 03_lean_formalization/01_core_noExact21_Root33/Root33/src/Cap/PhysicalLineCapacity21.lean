import MMRank.PointClassBudget
import MMRank.CrossTestRelations

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K P Q S I : Type*} [Field K]
  [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-- Any physical column line in the first coefficient space contains at most
four labels of a length-21 decomposition. If it contains four, the supported
test space has dimension one. -/
theorem column_class_capacity_at_twenty_one (alg : ExactAlgorithm K P Q S I)
    (hP : Fintype.card P = 3) (hQ : Fintype.card Q = 3) (hS : Fintype.card S = 3)
    (hl : Fintype.card I = 21) (p : P → K) (hp : p ≠ 0) (G : Set I)
    (hspan : Submodule.span K (alg.U '' G) ≤ fixedColumnSpace (Q := Q) p) :
    G.ncard ≤ 4 ∧
      (G.ncard = 4 → finrank K (coordinateSection K alg.toCoefficients.gamma.range G) = 1) := by
  have hb := alg.point_class_budget hP hQ hS p hp G hspan
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, hl] at hc
  dsimp only at hb
  exact ⟨by omega, fun ht ↦ by omega⟩

/-- The transpose moves a physical row line to a physical column line. -/
theorem row_class_card_le_four_at_twenty_one (alg : ExactAlgorithm K P Q S I)
    (hP : Fintype.card P = 3) (hQ : Fintype.card Q = 3) (hS : Fintype.card S = 3)
    (hl : Fintype.card I = 21) (q : Q → K) (hq : q ≠ 0) (G : Set I)
    (hG : ∀ i ∈ G, alg.U i ∈ matricesInto (S := P) (Submodule.span K {q})) :
    G.ncard ≤ 4 := by
  apply (alg.reflect.column_class_capacity_at_twenty_one hQ hP hS hl q hq G ?_).1
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact (transpose_mem_matricesInto_span_iff q (alg.U i).transpose).mp
    (by simpa only [Matrix.transpose_transpose] using hG i hi)

/-- For a physical test `C`, if one label is the only possible contributor
on all second inputs `z * fᵀ` and both its actual factors on these two legs
survive, then its `gamma` coefficient in `C` is zero. This uses the actual
exact multiplication formula and applies at any length. -/
theorem gamma_eq_zero_of_single_axis_label (alg : ExactAlgorithm K P Q S I)
    (C : Matrix P S K) (G : Set I) (hC : C ∈ alg.toCoefficients.supportedTests G)
    (j : I) (z : S → K) (hQ : 2 ≤ Fintype.card Q)
    (hV : ∀ i ∈ G, i ≠ j → alg.V i *ᵥ z = 0)
    (hjV : alg.V j *ᵥ z ≠ 0) (hjU : alg.U j ≠ 0) :
    alg.toCoefficients.gamma C j = 0 := by
  classical
  have axis_formula (f : Q → K) :
      vecMulVec (C *ᵥ z) f =
        (alg.toCoefficients.gamma C j * (f ⬝ᵥ (alg.V j *ᵥ z))) • alg.U j := by
    have hh := alg.rotate.exact_formula (vecMulVec z f) C
    change C * vecMulVec z f = ∑ i,
      (trace (alg.V i * vecMulVec z f) * alg.toCoefficients.gamma C i) • alg.U i at hh
    have expanded : vecMulVec (C *ᵥ z) f =
        ∑ i, (alg.toCoefficients.gamma C i * (f ⬝ᵥ (alg.V i *ᵥ z))) • alg.U i := by
      rw [mul_vecMulVec] at hh
      rw [hh]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm (alg.V i *ᵥ z), mul_comm]
    rw [expanded]
    apply Finset.sum_eq_single j
    · intro i _ hij
      by_cases hi : i ∈ G
      · simp [hV i hi hij]
      · simp [(Coefficients.mem_supportedTests _ _ _).mp hC i hi]
    · simp
  have hdim := finrank_coordinateHyperplane_add_one (alg.V j *ᵥ z) hjV
  have hnonbot : coordinateHyperplane (alg.V j *ᵥ z) ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot] at hdim
    omega
  obtain ⟨f, hf, hf0⟩ := (coordinateHyperplane (alg.V j *ᵥ z)).ne_bot_iff.mp hnonbot
  change (alg.V j *ᵥ z) ⬝ᵥ f = 0 at hf
  have hcz : C *ᵥ z = 0 := by
    have hh := axis_formula f
    rw [dotProduct_comm f, hf, mul_zero, zero_smul] at hh
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hf0
    funext p
    have hp : (C *ᵥ z) p * f q = 0 :=
      congrArg (fun M : Matrix P Q K ↦ M p q) hh
    exact (mul_eq_zero.mp hp).resolve_right hq
  obtain ⟨w, hw⟩ := exists_dotProduct_eq_one (alg.V j *ᵥ z) hjV
  have hh := axis_formula w
  rw [hcz, zero_vecMulVec, hw, mul_one] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_right hjU

end MMRank.ExactAlgorithm
