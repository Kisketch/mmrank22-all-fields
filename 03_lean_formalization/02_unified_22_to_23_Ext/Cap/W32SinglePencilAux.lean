import MMRank.RestrictedInputs
import MMRank.TwoDimensionalResolventGeometry

set_option autoImplicit false


namespace MMRank

open Matrix Module

variable {K Q S : Type*} [Field K] [Fintype Q] [Fintype S]

omit [Fintype Q] in
/-- The range of right multiplication consists exactly of rows in the row range. -/
theorem w32_mulRight_range_eq_matricesInto (J : Matrix S S K) :
    (mulRightLinearMap Q K J).range = matricesInto (S := Q) J.vecMulLinear.range := by
  classical
  ext X
  constructor
  · rintro ⟨A, rfl⟩
    change A * J ∈ matricesInto (S := Q) J.vecMulLinear.range
    refine ⟨fun q ↦ ⟨(A * J) q, ⟨A q, ?_⟩⟩, rfl⟩
    rfl
  · rintro ⟨f, rfl⟩
    have h (q : Q) : ∃ w, J.vecMulLinear w = (f q).val := (f q).property
    choose w hw using h
    refine ⟨w, ?_⟩
    ext q s
    exact congrFun (hw q) s

/-- Right multiplication repeats the row rank independently in each row. -/
theorem w32_finrank_mulRight_range (J : Matrix S S K) :
    finrank K (mulRightLinearMap Q K J).range = Fintype.card Q * J.rank := by
  rw [w32_mulRight_range_eq_matricesInto, finrank_matricesInto,
    matrix_rank_eq_finrank_rowRange]

omit [Fintype Q] in
/-- A square-zero matrix induces a square-zero right multiplication. -/
theorem w32_mulRight_square_zero (J : Matrix S S K) (hJ : J * J = 0) :
    (mulRightLinearMap Q K J).comp (mulRightLinearMap Q K J) = 0 := by
  ext X q s
  change ((X * J) * J) q s = 0
  rw [Matrix.mul_assoc, hJ, Matrix.mul_zero]
  rfl

/-- Distinct scalar shifts of a non-scalar operator cannot be proportional. -/
theorem w32_distinct_shifts_not_smul (H : Matrix (Fin 2) (Fin 2) K)
    (hH : ∀ a : K, H ≠ a • 1) (a b : K) (hab : a ≠ b) (c : K) :
    a • (1 : Matrix (Fin 2) (Fin 2) K) - H ≠ c • (b • 1 - H) := by
  intro he
  by_cases hc : c = 1
  · have he' : a • (1 : Matrix (Fin 2) (Fin 2) K) = b • 1 := by
      simpa [hc] using congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ X + H) he
    exact hab (by simpa using congrFun (congrFun he' 0) 0)
  · have he' : (c - 1) • H = (c * b - a) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [sub_smul, one_smul, sub_smul]
      rw [smul_sub, smul_smul] at he
      calc
        c • H - H = (c * b) • (1 : Matrix (Fin 2) (Fin 2) K) -
            ((c * b) • (1 : Matrix (Fin 2) (Fin 2) K) - c • H) - H := by abel
        _ = (c * b) • (1 : Matrix (Fin 2) (Fin 2) K) - (a • 1 - H) - H := by rw [← he]
        _ = (c * b) • (1 : Matrix (Fin 2) (Fin 2) K) - a • 1 := by abel
    have hz := congrArg (fun X : Matrix (Fin 2) (Fin 2) K ↦ (c - 1)⁻¹ • X) he'
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_smul] at hz
    exact hH _ hz

/-- The two root shifts give distinct rank-one lines, or one square-zero rank-one shift. -/
theorem w32_rank_one_shift_dichotomy [IsAlgClosed K]
    (H : Matrix (Fin 2) (Fin 2) K) (hH : ∀ a : K, H ≠ a • 1) :
    (∃ a b : K, a ≠ b ∧
      (a • (1 : Matrix (Fin 2) (Fin 2) K) - H).rank = 1 ∧
      (b • (1 : Matrix (Fin 2) (Fin 2) K) - H).rank = 1 ∧
      ∀ c : K, a • (1 : Matrix (Fin 2) (Fin 2) K) - H ≠ c • (b • 1 - H)) ∨
    (∃ a : K, (a • (1 : Matrix (Fin 2) (Fin 2) K) - H).rank = 1 ∧
      (a • (1 : Matrix (Fin 2) (Fin 2) K) - H) * (a • 1 - H) = 0) := by
  obtain ⟨a, b, _, hprod, ha, hb⟩ := exists_twoDimensional_resolvent_roots H hH
  by_cases hab : a = b
  · exact Or.inr ⟨a, ha, by simpa only [← hab] using hprod⟩
  · exact Or.inl ⟨a, b, hab, ha, hb, w32_distinct_shifts_not_smul H hH a b hab⟩

end MMRank

