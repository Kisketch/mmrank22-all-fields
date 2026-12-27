import Cap.PlaneSixAllTestEigen

set_option autoImplicit false


namespace MMRank

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- Operators sharing six independent 2-by-3 eigenmatrices commute. -/
theorem commute_of_six_independent_eigenmatrices
    (X : I → Matrix (Fin 2) (Fin 3) K) (s t : I → K)
    (H J : Matrix (Fin 2) (Fin 2) K) (hcard : Fintype.card I = 6)
    (hX : LinearIndependent K X)
    (hH : ∀ i, H * X i = t i • X i)
    (hJ : ∀ i, J * X i = s i • X i) : J * H = H * J := by
  classical
  let f := mulLeftLinearMap (Fin 3) K (J * H - H * J)
  have hzero (i : I) : f (X i) = 0 := by
    change (J * H - H * J) * X i = 0
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hH i, hJ i,
      Matrix.mul_smul, Matrix.mul_smul, hJ i, hH i]
    simp [smul_smul, mul_comm]
  have hspan : Submodule.span K (Set.range X) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hd := finrank_span_eq_card hX
    rw [hcard] at hd
    simpa [Module.finrank_matrix] using hd
  have hker : Submodule.span K (Set.range X) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hzero i
  rw [hspan] at hker
  have hf : f = 0 := LinearMap.ker_eq_top.mp (top_le_iff.mp hker)
  let P : Matrix (Fin 2) (Fin 3) K := fun i j ↦ if i.val = j.val then 1 else 0
  have hp : (J * H - H * J) * P = 0 := by
    have hh := congrArg (fun g : Matrix (Fin 2) (Fin 3) K →ₗ[K] _ ↦ g P) hf
    simpa [f] using hh
  have hd : J * H - H * J = 0 := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 3) K ↦ M i j.castSucc) hp
    change (∑ k : Fin 2, (J * H - H * J) i k * P k j.castSucc) = 0 at hh
    fin_cases j <;> simpa [P, Fin.sum_univ_two] using hh
  exact sub_eq_zero.mp hd

/-- A matrix commuting with a non-scalar 2-by-2 matrix belongs to the span
    of that matrix and the identity, over any field. -/
theorem commuting_two_by_two_is_affine
    (H J : Matrix (Fin 2) (Fin 2) K)
    (hH : ∀ a : K, H ≠ a • 1) (hcomm : J * H = H * J) :
    ∃ r s : K, J = r • 1 + s • H := by
  classical
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hcomm
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hcomm
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) hcomm
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hb : H 0 1 ≠ 0
  · refine ⟨J 0 0 - (J 0 1 / H 0 1) * H 0 0, J 0 1 / H 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.add_apply, Matrix.smul_apply]
    · simp [Matrix.add_apply, Matrix.smul_apply]; field_simp [hb]
    · simp [Matrix.add_apply, Matrix.smul_apply]; field_simp [hb]; linear_combination -h00
    · simp [Matrix.add_apply, Matrix.smul_apply]; field_simp [hb]; linear_combination -h01
  by_cases hc : H 1 0 ≠ 0
  · refine ⟨J 0 0 - (J 1 0 / H 1 0) * H 0 0, J 1 0 / H 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.add_apply, Matrix.smul_apply]
    · simp [Matrix.add_apply, Matrix.smul_apply]; field_simp [hc]; linear_combination h00
    · simp [Matrix.add_apply, Matrix.smul_apply]; field_simp [hc]
    · simp [Matrix.add_apply, Matrix.smul_apply]; field_simp [hc]; linear_combination h10
  have hb0 : H 0 1 = 0 := not_ne_iff.mp hb
  have hc0 : H 1 0 = 0 := not_ne_iff.mp hc
  have hd : H 0 0 - H 1 1 ≠ 0 := by
    intro hz
    apply hH (H 0 0)
    have heq : H 0 0 = H 1 1 := sub_eq_zero.mp hz
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, hb0, hc0, heq]
  have hj01 : J 0 1 = 0 := by
    have hz : (H 0 0 - H 1 1) * J 0 1 = 0 := by
      rw [hb0] at h01
      linear_combination -h01
    exact (mul_eq_zero.mp hz).resolve_left hd
  have hj10 : J 1 0 = 0 := by
    have hz : (H 0 0 - H 1 1) * J 1 0 = 0 := by
      rw [hc0] at h10
      linear_combination h10
    exact (mul_eq_zero.mp hz).resolve_left hd
  refine ⟨J 0 0 - ((J 0 0 - J 1 1) / (H 0 0 - H 1 1)) * H 0 0,
    (J 0 0 - J 1 1) / (H 0 0 - H 1 1), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, hb0, hc0, hj01, hj10] <;>
    field_simp [hd] <;> ring

end MMRank
