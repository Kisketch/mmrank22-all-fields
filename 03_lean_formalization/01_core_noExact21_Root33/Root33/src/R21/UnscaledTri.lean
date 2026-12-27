import R21.TwoAxisEnd

set_option autoImplicit false
open Matrix
open scoped Classical

namespace R21.Outside

private theorem unscaled_triangle_inside_at_test {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (A C : Mat K) (ht : ∀ j : J, Matrix.trace (W j * C) = 0) :
    inside U V W J A C = A * C := by
  rw [h.cyclic.cyclic C A]
  unfold inside
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hj' : j ∈ J := by simpa using hj
  rw [ht ⟨j, hj'⟩, zero_mul, zero_smul]

theorem unscaled_triangle_axis_identity {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c : Chart K)
    (ht : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0)
    (u v : Fin 2 → Fin 3 → Vec K)
    (f r : Vec K) (b : Fin 3 → K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (hw : Rewrite U V W J (paired c.e u (vecMulVec (c.e 0) f))
      (Stage.rightTri c.s v r b) (tests R T)) :
    ∀ j (y : Vec K), y = ∑ k, ((u j k ⬝ᵥ y) *
      weight (R j k) (vecMulVec (c.e j) (c.s j))) • v j k := by
  have hF := Stage.triangle_forward U V W J c.e c.s u v f r b R T hw
  intro j y
  fin_cases j
  · let C := vecMulVec (c.e 0) (c.s 0)
    obtain ⟨A, hA₀, hA₁⟩ := c.pair y 0
    have he := (unscaled_triangle_inside_at_test U V W h J A C (ht 0)).symm.trans (hF A C)
    have hvec := congrArg (fun M : Mat K => M *ᵥ c.t 0) he
    have hleft : (A * C) *ᵥ c.t 0 = y := by
      simp only [C, Matrix.mul_vecMulVec, hA₀, outer_at, c.right, ite_true, one_smul]
    rw [hleft] at hvec
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hA₀, hA₁, dotProduct_zero, zero_mul, zero_smul, smul_zero,
      Finset.sum_const_zero, add_zero, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sum_mulVec, outer_at, c.right, ite_true, ite_eq_right h10,
      one_smul, C] at hvec
    exact hvec
  · let C := vecMulVec (c.e 1) (c.s 1)
    obtain ⟨A, hA₀, hA₁⟩ := c.pair 0 y
    have he := (unscaled_triangle_inside_at_test U V W h J A C (ht 1)).symm.trans (hF A C)
    have hvec := congrArg (fun M : Mat K => M *ᵥ c.t 1) he
    have hleft : (A * C) *ᵥ c.t 1 = y := by
      simp only [C, Matrix.mul_vecMulVec, hA₁, outer_at, c.right, ite_true, one_smul]
    rw [hleft] at hvec
    simp only [hA₀, hA₁, dotProduct_zero, zero_mul, zero_smul, smul_zero,
      Finset.sum_const_zero, zero_add, add_zero, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sum_mulVec, Matrix.zero_mulVec, outer_at, c.right, ite_true,
      one_smul, C] at hvec
    exact hvec

#print axioms unscaled_triangle_axis_identity
end R21.Outside

