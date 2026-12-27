import R21.TwoAxisEnd

set_option autoImplicit false

open Matrix Module
open scoped Classical BigOperators

namespace R21.Outside

private theorem unscaled_mul_outer {K : Type*} [Field K] (A : Mat K) (p s : Vec K) :
    A * vecMulVec p s = vecMulVec (A *ᵥ p) s := by
  ext i j
  change (∑ k, A i k * (p k * s j)) = (∑ k, A i k * p k) * s j
  simp only [mul_assoc, Finset.sum_mul]

private theorem unscaled_outer_ev {K : Type*} [Field K] (p s t : Vec K) :
    evAt t (vecMulVec p s) = (s ⬝ᵥ t) • p := by
  funext i
  change (∑ k, (p i * s k) * t k) = (∑ k, s k * t k) * p i
  rw [mul_comm (∑ k, s k * t k) (p i), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => mul_assoc _ _ _)

/-- The two diagonal tests recover the identity on each axis from the
    original, unnormalized seven rewritten summands. -/
theorem unscaled_mixed_identity {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c : Chart K)
    (u v : Fin 2 → Fin 3 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (f g : Fin 2 → Vec K) (_hf : ∀ j, f j ≠ 0) (hg : ∀ j, g j ≠ 0)
    (ht : ∀ b, ∀ i : J, Matrix.trace (W i * vecMulVec (c.e b) (c.s b)) = 0)
    (hw : Rewrite U V W J (paired c.e u (Stage.extra c.e f))
      (fun i => (paired c.s v (Stage.extra c.s g) i)ᵀ) (tests R T)) :
    ∀ j (y : Vec K),
      y = ∑ k, ((u j k ⬝ᵥ y) * weight (R j k) (vecMulVec (c.e j) (c.s j))) • v j k := by
  intro j y
  obtain ⟨A, ha, hAstar⟩ := Stage.test_axis c f j y
  let C : Mat K := vecMulVec (c.e j) (c.s j)
  have hleft : A * C = vecMulVec y (c.s j) := by
    rw [show C = vecMulVec (c.e j) (c.s j) from rfl, unscaled_mul_outer, ha, ite_eq_left rfl]
  have hfull : A * C = inside U V W J A C := by
    let p (i : Fin 21) := (Matrix.trace (W i * C) * Matrix.trace (U i * A)) • V i
    have hJzero : (∑ i ∈ J, p i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hz : Matrix.trace (W i * C) = 0 := ht j ⟨i, hi⟩
      simp only [p, hz, zero_mul, zero_smul]
    rw [h.cyclic.cyclic C A]
    change (∑ i, p i) = ∑ i ∈ Jᶜ, p i
    rw [← Finset.sum_add_sum_compl J, hJzero, zero_add]
  let a (k : Fin 3) : K := (u j k ⬝ᵥ y) * weight (R j k) C
  let b : K := (f j ⬝ᵥ y) * weight T C
  have hins : inside U V W J A C =
      (∑ k, a k • vecMulVec (v j k) (c.s j)) + b • (Stage.extra c.s g)ᵀ := by
    rw [hw.contract, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · rw [Finset.sum_eq_single j]
      · apply Finset.sum_congr rfl
        intro k _
        have htr : (vecMulVec (c.s j) (v j k))ᵀ = vecMulVec (v j k) (c.s j) := by
          ext
          simp [vecMulVec, mul_comm]
        change (weight (vecMulVec (c.e j) (u j k)) A * weight (R j k) C) •
          (vecMulVec (c.s j) (v j k))ᵀ = _
        rw [weight_pair, ha, ite_eq_left rfl, htr]

      · intro l _ hl
        apply Finset.sum_eq_zero
        intro k _
        simp only [paired, Sum.elim_inl, weight_pair, ha, ite_eq_right hl,
          dotProduct_zero, zero_mul, zero_smul]
      · simp
    · simp only [Fintype.sum_unique, paired, tests, Sum.elim_inr, hAstar]
      rfl
  have hstar (l : Fin 2) : evAt (c.t l) (Stage.extra c.s g)ᵀ = g l := by
    rw [Stage.extra_flip, map_add, unscaled_outer_ev, unscaled_outer_ev, c.right, c.right]
    fin_cases l <;> simp
  have hrow (l : Fin 2) :
      (if j = l then (1 : K) else 0) • y =
        (∑ k, a k • ((if j = l then (1 : K) else 0) • v j k)) + b • g l := by
    have he := congrArg (evAt (c.t l)) hfull
    rw [hleft, hins] at he
    simpa only [map_add, map_sum, map_smul, unscaled_outer_ev, c.right, hstar] using he
  have hother : ∃ l : Fin 2, j ≠ l := by
    fin_cases j
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨l, hl⟩ := hother
  have hzero := (hrow l).symm
  simp only [ite_eq_right hl, zero_smul, smul_zero, Finset.sum_const_zero, zero_add] at hzero
  have hb : b = 0 := (smul_eq_zero.mp hzero).resolve_right (hg l)
  simpa only [ite_true, one_smul, hb, zero_smul, add_zero] using hrow j

#print axioms unscaled_mixed_identity

end R21.Outside
