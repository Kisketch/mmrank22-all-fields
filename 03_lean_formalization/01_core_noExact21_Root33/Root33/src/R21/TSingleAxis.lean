import R21.TOffAnchor
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem single_outer (c : PhysicalAtom d.rotate) (x : ProfileCol K)
    (i : Fin 21) (h : ∀ j ∈ c.support, j ≠ i → d.V j *ᵥ x = 0) :
    ∃ r : K, vecMulVec x c.last = r • d.W i := by
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ c.first_ne_zero
  have he : vecMulVec x s * vecMulVec c.first c.last =
      ∑ j, (trace (d.U j * c.test) * trace (d.V j * vecMulVec x s)) • d.W j := d.exact_formula _ _
  rw [vecMulVec_mul_vecMulVec,hs,one_smul,Finset.sum_eq_single i] at he
  · exact ⟨_,he⟩
  · intro j _ hji
    by_cases hj : j ∈ c.support
    · rw [mul_vecMulVec,h j hj hji,zero_vecMulVec,trace_zero,mul_zero,zero_smul]
    rw [show trace (d.U j * c.test) = 0 from not_ne_iff.mp hj,zero_mul,zero_smul]
  · simp

theorem on_x (hn : η ≠ 0) (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0)
    (hy : y ≠ 0) (h : AxisForm d η J a y) (w : firstD d η)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0) :
    ∃ k : K, k ≠ 0 ∧ ∀ u : ProfileCol K,
      sliceMap d η w u *ᵥ (J.val *ᵥ a) = (k * (u ⬝ᵥ y)) • y := by
  let A := sliceMap d η w
  obtain ⟨k,hk⟩ := block_top d η hn J a y hy h w
  change A a * J.val = k • vecMulVec y y at hk
  have hk0 : k ≠ 0 := by
    intro hz
    have he := congrArg (fun M : Mat K => M * (↑(J⁻¹) : Mat K)) hk
    rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,hz,zero_smul,Matrix.zero_mul] at he
    exact ha (hfree a ((d.gamma_conductorMatrix _ w (hyperplaneInput η a)).symm.trans
      ((congrArg d.toCoefficients.gamma he).trans (map_zero _))))
  refine ⟨k,hk0,?_⟩
  intro u
  have hm : A u ∈ envelope d η := by
    change d.toCoefficients.gamma (A u) ∈ d.toCoefficients.alphaOn (coordinateHyperplane η) * firstD d η
    rw [show A u = d.conductorMatrix _ w (hyperplaneInput η u) from rfl,gamma_conductorMatrix]
    exact Submodule.mul_mem_mul ⟨_,(hyperplaneInput η u).property,rfl⟩ w.property
  have hr : a ᵥ* A u = u ᵥ* A a := d.conductorMatrix_hyperplane_reciprocity η hn w u a
  change A u *ᵥ (J.val *ᵥ a) = _
  rw [mulVec_mulVec,← vecMul_transpose,(h _ hm).1,← vecMul_vecMul,hr,vecMul_vecMul,hk,
    vecMul_smul,vecMul_vecMulVec,smul_smul]

theorem single_axis (hn : η ≠ 0) (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0)
    (hy : y ≠ 0) (h : AxisForm d η J a y) (w : firstD d η)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0)
    (c : PhysicalAtom d.rotate) (hs : c.last ⬝ᵥ y ≠ 0)
    (i : Fin 21) (hi : ∀ j ∈ c.support, j ≠ i → d.V j *ᵥ (J.val *ᵥ a) = 0) :
    d.U i *ᵥ η ∈ Submodule.span K {y} := by
  obtain ⟨r,hr⟩ := single_outer c _ i hi
  obtain ⟨k,hk,he⟩ := on_x hn J a y ha hy h w hfree
  have hvec : (r*w.val i) • (d.U i *ᵥ η) = (k * (c.last ⬝ᵥ y)) • y := by
    funext j
    let u : ProfileCol K := Pi.single j 1
    let C := sliceMap d η w u
    have hh := congrArg (fun B : Mat K => trace (B * C)) hr
    have hx : trace (d.W i * C) = (u ⬝ᵥ (d.U i *ᵥ η)) * w.val i := by
      change d.toCoefficients.gamma (sliceMap d η w u) i = _
      rw [sliceMap,LinearMap.comp_apply,gamma_conductorMatrix,Pi.mul_apply,
        Coefficients.alpha_hyperplaneInput_apply]
    rw [vecMulVec_mul,trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec,
      show C *ᵥ (J.val *ᵥ a) = _ from he u,dotProduct_smul,Matrix.smul_mul,trace_smul,hx] at hh
    simp only [u,single_dotProduct,one_mul,smul_eq_mul] at hh
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination -hh
  have hne : r*w.val i ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hvec
    exact smul_ne_zero (mul_ne_zero hk hs) hy hvec.symm
  have hm := (Submodule.span K {y}).smul_mem (k * (c.last ⬝ᵥ y)) (Submodule.mem_span_singleton_self _)
  rw [← hvec] at hm
  simpa only [inv_smul_smul₀ hne] using (Submodule.span K {y}).smul_mem (r*w.val i)⁻¹ hm

#print axioms single_outer
#print axioms on_x
#print axioms single_axis
end R21.Pole
