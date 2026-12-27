import R21.TPerpEq
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem block_top (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (hy : y ≠ 0)
    (h : AxisForm d η J a y) (w : firstD d η) :
    ∃ k : K, d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a) * J.val =
      k • vecMulVec y y := by
  let A := fun u => d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η u)
  have hm (u) : A u ∈ envelope d η := by
    change d.toCoefficients.gamma (A u) ∈ (d.toCoefficients.alphaOn (coordinateHyperplane η)) * firstD d η
    unfold A
    rw [gamma_conductorMatrix]
    exact Submodule.mul_mem_mul ⟨_,(hyperplaneInput η u).property,rfl⟩ w.property
  apply scalar_square _ (h _ (hm a)).1 y hy
  intro u
  have hr : u ᵥ* A a = a ᵥ* A u := d.conductorMatrix_hyperplane_reciprocity η hn w a u
  change u ᵥ* (A a * J.val) ∈ _
  rw [← vecMul_vecMul,hr,vecMul_vecMul,← mulVec_transpose,(h _ (hm u)).1]
  exact (h _ (hm u)).2

theorem y_block (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (hy : y ≠ 0)
    (hs : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y)
    (i : Fin 21) (hi : d.U i *ᵥ η ∈ Submodule.span K {y})
    (C : Mat K) (hC : C ∈ envelope d η) :
    ∃ k : K, (C * J.val) *ᵥ a = (k * (y ⬝ᵥ a)) • y ∧
      d.toCoefficients.gamma C i = k * d.toCoefficients.gamma (square J y) i := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi
  unfold envelope at hC
  rw [d.conductorPhysicalSpace_eq_span_hyperplane η hn] at hC
  induction hC using Submodule.span_induction with
  | mem C hc =>
    obtain ⟨⟨w,u⟩,rfl⟩ := hc
    let A := fun u => d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η u)
    obtain ⟨k,hk⟩ := block_top d η hn J a y hy h w
    change A a * J.val = k • vecMulVec y y at hk
    have ha : A a = k • square J y := by
      have hh := congrArg (fun D : Mat K => D * (↑(J⁻¹) : Mat K)) hk
      simpa only [square,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,
        Matrix.smul_mul,vecMulVec_mul] using hh
    have hg (v) : d.toCoefficients.gamma (A v) i = (v ⬝ᵥ y) * (r*w.val i) := by
      unfold A
      rw [gamma_conductorMatrix,Pi.mul_apply,Coefficients.alpha_hyperplaneInput_apply,
        ← hr,dotProduct_smul,smul_eq_mul]
      ring
    have hrow (v) : (v ᵥ* (A u * J.val)) = u ᵥ* (A v * J.val) := by
      rw [← vecMul_vecMul,← vecMul_vecMul]
      exact congrArg (fun z => z ᵥ* J.val)
        (d.conductorMatrix_hyperplane_reciprocity η hn w u v)
    have hm : A u ∈ envelope d η := by
      change d.toCoefficients.gamma (A u) ∈ (d.toCoefficients.alphaOn (coordinateHyperplane η)) * firstD d η
      unfold A
      rw [gamma_conductorMatrix]
      exact Submodule.mul_mem_mul ⟨_,(hyperplaneInput η u).property,rfl⟩ w.property
    refine ⟨(u ⬝ᵥ y) * k / (y ⬝ᵥ a),?_,?_⟩
    · change (A u * J.val) *ᵥ a = _
      rw [← vecMul_transpose,(h _ hm).1,hrow,hk,vecMul_smul,vecMul_vecMulVec,
        smul_smul,div_mul_cancel₀ _ hs,mul_comm k]
    · change d.toCoefficients.gamma (A u) i = _
      have hh := hg a
      rw [ha,map_smul,Pi.smul_apply,smul_eq_mul,dotProduct_comm a] at hh
      rw [hg,div_mul_eq_mul_div,eq_div_iff hs]
      linear_combination -(u ⬝ᵥ y) * hh
  | zero => exact ⟨0,by simp,by simp⟩
  | add _ _ _ _ hA hB =>
    obtain ⟨j,hj,hj'⟩ := hA
    obtain ⟨k,hk,hk'⟩ := hB
    exact ⟨j+k,by rw [Matrix.add_mul,add_mulVec,hj,hk,add_mul,add_smul],
      by rw [map_add,Pi.add_apply,hj',hk',add_mul]⟩
  | smul c _ _ hC =>
    obtain ⟨k,hk,hk'⟩ := hC
    exact ⟨c*k,by rw [Matrix.smul_mul,smul_mulVec,hk,smul_smul,mul_assoc],
      by rw [map_smul,Pi.smul_apply,smul_eq_mul,hk',mul_assoc]⟩

#print axioms block_top
#print axioms y_block
end R21.Joint
