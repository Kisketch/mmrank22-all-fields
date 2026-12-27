import R21.TRaisedSolo
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

noncomputable def shear (J : (Mat K)ˣ) (a y : ProfileCol K) (r : K) : Mat K :=
  J.val + r • vecMulVec (J.val *ᵥ a) y

theorem shear_apply (J : (Mat K)ˣ) (a y : ProfileCol K) (r : K) (z : ProfileCol K) :
    shear J a y r *ᵥ z = J.val *ᵥ z + (r * (y ⬝ᵥ z)) • (J.val *ᵥ a) := by
  rw [shear,add_mulVec,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,smul_smul]

theorem shear_unit (J : (Mat K)ˣ) (a y : ProfileCol K) (r : K)
    (hr : 1 + r * (y ⬝ᵥ a) ≠ 0) : IsUnit (shear J a y r) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (shear J a y r).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change shear J a y r *ᵥ v = 0 at hv
  rw [shear_apply,← mulVec_smul,← mulVec_add] at hv
  have he := (Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (hv.trans (mulVec_zero _).symm)
  have hh := congrArg (fun u => y ⬝ᵥ u) he
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero] at hh
  have hz : y ⬝ᵥ v = 0 := by
    apply mul_left_cancel₀ hr
    rw [mul_zero]
    linear_combination hh
  rwa [hz,mul_zero,zero_smul,add_zero] at he

theorem shear_top (J N : (Mat K)ˣ) (a y : ProfileCol K) (r : K)
    (hr : 1 + r * (y ⬝ᵥ a) ≠ 0) (he : N.val = shear J a y r) :
    N.val *ᵥ ((1 + r * (y ⬝ᵥ a))⁻¹ • a) = J.val *ᵥ a := by
  rw [mulVec_smul,he,shear_apply,show J.val *ᵥ a + (r * (y ⬝ᵥ a)) • (J.val *ᵥ a) = (1+r*(y ⬝ᵥ a)) • (J.val *ᵥ a) by rw [add_smul,one_smul],inv_smul_smul₀ hr]

theorem shear_axis (J N : (Mat K)ˣ) (a y : ProfileCol K) (r : K)
    (hr : 1 + r * (y ⬝ᵥ a) ≠ 0) (he : N.val = shear J a y r)
    (h : AxisForm d η J a y) : AxisForm d η N ((1 + r * (y ⬝ᵥ a))⁻¹ • a) y := by
  intro C hC
  obtain ⟨hs,hm⟩ := h C hC
  constructor
  · obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
    rw [he,shear,Matrix.mul_add,Matrix.mul_smul,mul_vecMulVec,mulVec_mulVec,← hk,
      smul_vecMulVec,transpose_add,transpose_smul,transpose_smul,transpose_vecMulVec,hs]
  · rwa [← mulVec_mulVec,shear_top J N a y r hr he,mulVec_mulVec]

theorem shear_direction (J N : (Mat K)ˣ) (a y T : ProfileCol K) (r : K)
    (he : N.val = shear J a y r)
    (h : y ⬝ᵥ ((↑(J⁻¹) : Mat K) *ᵥ T) ≠ 0) : y ⬝ᵥ ((↑(N⁻¹) : Mat K) *ᵥ T) ≠ 0 := by
  intro hz
  have hh : N.val *ᵥ ((↑(N⁻¹) : Mat K) *ᵥ T) = T := by rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
  rw [he,shear_apply,hz,mul_zero,zero_smul,add_zero] at hh
  apply h
  have h' := congrArg (fun v => (↑(J⁻¹) : Mat K) *ᵥ v) hh
  rw [mulVec_mulVec,Units.inv_mul,one_mulVec] at h'
  rwa [← h']

#print axioms shear_unit
#print axioms shear_top
#print axioms shear_axis
#print axioms shear_direction
end R21.Pole
