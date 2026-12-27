import R21.TShear
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem shear_pair (J N : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hp : PairEq d η J a y h f ζ) (r : K)
    (hr : 1 + r * (y ⬝ᵥ a) ≠ 0) (he : N.val = shear J a y r) :
    PairEq d η N ((1 + r * (y ⬝ᵥ a))⁻¹ • a) y h (f - r • h) ζ := by
  refine ⟨hp.1,?_,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_smul,hp.1,hp.2.1,smul_zero,sub_zero]
  · apply LinearIndependent.pair_iff.mpr
    intro u v hh
    have hh' : (u-v*r) • h + v • f = 0 := by rw [← hh];module
    obtain ⟨h1,h2⟩ := LinearIndependent.pair_iff.mp hp.2.2.1 _ _ hh'
    rw [h2,zero_mul,sub_zero] at h1
    exact ⟨h1,h2⟩
  intro i u
  rw [shear_top J N a y r hr he,he,shear_apply,mulVec_add,mulVec_smul,dotProduct_add,
    dotProduct_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  linear_combination hp.2.2.2 i u

theorem gauge [IsAlgClosed K] (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K) (hy : y ⬝ᵥ a ≠ 0)
    (hp : PairEq d η J a y h f ζ) (haxis : AxisForm d η J a y)
    (p T : ProfileCol K) (hh : h ⬝ᵥ p ≠ 0) (hg : (h + (y ⬝ᵥ a) • f) ⬝ᵥ p ≠ 0)
    (hT : y ⬝ᵥ ((↑(J⁻¹) : Mat K) *ᵥ T) ≠ 0) :
    ∃ (N : (Mat K)ˣ) (a' f' : ProfileCol K) (A B : Module.End K (PlaneV y)),
      N.val *ᵥ a' = J.val *ᵥ a ∧ y ⬝ᵥ a' ≠ 0 ∧ f' ⬝ᵥ p = 0 ∧
      y ⬝ᵥ ((↑(N⁻¹) : Mat K) *ᵥ T) ≠ 0 ∧
      (∀ v, y ⬝ᵥ v = 0 → N.val *ᵥ v = J.val *ᵥ v) ∧
      PairEq d η N a' y h f' ζ ∧ AxisForm d η N a' y ∧ B ≠ 0 ∧
      ∀ v, R21.Joint.OneRead d η N a' h f' v.val (A v).val (B v).val := by
  let r := (f ⬝ᵥ p)/(h ⬝ᵥ p)
  have heq : r * (h ⬝ᵥ p) = f ⬝ᵥ p := div_mul_cancel₀ _ hh
  have hr : 1 + r * (y ⬝ᵥ a) ≠ 0 := by
    intro h0
    apply hg
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination (h ⬝ᵥ p) * h0 - (y ⬝ᵥ a) * heq
  obtain ⟨N,hN⟩ := shear_unit J a y r hr
  let a' := (1 + r * (y ⬝ᵥ a))⁻¹ • a
  let f' := f - r • h
  have hy' : y ⬝ᵥ a' ≠ 0 := by
    unfold a'
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hr) hy
  have ha0 : a' ≠ 0 := fun h => hy' (by rw [h,dotProduct_zero])
  have hy0 : y ≠ 0 := fun h => hy (by rw [h,zero_dotProduct])
  have hp' := shear_pair J N a y h f ζ hp r hr hN
  have hax := shear_axis J N a y r hr hN haxis
  obtain ⟨A,B,hobs⟩ := choose_operators d η N a' y h f'
    (observation d η hn core hf (by rw [ht]) N a' y h f' ha0 hy0 hax hp'.1 hp'.2.1 hp'.2.2.1)
  refine ⟨N,a',f',A,B,shear_top J N a y r hr hN,hy',?_,shear_direction J N a y T r hN hT,
    ?_,hp',hax,second_nonzero d η hn core hf N a' y h f' ha0 hy0 ζ hp' A B hobs,hobs⟩
  · unfold f'
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,heq,sub_self]
  intro v hv
  rw [hN,shear_apply,hv,mul_zero,zero_smul,add_zero]

#print axioms shear_pair
#print axioms gauge
end R21.Pole
