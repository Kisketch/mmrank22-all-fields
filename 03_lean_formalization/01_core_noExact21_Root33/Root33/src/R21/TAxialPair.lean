import R21.TDetCross
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} (S : Samples b)

variable [Infinite K] {D : Form K}

theorem axial_pair (S : Samples b) (i : Fin 21) (hi : b.row i (d.V b.r *ᵥ b.x) ≠ 0)
    (c : K) (hc : c ≠ 0) (hv : d.V i *ᵥ b.x = c • (d.V b.r *ᵥ b.x)) :
    d.V i *ᵥ b.T ≠ 0 ∧ ((d.V i *ᵥ b.T) ⨯₃ (d.V b.r *ᵥ b.T)) = 0 := by
  have hd := finrank_coordinateHyperplane_add_one _ b.hv
  rw [Fintype.card_fin] at hd
  have hL : finrank K (coordinateHyperplane (d.V b.r *ᵥ b.x)) = 2 := Nat.add_right_cancel hd
  obtain ⟨v,hm,_,_,hli⟩ := R21.Pure.independent_in_plane _ hL.ge
  have hv0 : v ≠ 0 := hli.ne_zero 0
  let P := fun t => S.P t ∧ b.row i t ≠ 0 ∧ v ⬝ᵥ t ≠ 0
  have hP : R21.Joint.Dense P := by
    have h1 : poly (b.row i) ≠ 0 := by
      intro h
      have hh := congrArg (eval (d.V b.r *ᵥ b.x)) h
      rw [poly_eval,map_zero] at hh
      exact hi hh
    have h2 : poly (dotProductBilin K K v) ≠ 0 := by
      obtain ⟨u,hu⟩ := exists_dotProduct_eq_one v hv0
      intro h
      have hh := congrArg (eval u) h
      rw [poly_eval,map_zero] at hh
      change v ⬝ᵥ u = 0 at hh
      rw [dotProduct_comm,hu] at hh
      exact one_ne_zero hh
    intro q hq
    obtain ⟨t,ht,h⟩ := S.hd _ (mul_ne_zero (mul_ne_zero hq h1) h2)
    unfold OpenAt at ht
    rw [map_mul,map_mul,poly_eval,poly_eval] at ht
    exact ⟨t,left_ne_zero_of_mul (left_ne_zero_of_mul ht),h,
      right_ne_zero_of_mul (left_ne_zero_of_mul ht),right_ne_zero_of_mul ht⟩
  let A := (d.V i *ᵥ b.T) ⨯₃ (d.V b.r *ᵥ b.T)
  have aux (t) (ht : P t) : d.V i *ᵥ b.T ≠ 0 ∧ A ⬝ᵥ t = 0 := by
    obtain ⟨ht,h1,h2⟩ := ht
    obtain ⟨_,_,J,a,y,h,f,ζ,hp,hya,_,_,⟨q,hq,hx⟩,hT,⟨m,hmm,hY⟩,hr,hC,hR⟩ := S.hP t ht
    have htn : t ≠ 0 := fun he => h2 (by rw [he,dotProduct_zero])
    have hy : y ≠ 0 := fun he => hya (by rw [he,zero_dotProduct])
    have hyl : y ⬝ᵥ b.l = 0 := by
      have hh : (b.Y *ᵥ t) ⬝ᵥ b.l = 0 := by rw [dotProduct_comm,dotProduct_mulVec,b.hkill,zero_dotProduct]
      rw [hY,smul_dotProduct,smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hmm
    have hraw (j : Fin 21) : d.V j *ᵥ (J.val *ᵥ a) = q⁻¹ • (d.V j *ᵥ b.x) := by
      rw [hx,mulVec_smul,inv_smul_smul₀ hq]
    have hv' : d.V i *ᵥ (J.val *ᵥ a) = c • (d.V b.r *ᵥ (J.val *ᵥ a)) := by
      rw [hraw,hraw,hv,smul_comm]
    have hu := generic_nonzero hp htn (d.V b.r *ᵥ (J.val *ᵥ a)) v
      (by rw [hraw];exact smul_ne_zero (inv_ne_zero hq) b.hv)
      (by rw [hraw,dotProduct_smul,dotProduct_comm v,show (d.V b.r *ᵥ b.x) ⬝ᵥ v = 0 from hm,smul_zero]) h2
    obtain ⟨hn,he⟩ := col_det hp hC hyl hy hT hR i b.r c hc hv' hu h1 hr
    exact ⟨hn,cross_of_col_det hp htn _ _ he⟩
  obtain ⟨t,_,ht⟩ := hP 1 one_ne_zero
  refine ⟨(aux t ht).1,?_⟩
  have h0 := dense_poly hP (poly (dotProductBilin K K A)) (by
    intro t ht
    rw [poly_eval]
    exact (aux t ht).2)
  funext j
  have hh := congrArg (eval (Pi.single j 1)) h0
  rw [poly_eval,map_zero] at hh
  change A ⬝ᵥ Pi.single j 1 = 0 at hh
  rwa [dotProduct_single,mul_one] at hh

#print axioms axial_pair
end Samples
end R21.Pole
