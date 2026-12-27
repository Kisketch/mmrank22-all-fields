import R21.TTraceRegular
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

theorem forced_zero (hD : S.IsPole D) (i : Fin 21) (hi : D (d.V i *ᵥ b.x) ≠ 0)
    (w : ProfileCol K) (hw : RegularAt S.P D (fun t => readForm (d.U i) w t * S.z t i)) :
    ¬ OnPlane D (poly (readForm b.Y w)) := by
  intro h
  apply hD.2
  apply RegularAt.cancel _ h
  have hr := (hw.sub (S.trace_regular hD.1 w i)).mul (RegularAt.const (D (d.V i *ᵥ b.x))⁻¹)
  apply hr.congr
  intro t _
  rw [sub_sub_cancel,mul_inv_cancel_right₀ hi]

theorem active_row (hD : S.IsPole D) (i : Fin 21) (hi : D (d.V i *ᵥ b.x) ≠ 0) :
    ∀ t, b.row i t = b.row i b.p * D t := by
  obtain ⟨w,hw⟩ := b.horizontal D hD.1
  have hn : ¬ OnPlane D (poly (b.row i)) := by
    intro h
    have hr : RegularAt S.P D (fun t => S.z t i) :=
      RegularAt.cancel _ h ((RegularAt.lin (b.height i)).congr
        (fun t ht => ((S.hv t ht).weight i).symm))
    exact S.forced_zero hD i hi w ((RegularAt.lin _).mul hr) hw
  obtain ⟨q,hq⟩ := proportional D (b.row i) b.p (by rw [hD.1];exact one_ne_zero) hn
  have he := hq b.p
  rw [hD.1,mul_one] at he
  intro t
  rw [he,hq]

theorem rank_one_inactive (hD : S.IsPole D) (hi : D (d.V b.r *ᵥ b.x) ≠ 0) :
    b.row b.r = 0 := by
  obtain ⟨m,_,hm⟩ := b.hu
  suffices hz : b.l ⬝ᵥ m = 0 by
    apply LinearMap.ext
    intro t
    change b.l ⬝ᵥ (d.U b.r *ᵥ t) = 0
    rw [hm,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hz,smul_zero]
  by_contra hn
  obtain ⟨w,hw⟩ := b.horizontal D hD.1
  apply S.forced_zero hD b.r hi w _ hw
  apply ((RegularAt.const ((w ⬝ᵥ m) / (b.l ⬝ᵥ m))).mul (RegularAt.lin (b.height b.r))).congr
  intro t ht
  rw [← (S.hv t ht).weight]
  change _ * ((b.l ⬝ᵥ (d.U b.r *ᵥ t)) * S.z t b.r) =
    (w ⬝ᵥ (d.U b.r *ᵥ t)) * S.z t b.r
  rw [hm,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  field_simp

theorem rank_one_detects (hD : S.IsPole D) (hi : D (d.V b.r *ᵥ b.x) ≠ 0)
    (m : ProfileCol K) (hm : d.U b.r = vecMulVec m b.σ)
    (w : ProfileCol K) (hw : w ⬝ᵥ m = 0) :
    ∀ t, readForm b.Y w t = readForm b.Y w b.p * D t := by
  have hz : RegularAt S.P D (fun t => readForm (d.U b.r) w t * S.z t b.r) := by
    apply (RegularAt.const 0).congr
    intro t _
    change 0 = (w ⬝ᵥ (d.U b.r *ᵥ t)) * S.z t b.r
    rw [hm,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hw,smul_zero,zero_mul]
  obtain ⟨q,hq⟩ := proportional D _ b.p (by rw [hD.1];exact one_ne_zero)
    (S.forced_zero hD b.r hi w hz)
  have he := hq b.p
  rw [hD.1,mul_one] at he
  intro t
  rw [he,hq]

#print axioms forced_zero
#print axioms active_row
#print axioms rank_one_inactive
#print axioms rank_one_detects
end Samples
end R21.Pole
