import R21.HIdle
import R21.HFlat
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

theorem no_only (hd : R21.Joint.Dense (F.At p)) (hp : F.OnlyPivot) : False := by
  obtain ⟨t,v,ht,hx,hy,hi,hv,hv'⟩ := F.flat_witness hd
  obtain ⟨k,hk,hk'⟩ := F.off_at hd hp t hy
  let u := (A.primary i t * A.primary k t) • A.side t -
    ((A.side t ⬝ᵥ (d.U i *ᵥ t)) * A.primary k t + eval t (A.cleared k)) • c.last
  have huv : u ⬝ᵥ v ≠ 0 := by
    unfold u
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,hv,smul_zero,sub_zero,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hi hk') hv'
  have hsum := test_sum (A := A) t u F.X
  have hh := congrArg (fun M : Mat K => M *ᵥ v) hsum
  rw [Matrix.sum_mulVec,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul] at hh
  apply smul_ne_zero hx (smul_ne_zero huv A.hx)
  rw [← hh]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i
  · subst j
    rw [A.hW,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,hv,zero_smul,smul_zero]
  by_cases hz : F.X (A.observed j) = 0
  · rw [hz,mul_zero,zero_smul,zero_mulVec]
  have he : eval t (A.cleared j) * A.primary k t = eval t (A.cleared k) * A.primary j t := by
    by_cases ho : F.Z (A.observed j) = 0
    · have h0 := hp j hj ho hz
      rw [F.idle hd j ho hz h0,h0,map_zero,zero_mul,LinearMap.zero_apply,mul_zero]
    exact F.on_flat hd j k ho hk t ht hx hy
  have hu : u ⬝ᵥ (d.U j *ᵥ t) = 0 := by
    unfold u
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    rw [cleared_eval] at he
    change _ - _ * (A.primary j t) = 0
    linear_combination he
  rw [hu,zero_mul,zero_smul,zero_mulVec]

theorem extra (hd : R21.Joint.Dense (F.At p)) :
    ∃ j, j ≠ i ∧ F.Z (A.observed j) = 0 ∧ F.X (A.observed j) ≠ 0 ∧ A.primary j ≠ 0 := by
  by_contra! h
  exact F.no_only hd h

#print axioms no_only
#print axioms extra
end Plane
end Axes
end R21.Solo
