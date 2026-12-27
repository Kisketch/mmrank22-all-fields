import R21.MotionFields
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i} {H : Data d c e ξ i η}

namespace Plane
variable (F : Plane A)

include F in
theorem pivot_zero : d.V i *ᵥ e.first = 0 := by
  have h : i ≠ A.k := by
    intro he
    apply F.ht
    rw [show d.V A.k = d.V i from congrArg d.V he.symm,F.hz]
  exact anchor_kills c e A.hk A.he A.hi h

theorem pick_rho : ∃ r : K, r ≠ 0 ∧ d.V A.k *ᵥ F.z = r • (d.V A.k *ᵥ e.first) := by
  have ht : d.V A.k *ᵥ e.first ≠ 0 := by
    intro h0
    apply A.he
    change trace (d.V A.k * vecMulVec e.first e.last) = 0
    rw [mul_vecMulVec,h0,zero_vecMulVec,trace_zero]
  obtain ⟨n,hn⟩ := c.U_mem A.hk
  change vecMulVec c.first n = d.V A.k at hn
  have hx := F.ht
  rw [← hn,vecMulVec_mulVec,op_smul_eq_smul] at ht hx
  have hnt : n ⬝ᵥ e.first ≠ 0 := fun h => ht (by rw [h,zero_smul])
  have hnz : n ⬝ᵥ F.z ≠ 0 := fun h => hx (by rw [h,zero_smul])
  refine ⟨(n ⬝ᵥ F.z)/(n ⬝ᵥ e.first),div_ne_zero hnz hnt,?_⟩
  rw [← hn,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,smul_smul,
    div_mul_cancel₀ _ hnt]

theorem anchor_proportion (H : Data d c e ξ i η) (j : Fin 21) (hj : j ∈ c.support)
    (w : ProfileCol K) (m : K) (he : w ⬝ᵥ (d.U j *ᵥ η) = m * (c.last ⬝ᵥ (d.U j *ᵥ η))) :
    d.V j *ᵥ (H.J.val *ᵥ w) = m • (d.V j *ᵥ H.secondAxis) := by
  obtain ⟨n,hn⟩ := c.U_mem hj
  change vecMulVec c.first n = d.V j at hn
  have hh : H.h ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ w)) = m * (H.h ⬝ᵥ (d.V j *ᵥ H.secondAxis)) := by
    rw [Data.secondAxis,H.anchor_eval j hj,H.anchor_eval j hj,he,mul_assoc]
  simp only [← hn,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul] at hh ⊢
  rw [← mul_assoc] at hh
  rw [smul_smul,mul_right_cancel₀ H.hh hh]

theorem trans_formula (H : Data d c e ξ i η) (hg : A.Good η) (a b r : K)
    (hr : d.V A.k *ᵥ F.z = r • (d.V A.k *ᵥ e.first))
    (hs : H.secondAxis = a • F.z + b • A.x) :
    let m := (A.side η ⬝ᵥ (d.U A.j *ᵥ η)) / A.primary A.j η
    A.transColumn H = a • (m • (F.z - r • e.first) - A.slope η • F.z) := by
  intro m
  have hk := H.cross_label_ne A.hk A.he
  have hkill (j) (hj : j ∈ c.support) (hne : j ≠ i) : d.V j *ᵥ H.secondAxis = a • (d.V j *ᵥ F.z) := by
    obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
    have hh : d.V j *ᵥ H.inputAxis = 0 := H.hkill j hj hne
    rw [hx,mulVec_smul] at hh
    rw [hs,mulVec_add,mulVec_smul,mulVec_smul,(smul_eq_zero.mp hh).resolve_left hq,smul_zero,add_zero]
  have h0 : A.side η ⬝ᵥ (d.U A.k *ᵥ η) = 0 := by
    rw [side,sub_dotProduct,smul_dotProduct,smul_dotProduct,off_row A.hr A.he A.hrk A.n A.hn,
      off_row A.ht A.he A.htk A.m A.hm,smul_zero,smul_zero,sub_zero]
  by_contra hne
  obtain ⟨j,hj,hv⟩ := sees d c _ (sub_ne_zero.mpr hne)
  apply hv
  rw [mulVec_sub,sub_eq_zero]
  by_cases hi : j = i
  · subst j
    rw [transColumn,A.across_kills H hg,mulVec_smul,mulVec_sub,mulVec_smul,mulVec_smul,
      mulVec_sub,mulVec_smul,F.hz,F.pivot_zero]
    simp
  by_cases hj' : j = A.j
  · subst j
    have ht : A.across η ⬝ᵥ (d.U A.j *ᵥ η) =
        (m - A.slope η) * (c.last ⬝ᵥ (d.U A.j *ᵥ η)) := by
      rw [across,sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_mul]
      exact congrArg (fun t => t - _) (div_mul_cancel₀ _ (hg.2.2.1 _ A.hj)).symm
    rw [transColumn,anchor_proportion H _ A.hj _ _ ht,hkill _ A.hj hi]
    simp only [mulVec_smul,mulVec_sub,anchor_kills c e A.hk A.he A.hj A.hjk,smul_zero,sub_zero]
    module
  have he := GD.three_support c A.hi A.hj A.hk A.hji.symm hk A.hjk j hj hi hj'
  subst j
  have ht : A.across η ⬝ᵥ (d.U A.k *ᵥ η) =
      (-A.slope η) * (c.last ⬝ᵥ (d.U A.k *ᵥ η)) := by
    rw [across,sub_dotProduct,h0,zero_sub,smul_dotProduct,smul_eq_mul,neg_mul]
  rw [transColumn,anchor_proportion H _ A.hk _ _ ht,hkill _ A.hk hi]
  simp only [mulVec_smul,mulVec_sub,hr,sub_self,smul_zero]
  module

#print axioms pick_rho
#print axioms trans_formula
end Plane
end Axes
end R21.Solo
