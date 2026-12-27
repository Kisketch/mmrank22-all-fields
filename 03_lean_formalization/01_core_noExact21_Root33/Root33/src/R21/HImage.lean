import R21.HFixedTrans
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

theorem image_first (hg : A.Good η) (z : PlaneV H.y) :
    ∃ r : K, (H.A z).val = r • A.across η := by
  have hne : d.V i *ᵥ H.inputAxis ≠ 0 := H.hxi
  obtain ⟨n,hn⟩ := c.U_mem A.hi
  change vecMulVec c.first n = d.V i at hn
  have hn' : n ⬝ᵥ H.inputAxis ≠ 0 := fun h0 => hne
    (by rw [← hn,vecMulVec_mulVec,op_smul_eq_smul,h0,zero_smul])
  have hni : H.h ⬝ᵥ (d.V i *ᵥ H.inputAxis) ≠ 0 := by
    rw [← hn,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero hn' H.hh
  have he := H.anchor_eval _ A.hi H.a
  have ha : H.a ⬝ᵥ (d.U i *ᵥ η) ≠ 0 := fun h0 => hni (by rw [Data.inputAxis,he,h0,zero_mul])
  have hf (v) : H.f ⬝ᵥ (d.V i *ᵥ v) = 0 := by
    rw [← hn,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,H.hfp,smul_zero]
  have hh := H.raw_read z i
  rw [hf,hf,add_zero,mul_zero,add_zero,H.anchor_eval _ A.hi] at hh
  have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)).resolve_right
    (H.anchor_weight i A.hi)
  obtain ⟨r,s,hs⟩ := pair_span _ _ _ H.y_ne (A.side_pair H hg).1
    (A.across_y H hg) (A.across_independent H hg) _ (H.A z).property
  rw [← hs,add_dotProduct,smul_dotProduct,smul_dotProduct,A.across_i hg,smul_zero,add_zero,
    smul_eq_mul] at h0
  rw [(mul_eq_zero.mp h0).resolve_right (hg.2.2.1 i A.hi),zero_smul,zero_add] at hs
  exact ⟨s,hs.symm⟩

theorem image_second (hg : A.Good η) (j : Fin 21) (v : K) (hv : v ≠ 0)
    (he : A.observed j = v • c.first) (hj : A.primary j η ≠ 0)
    (hz : d.V j *ᵥ A.transColumn H = 0)
    (hfs : H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) ≠ 0) (z : PlaneV H.y) :
    ∃ r : K, (H.B z).val = r • A.across η := by
  obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
  have hX : d.V j *ᵥ (H.J.val *ᵥ H.a) = (q*v) • c.first := by
    change d.V j *ᵥ H.inputAxis = _
    rw [hx,mulVec_smul,show d.V j *ᵥ A.x = _ from he,smul_smul]
  have hh := H.raw_pair.2.2.2 j H.a
  rw [hX,dotProduct_smul,dotProduct_smul,H.hfp,smul_zero,mul_zero,add_zero,smul_eq_mul] at hh
  have ha : H.a ⬝ᵥ (d.U j *ᵥ η) ≠ 0 := fun h0 =>
    mul_ne_zero (mul_ne_zero hq hv) H.hh (by rw [hh,h0,zero_mul])
  obtain ⟨b,hb⟩ := image_first (H := H) hg z
  have h := H.raw_read z j
  change d.V j *ᵥ (H.J.val *ᵥ A.across η) = 0 at hz
  rw [hb,mulVec_smul,mulVec_smul,hz,smul_zero,dotProduct_zero,
    zero_add,hX,dotProduct_smul,H.hfp,smul_zero,mul_zero,add_zero] at h
  have h0 := (mul_eq_zero.mp h).resolve_left ha
  obtain ⟨r,s,hs⟩ := pair_span _ _ _ H.y_ne (A.side_pair H hg).1
    (A.across_y H hg) (A.across_independent H hg) _ (H.B z).property
  change d.V j *ᵥ (H.J.val *ᵥ A.across η) = 0 at hz
  rw [← hs,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul,hz,
    smul_zero,add_zero,dotProduct_smul,smul_eq_mul] at h0
  rw [(mul_eq_zero.mp h0).resolve_right hfs,zero_smul,zero_add] at hs
  exact ⟨s,hs.symm⟩

#print axioms image_first
#print axioms image_second
end Axes
end R21.Solo
