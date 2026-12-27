import R21.HSplit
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

noncomputable abbrev transColumn (A : Axes d c e ξ i) (H : Data d c e ξ i η) :=
  H.J.val *ᵥ A.across η

theorem trans_ne (H : Data d c e ξ i η) (hg : A.Good η) : A.transColumn H ≠ 0 := by
  have hn : A.across η ≠ 0 := (A.across_independent H hg).ne_zero 1
  exact fun he => hn ((Matrix.mulVec_injective_iff_isUnit.mpr H.J.isUnit) (he.trans (mulVec_zero _).symm))

theorem input_visible (A : Axes d c e ξ i) : ∃ r : K, r ≠ 0 ∧ d.V i *ᵥ A.x = r • c.first := by
  obtain ⟨n,hn⟩ := c.U_mem A.hi
  change vecMulVec c.first n = d.V i at hn
  have hne : d.V i *ᵥ A.x ≠ 0 := by
    intro hz
    have hh : d.V i * d.W i ≠ 0 := c.product_ne_zero A.hi
    exact hh (by rw [A.hW,mul_vecMulVec,hz,zero_vecMulVec])
  rw [← hn,vecMulVec_mulVec,op_smul_eq_smul] at hne ⊢
  exact ⟨_,fun he => hne (by rw [he,zero_smul]),rfl⟩

theorem shared_trans (A : Axes d c e ξ i) (H : Data d c e ξ i η) (hg : A.Good η)
    (E : Relations A H) (j : Fin 21) (v : K) (hv : v ≠ 0)
    (he : A.observed j = v • c.first) (hj : A.primary j η ≠ 0)
    (r : K) (ha : Avoids η (d.V j - r • d.V i)) :
    d.V j *ᵥ A.transColumn H = 0 := by
  obtain ⟨hh,hf⟩ := E.transverse_zero hg j v hv he hj
  have h0 : (d.V j - r • d.V i) *ᵥ A.transColumn H = d.V j *ᵥ A.transColumn H := by
    rw [sub_mulVec,smul_mulVec,show d.V i *ᵥ A.transColumn H = 0 from A.across_kills H hg,
      smul_zero,sub_zero]
  rw [← h0]
  exact diff_zero _ ha H.h H.f H.hn H.hp.1 H.hp.2.1 H.hp.2.2.1 _
    (by rw [h0];exact hh) (by rw [h0];exact hf)

theorem repeat_nonzero (A : Axes d c e ξ i) (H : Data d c e ξ i η) (hg : A.Good η)
    (j : Fin 21) (v : K) (he : A.observed j = v • c.first)
    (hz : d.V j *ᵥ A.transColumn H = 0)
    (θ : ProfileCol K) (hθ : H.f ⬝ᵥ (d.V j *ᵥ θ) ≠ 0) :
    H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) ≠ 0 := by
  obtain ⟨B,h0,h1,h2⟩ := axis_basis hg H
  obtain ⟨q,_,hx⟩ := H.x_fixed A.x A.hx A.hW
  have ha : H.f ⬝ᵥ (d.V j *ᵥ H.inputAxis) = 0 := by
    rw [hx,mulVec_smul,show d.V j *ᵥ A.x = _ from he,dotProduct_smul,dotProduct_smul,
      H.hfp,smul_zero,smul_zero]
  intro h
  apply hθ
  rw [expand_basis B θ,h0,h1,h2,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,
    show d.V j *ᵥ (H.J.val *ᵥ A.across η) = 0 from hz,smul_zero,add_zero,dotProduct_add,
    dotProduct_smul,dotProduct_smul,h,ha,smul_zero,smul_zero,zero_add]

theorem common_line (A : Axes d c e ξ i) (H : Data d c e ξ i η) (hg : A.Good η)
    (j : Fin 21) (hs : H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) ≠ 0)
    (z : ProfileCol K) (hi : d.V i *ᵥ z = 0) (hj : d.V j *ᵥ z = 0)
    (v : K) (he : A.observed j = v • c.first)
    (hz : d.V j *ᵥ A.transColumn H = 0) :
    ∃ r : K, z = r • A.transColumn H := by
  obtain ⟨B,h0,h1,h2⟩ := axis_basis hg H
  obtain ⟨q,_,hx⟩ := H.x_fixed A.x A.hx A.hW
  have ha : H.f ⬝ᵥ (d.V j *ᵥ H.inputAxis) = 0 := by
    rw [hx,mulVec_smul,show d.V j *ᵥ A.x = _ from he,dotProduct_smul,dotProduct_smul,
      H.hfp,smul_zero,smul_zero]
  have hB : B 1 = A.transColumn H := h1
  have hrep : z = B.coord 0 z • H.secondAxis + B.coord 1 z • A.transColumn H +
      B.coord 2 z • H.inputAxis := by
    simpa only [h0,hB,h2] using expand_basis B z
  have hh : H.f ⬝ᵥ (d.V j *ᵥ z) = 0 := by rw [hj,dotProduct_zero]
  rw [hrep,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,hz,smul_zero,add_zero,
    dotProduct_add,dotProduct_smul,dotProduct_smul,ha,smul_zero,add_zero,smul_eq_mul] at hh
  rw [(mul_eq_zero.mp hh).resolve_right hs,zero_smul,zero_add] at hrep
  rw [hrep,mulVec_add,mulVec_smul,mulVec_smul,
    show d.V i *ᵥ A.transColumn H = 0 from A.across_kills H hg,smul_zero,zero_add] at hi
  rw [(smul_eq_zero.mp hi).resolve_right H.hxi,zero_smul,add_zero] at hrep
  exact ⟨_,hrep⟩

#print axioms shared_trans
#print axioms repeat_nonzero
#print axioms common_line
end Axes
end R21.Solo
