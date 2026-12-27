import R21.HPrime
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
variable (A : Axes d c e ξ i) (H : Data d c e ξ i η)

theorem line_clear (hg : A.Good η) :
    ∃ z : ProfileCol K, (∃ a : K, a ≠ 0 ∧ z = H.secondAxis - a • A.x) ∧
      d.V i *ᵥ z = 0 ∧ d.V A.j *ᵥ z ≠ 0 ∧ d.V A.k *ᵥ z ≠ 0 := by
  obtain ⟨u,hu,hx⟩ := H.x_fixed A.x A.hx A.hW
  obtain ⟨n,hn⟩ := c.U_mem A.hi
  change vecMulVec c.first n = d.V i at hn
  have hi0 : d.V i *ᵥ H.inputAxis ≠ 0 := H.hxi
  have hi1 := H.anchor_active i A.hi (hg.2.2.1 i A.hi)
  have hxn : n ⬝ᵥ A.x ≠ 0 := by
    intro hz
    exact hi0 (by rw [hx,mulVec_smul,← hn,vecMulVec_mulVec,hz,op_smul_eq_smul,zero_smul,smul_zero])
  have hsn : n ⬝ᵥ H.secondAxis ≠ 0 := fun h => hi1
    (by rw [← hn,vecMulVec_mulVec,h,op_smul_eq_smul,zero_smul])
  let r := (n ⬝ᵥ H.secondAxis)/(n ⬝ᵥ A.x)
  let z := H.secondAxis - r • A.x
  have aux (l : Fin 21) (hl : l ∈ c.support) (hli : l ≠ i) : d.V l *ᵥ z ≠ 0 := by
    have h0 : d.V l *ᵥ H.inputAxis = 0 := H.hkill l hl hli
    rw [hx,mulVec_smul] at h0
    unfold z
    rw [mulVec_sub,mulVec_smul,(smul_eq_zero.mp h0).resolve_left hu,smul_zero,sub_zero]
    exact H.anchor_active _ hl (hg.2.2.1 l hl)
  refine ⟨z,⟨r,div_ne_zero hsn hxn,rfl⟩,?_,aux A.j A.hj A.hji,
    aux A.k A.hk (H.cross_label_ne A.hk A.he).symm⟩
  unfold z r
  rw [← hn,vecMulVec_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hxn,
    sub_self,op_smul_eq_smul,zero_smul]

theorem plane_constants {z : ProfileCol K} (hg : A.Good η) (hz : d.V i *ᵥ z = 0)
    (hj : d.V A.j *ᵥ z ≠ 0) (he : ∃ a b : K, a • A.x + b • H.secondAxis = z) :
    ∃ r t : K, r ≠ 0 ∧ t ≠ 0 ∧ H.secondAxis = r • z + t • A.x := by
  obtain ⟨u,hu,hx⟩ := H.x_fixed A.x A.hx A.hW
  have h0 : d.V A.j *ᵥ H.inputAxis = 0 := H.hkill _ A.hj A.hji
  rw [hx,mulVec_smul] at h0
  obtain ⟨a,b,h⟩ := he
  have hb : b ≠ 0 := by
    intro h'
    apply hj
    rw [← h,h',zero_smul,add_zero,mulVec_smul,(smul_eq_zero.mp h0).resolve_left hu,smul_zero]
  have ha : a ≠ 0 := by
    intro h'
    rw [← h,h',zero_smul,zero_add,mulVec_smul] at hz
    exact H.anchor_active i A.hi (hg.2.2.1 i A.hi) ((smul_eq_zero.mp hz).resolve_left hb)
  refine ⟨b⁻¹,-(b⁻¹*a),inv_ne_zero hb,neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hb) ha),?_⟩
  rw [← h,smul_add,inv_smul_smul₀ hb,smul_smul,neg_smul]
  abel

#print axioms line_clear
#print axioms plane_constants
end Axes
end R21.Solo
