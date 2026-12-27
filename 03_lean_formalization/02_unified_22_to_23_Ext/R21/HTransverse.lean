import R21.HRepeated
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

theorem axis_basis (hg : A.Good η) (H : Data d c e ξ i η) :
    ∃ B : Basis (Fin 3) K (ProfileCol K), B 0 = H.secondAxis ∧
      B 1 = H.J.val *ᵥ A.across η ∧ B 2 = H.inputAxis := by
  let L : Form K := (dotProductBilin K K H.y).comp ((↑(H.J⁻¹) : Mat K).mulVecLin)
  have hl (v) : L (H.J.val *ᵥ v) = H.y ⬝ᵥ v := by
    change H.y ⬝ᵥ ((↑(H.J⁻¹) : Mat K) *ᵥ (H.J.val *ᵥ v)) = _
    rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  have hin : Function.Injective H.J.val.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr H.J.isUnit
  have hi := (A.across_independent H hg).map' H.J.val.mulVecLin (LinearMap.ker_eq_bot.mpr hin)
  rw [show H.J.val.mulVecLin ∘ ![c.last,A.across η] = ![H.secondAxis,H.J.val *ᵥ A.across η] by
    funext v;fin_cases v <;> rfl] at hi
  exact make_basis _ _ _ L ((hl _).trans (A.side_pair H hg).1)
    ((hl _).trans (A.across_y H hg)) (by rw [Data.inputAxis,hl];exact H.ha) hi

namespace Relations
variable (E : Relations A H)

include E in
theorem parallel_offset (hg : A.Good η) (j : Fin 21) (v : K)
    (hv : v ≠ 0) (he : A.observed j = v • c.first) : A.offset j η = 0 := by
  have hh := E.first_shift hg j
  have hz : (E.D - A.slope η • E.R) ⬝ᵥ c.first = 0 := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,E.reduced_slope hg]
    unfold slope
    rw [mul_comm,sub_self]
  change d.V j *ᵥ A.x = v • c.first at he
  rw [he,dotProduct_smul,dotProduct_smul,hz,smul_zero,zero_mul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero hv (E.rp_ne hg))

include E in
theorem transverse_zero (hg : A.Good η) (j : Fin 21) (v : K)
    (hv : v ≠ 0) (he : A.observed j = v • c.first)
    (hj : A.primary j η ≠ 0) :
    H.h ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ A.across η)) = 0 ∧
    H.f ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ A.across η)) = 0 := by
  have hz : A.across η ⬝ᵥ (d.U j *ᵥ η) = 0 := E.parallel_offset hg j v hv he
  constructor
  · have h' := H.raw_pair.2.2.2 j (A.across η)
    rwa [A.across_y H hg,zero_mul,add_zero,hz,zero_mul] at h'
  have hx := E.other j
  obtain ⟨q,_,hq⟩ := H.x_fixed A.x A.hx A.hW
  change d.V j *ᵥ A.x = v • c.first at he
  have hy : A.side η ⬝ᵥ (d.U j *ᵥ η) = A.slope η * (c.last ⬝ᵥ (d.U j *ᵥ η)) := by
    rwa [across,sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at hz
  rw [hy,hq,mulVec_smul,he,smul_smul,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,E.other_slope hg] at hx
  rw [across,mulVec_sub,mulVec_smul,mulVec_sub,mulVec_smul,dotProduct_sub,
    dotProduct_smul,smul_eq_mul]
  apply mul_left_cancel₀ (show c.last ⬝ᵥ (d.U j *ᵥ η) ≠ 0 from hj)
  rw [mul_zero]
  unfold Data.secondAxis at hx
  linear_combination hx

#print axioms transverse_zero
end Relations
#print axioms axis_basis
end Axes
end R21.Solo
