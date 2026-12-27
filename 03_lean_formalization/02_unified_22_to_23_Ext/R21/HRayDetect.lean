import R21.HRayDiff
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]


theorem ray_detect (H : Data d c e ξ i η) (hg : A.Good η) (ht : F.Z η ≠ 0) (E : Relations A H)
    (z : ProfileCol K) (b : K) (hb : b ≠ 0) (hZ : z = b • A.transColumn H)
    (hm : Match d A.x z (A.across η) η)
    (j : Fin 21) (q : K) (hq : q ≠ 0) (he : A.observed j = q • (A.observed F.k))
    (hsj : c.last ⬝ᵥ (d.U j *ᵥ η) = 0) (hn : A.offset j η ≠ 0)
    (ha : Avoids η (d.V j - q • d.V F.k))
    (hspan : η ∉ Submodule.span K {d.V j *ᵥ z,d.V F.k *ᵥ z}) :
    d.V j *ᵥ H.secondAxis = q • (d.V F.k *ᵥ H.secondAxis) ∧
    (∃ r : K, d.V j *ᵥ A.transColumn H = r • (d.V F.k *ᵥ A.transColumn H)) ∧
    d.V j *ᵥ H.inputAxis = q • (d.V F.k *ᵥ H.inputAxis) ∧
    H.f ⬝ᵥ (d.V j *ᵥ H.inputAxis) ≠ 0 ∧ H.a ⬝ᵥ (d.U j *ᵥ η) ≠ 0 := by
  have hne : A.observed F.k ≠ 0 := F.h1 ▸ F.B.ne_zero 1
  have hj : A.observed j ≠ 0 := he.symm ▸ smul_ne_zero hq hne
  have hf : H.f ⬝ᵥ (d.V F.k *ᵥ A.x) ≠ 0 := by
    intro hz
    exact H.hp.2.2.1.ne_zero 1 (two_zeros F.B H.f η H.hp.2.1
      (by rw [F.h0,H.hfp]) (by rw [F.h1];exact hz) ht)
  obtain ⟨a,ha0,hx⟩ := H.x_fixed A.x A.hx A.hW
  change d.V j *ᵥ A.x = q • (d.V F.k *ᵥ A.x) at he
  have hx' : d.V j *ᵥ H.inputAxis = q • (d.V F.k *ᵥ H.inputAxis) := by
    rw [hx,mulVec_smul,mulVec_smul,he,smul_comm]
  have h0 : c.last ⬝ᵥ (d.U F.k *ᵥ η) = 0 := by
    rcases F.hk with h|h
    · rw [h];exact Data.high_read A.hk A.he A.hr A.hrk
    rw [h];exact Data.high_read A.hk A.he A.ht A.htk
  have hw : A.side η ⬝ᵥ (d.U F.k *ᵥ η) ≠ 0 := by
    rcases F.hk with h|h
    · rw [h];exact (A.side_pair H hg).2.2.2.1
    rw [h];exact (A.side_pair H hg).2.2.2.2
  have hwj : A.side η ⬝ᵥ (d.U j *ᵥ η) ≠ 0 := by
    rwa [offset,across,sub_dotProduct,smul_dotProduct,hsj,smul_zero,sub_zero] at hn
  have hsk : H.Silent E.Q F.k := by
    rcases F.hk with h|h
    · rw [h];exact E.hsr
    rw [h];exact E.hst
  obtain ⟨_,h2,h1⟩ := H.spoke _ E.D E.R E.P E.Q E.first E.other j hsj hwj
  have hh := H.difference (Q := E.Q) (j := j) ⟨h1,h2⟩ hsk q hx' ha
  rw [sub_mulVec,smul_mulVec,sub_eq_zero] at hh
  refine ⟨hh,?_,hx',?_,effective j hj H⟩
  · obtain ⟨r,hr⟩ := hm.parallel H.hn j F.k q he hj hne hn
      (by rw [across,sub_dotProduct,smul_dotProduct,h0,smul_zero,sub_zero];exact hw) hspan
    rw [hZ,mulVec_smul,mulVec_smul,smul_comm r] at hr
    exact ⟨r,smul_right_injective _ hb hr⟩
  rw [hx',hx,mulVec_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact mul_ne_zero hq (mul_ne_zero ha0 hf)

#print axioms ray_detect
end Plane
end Axes
end R21.Solo
