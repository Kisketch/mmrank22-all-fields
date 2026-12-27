import R21.HHeight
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

namespace Variation
variable {F : Plane A} (V : Variation F p)

theorem adjusted (H : Data d c e ξ i η) (a b : K)
    (hs : H.secondAxis = a • F.z + b • A.x)
    (j : Fin 21) (hj : F.InMix j) :
    d.V j *ᵥ H.secondAxis - F.Y (A.observed j) • (d.V F.k *ᵥ H.secondAxis) =
      F.X (A.observed j) • (a • F.correction j + b • c.first) := by
  rw [correction,smul_add (F.X _),smul_comm (F.X _) a,smul_inv_smul₀ hj.2.1,
    hs,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul,F.mixed_expand j hj]
  module

theorem ratio_scalar (α β q y x g f B : K) (hα : α ≠ 0) (hx : x ≠ 0)
    (he : y * (α * B) = (q * (α * g + β * f)) * x) :
    (y/x) * B = q * g + q * f * (β/α) := by
  field_simp
  <;> linear_combination he

theorem balance_height (ht : V.P η) (H : Data d c e ξ i η) (E : Relations A H)
    (a b : K) (hs : H.secondAxis = a • F.z + b • A.x) :
    ∃ P Q : K, P ≠ 0 ∧ ∀ j, F.InMix j →
      heightValue (A := A) H j * (H.h ⬝ᵥ (a • F.correction j + b • c.first)) =
        P + Q * param F j := by
  let g := H.h + (H.y ⬝ᵥ H.a) • H.f
  obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
  have hr : H.h ⬝ᵥ (d.V F.k *ᵥ H.secondAxis) = 0 := by
    rcases F.hk with h|h
    · rw [h];exact E.hsr.1
    rw [h];exact E.hst.1
  refine ⟨q * (g ⬝ᵥ c.first),q * (g ⬝ᵥ (d.V F.k *ᵥ A.x)),?_,?_⟩
  · unfold g
    rw [add_dotProduct,smul_dotProduct,H.hfp,smul_zero,add_zero]
    exact mul_ne_zero hq H.hh
  intro j hj
  have h1 := congrArg (fun v => H.h ⬝ᵥ v) (adjusted H a b hs j hj)
  rw [dotProduct_sub,dotProduct_smul,hr,smul_zero,sub_zero,dotProduct_smul,smul_eq_mul] at h1
  have h2 := R21.Pole.col_first H.raw_pair ((dotProduct_comm _ _).trans H.hsy) j
  change (H.a ⬝ᵥ (d.U j *ᵥ η)) * (H.h ⬝ᵥ (d.V j *ᵥ H.secondAxis)) =
      (g ⬝ᵥ (d.V j *ᵥ H.inputAxis)) * A.primary j η at h2
  have hR : g ⬝ᵥ (d.V j *ᵥ H.inputAxis) = q * (F.X (A.observed j) * (g ⬝ᵥ c.first) +
      F.Y (A.observed j) * (g ⬝ᵥ (d.V F.k *ᵥ A.x))) := by
    rw [hx,mulVec_smul,F.mixed_expand j hj,dotProduct_smul,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  rw [h1,hR] at h2
  exact ratio_scalar _ _ _ _ _ _ _ _ hj.2.1 (V.good η ht j hj.2.2.2) h2

#print axioms adjusted
#print axioms balance_height
end Variation
end Plane
end Axes
end R21.Solo
