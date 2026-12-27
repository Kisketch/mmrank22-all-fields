import R21.HTransFormula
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

variable {H : Data d c e ξ i η} (E : Relations A H)

def InMix (j : Fin 21) : Prop := F.Z (A.observed j) = 0 ∧ F.X (A.observed j) ≠ 0 ∧
  F.Y (A.observed j) ≠ 0 ∧ A.primary j ≠ 0

theorem mixed_member (hm : F.Mixed) : ∃ j, F.InMix j := by
  obtain ⟨j,_,hz,hx,hy,ha,_⟩ := hm
  exact ⟨j,hz,hx,hy,ha⟩

theorem mixed_expand (j : Fin 21) (hm : F.InMix j) :
    d.V j *ᵥ A.x = F.X (A.observed j) • c.first + F.Y (A.observed j) • (d.V F.k *ᵥ A.x) := by
  have hh := expand_basis F.B (A.observed j)
  rw [show F.B.coord 2 (A.observed j) = 0 from hm.1,zero_smul,add_zero,F.h0,F.h1] at hh
  exact hh

theorem mixed_slope (hg : A.Good η) (ht : F.Z η ≠ 0) (hR : E.R ⬝ᵥ F.B 1 = 0)
    (j : Fin 21) (hm : F.InMix j) :
    F.X (A.observed j) * A.offset j η =
      E.delta F.B * F.Y (A.observed j) * A.primary j η := by
  have hh := E.ratio_all F.B F.h0 hg hR j
  change A.offset j η * (F.X (A.observed j) * F.Z η - F.Z (A.observed j) * F.X η) =
    E.delta F.B * A.primary j η * (F.Y (A.observed j) * F.Z η - F.Z (A.observed j) * F.Y η) at hh
  rw [hm.1,zero_mul,zero_mul,sub_zero,sub_zero] at hh
  apply mul_right_cancel₀ ht
  linear_combination hh

theorem scaled_other (hg : A.Good η) (H : Data d c e ξ i η) (E : Relations A H)
    (j : Fin 21) (hj : A.primary j η ≠ 0) (α β : K)
    (h : α * A.offset j η = β * A.primary j η) :
    α * (H.h ⬝ᵥ (d.V j *ᵥ A.transColumn H)) = β * (H.h ⬝ᵥ (d.V j *ᵥ H.secondAxis)) ∧
    α * (H.f ⬝ᵥ (d.V j *ᵥ A.transColumn H)) =
      β * (H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) + E.Q ⬝ᵥ (d.V j *ᵥ H.inputAxis)) +
      α * ((A.slope η • E.Q - E.P) ⬝ᵥ (d.V j *ᵥ H.inputAxis)) := by
  constructor
  · have hh := H.raw_pair.2.2.2 j (A.across η)
    have hs := H.raw_pair.2.2.2 j c.last
    rw [A.across_y H hg,zero_mul,add_zero] at hh
    rw [dotProduct_comm H.y,H.hsy,zero_mul,add_zero] at hs
    rw [transColumn,Data.secondAxis,hh,hs,← mul_assoc,← mul_assoc β]
    exact congrArg (fun v => v * _) h
  have he := E.other j
  change c.last ⬝ᵥ (d.U j *ᵥ η) ≠ 0 at hj
  unfold transColumn across
  rw [mulVec_sub,mulVec_smul,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    sub_dotProduct,smul_dotProduct,smul_eq_mul]
  change α * (A.across η ⬝ᵥ (d.U j *ᵥ η)) = β * (c.last ⬝ᵥ (d.U j *ᵥ η)) at h
  rw [across,sub_dotProduct,smul_dotProduct,smul_eq_mul] at h
  change _ * (_ + E.P ⬝ᵥ (d.V j *ᵥ H.inputAxis)) = _ * (H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) +
    E.Q ⬝ᵥ (d.V j *ᵥ H.inputAxis)) at he
  apply mul_left_cancel₀ hj
  unfold Data.secondAxis at he ⊢
  linear_combination α * he + (H.f ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ c.last)) +
    E.Q ⬝ᵥ (d.V j *ᵥ H.inputAxis)) * h

#print axioms mixed_expand
#print axioms mixed_slope
#print axioms scaled_other
end Plane
end Axes
end R21.Solo
