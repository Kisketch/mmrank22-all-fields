import R21.HProjectionFields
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
variable (A : Axes d c e ξ i)

noncomputable def slope (t : ProfileCol K) :=
  (A.side t ⬝ᵥ (d.U i *ᵥ t)) / (c.last ⬝ᵥ (d.U i *ᵥ t))
noncomputable def across (t : ProfileCol K) := A.side t - A.slope t • c.last

theorem across_y (H : Data d c e ξ i η) (hg : A.Good η) : H.y ⬝ᵥ A.across η = 0 := by
  obtain ⟨h1,h2,_⟩ := A.side_pair H hg
  rw [across,dotProduct_sub,dotProduct_smul,h1,h2,smul_zero,sub_zero]

theorem across_i (hg : A.Good η) : A.across η ⬝ᵥ (d.U i *ᵥ η) = 0 := by
  rw [across,slope,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    div_mul_cancel₀ _ (hg.2.2.1 i A.hi),sub_self]

theorem across_independent (H : Data d c e ξ i η) (hg : A.Good η) :
    LinearIndependent K ![c.last,A.across η] := by
  have hi := (A.side_pair H hg).2.2.1
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  have hh : (a - b*A.slope η) • c.last + b • A.side η = 0 := by
    unfold across at h
    rw [← h]
    module
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hi _ _ hh
  rw [hb,zero_mul,sub_zero] at ha
  exact ⟨ha,hb⟩

theorem across_kills (H : Data d c e ξ i η) (hg : A.Good η) :
    d.V i *ᵥ (H.J.val *ᵥ A.across η) = 0 := by
  have hh := H.anchor_eval i A.hi (A.across η)
  rw [A.across_i hg,zero_mul] at hh
  obtain ⟨n,hn⟩ := c.U_mem A.hi
  change vecMulVec c.first n = d.V i at hn
  rw [← hn,vecMulVec_mulVec,op_smul_eq_smul] at hh ⊢
  rw [dotProduct_smul,smul_eq_mul] at hh
  rw [(mul_eq_zero.mp hh).resolve_right H.hh,zero_smul]

namespace Relations
variable {A : Axes d c e ξ i} {H : Data d c e ξ i η} (E : Relations A H)

theorem other_slope (hg : A.Good η) : E.P ⬝ᵥ c.first = (E.Q ⬝ᵥ c.first) * A.slope η := by
  have hh := E.other i
  have hf (v) : H.f ⬝ᵥ (d.V i *ᵥ v) = 0 := by
    obtain ⟨n,hn⟩ := c.U_mem A.hi
    change vecMulVec c.first n = d.V i at hn
    rw [← hn,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,H.hfp,smul_zero]
  rw [hf,hf,zero_add,zero_add] at hh
  have hz : (E.P - A.slope η • E.Q) ⬝ᵥ (d.V i *ᵥ H.inputAxis) = 0 := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,slope,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (hg.2.2.1 i A.hi),mul_comm]
    exact hh
  have he := H.fixed_axis_pair _ hz
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero,mul_comm] at he
  exact he

theorem first_shift (hg : A.Good η) (j : Fin 21) :
    ((E.D - A.slope η • E.R) ⬝ᵥ (d.V j *ᵥ A.x)) * (c.last ⬝ᵥ (d.U j *ᵥ η)) =
    (E.R ⬝ᵥ (d.V j *ᵥ A.x)) * (A.across η ⬝ᵥ (d.U j *ᵥ η)) := by
  obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
  have hh := E.first j
  rw [hx,mulVec_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  apply mul_left_cancel₀ hq
  rw [across,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  linear_combination hh

#print axioms other_slope
#print axioms first_shift
end Relations
#print axioms across_independent
#print axioms across_kills
end Axes
end R21.Solo
