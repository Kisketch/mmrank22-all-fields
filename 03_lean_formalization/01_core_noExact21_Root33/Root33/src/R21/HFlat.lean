import R21.HAlong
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

theorem skew_side (u v : ProfileCol K) :
    A.side u ⬝ᵥ (d.U ξ *ᵥ v) = -(A.side v ⬝ᵥ (d.U ξ *ᵥ u)) := by
  change ((A.n ⬝ᵥ (d.U ξ *ᵥ u)) • A.m - (A.m ⬝ᵥ (d.U ξ *ᵥ u)) • A.n) ⬝ᵥ _ =
    -(((A.n ⬝ᵥ (d.U ξ *ᵥ v)) • A.m - (A.m ⬝ᵥ (d.U ξ *ᵥ v)) • A.n) ⬝ᵥ _)
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

theorem flat_witness (hd : R21.Joint.Dense (F.At p)) :
    ∃ t v, F.Z t = 0 ∧ F.X t ≠ 0 ∧ F.Y t ≠ 0 ∧ A.primary i t ≠ 0 ∧
      c.last ⬝ᵥ v = 0 ∧ A.side t ⬝ᵥ v ≠ 0 := by
  obtain ⟨η,_,_,hg,hz,H,_⟩ := hd 1 one_ne_zero
  let L := readForm (d.U ξ) (A.side η)
  have hL0 : L η = 0 := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp H.hY
    change A.side η ⬝ᵥ (d.U ξ *ᵥ η) = 0
    rw [← ha,dotProduct_smul,dotProduct_comm,(A.side_pair H hg).2.1,smul_zero]
  have hL : OnPlane F.Z (poly L) := by
    by_contra hn
    obtain ⟨q,hq⟩ := proportional F.Z L η hz hn
    have h0 := (mul_eq_zero.mp ((hq η).symm.trans hL0)).resolve_right hz
    have hr : d.U A.r *ᵥ η ∈ (d.U ξ).mulVecLin.range := by
      rw [A.plane];exact Data.high_read A.hk A.he A.hr A.hrk
    obtain ⟨w,hw⟩ := hr
    apply (A.side_pair H hg).2.2.2.1
    rw [← hw]
    exact (hq w).trans (by rw [h0,zero_mul])
  have hx : OnPlane F.Z (poly F.X) :=
    ⟨F.B 0,by simp [Z,Basis.coord_apply],by simp [X,Basis.coord_apply]⟩
  have hy : OnPlane F.Z (poly F.Y) :=
    ⟨F.B 1,by simp [Z,Basis.coord_apply],by simp [Y,Basis.coord_apply]⟩
  have hi : OnPlane F.Z (poly (A.primary i)) := by
    refine ⟨F.B 0,by simp [Z,Basis.coord_apply],?_⟩
    rw [poly_eval,F.h0]
    have hm := A.hi
    change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val i ≠ 0 at hm
    rw [Coefficients.alpha_hyperplaneInput_apply] at hm
    exact hm
  obtain ⟨t,ht,he⟩ := plane_product (plane_product hx hy) (plane_product hi hL)
  simp only [map_mul,poly_eval,mul_ne_zero_iff] at he
  refine ⟨t,d.U ξ *ᵥ η,ht,he.1.1,he.1.2,he.2.1,?_,?_⟩
  · have hm : d.U ξ *ᵥ η ∈ (d.U ξ).mulVecLin.range := ⟨η,rfl⟩
    rw [A.plane] at hm
    exact hm
  rw [skew_side,neg_ne_zero]
  exact he.2.2

#print axioms skew_side
#print axioms flat_witness
end Plane
end Axes
end R21.Solo
