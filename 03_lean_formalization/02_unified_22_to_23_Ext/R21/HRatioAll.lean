import R21.HBasis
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

noncomputable abbrev observed (A : Axes d c e ξ i) (j : Fin 21) := d.V j *ᵥ A.x
noncomputable abbrev primary (A : Axes d c e ξ i) (j : Fin 21) := readForm (d.U j) c.last
noncomputable def offset (A : Axes d c e ξ i) (j : Fin 21) (t : ProfileCol K) :=
  A.across t ⬝ᵥ (d.U j *ᵥ t)

namespace Relations
variable (E : Relations A H)
noncomputable def delta (E : Relations A H) (B : Basis (Fin 3) K (ProfileCol K)) :=
  ((E.D - A.slope η • E.R) ⬝ᵥ B 1) / (E.R ⬝ᵥ B 0)

theorem delta_ne (B : Basis (Fin 3) K (ProfileCol K)) (h0 : B 0 = c.first)
    (hg : A.Good η) (hη : B.coord 2 η ≠ 0) : E.delta B ≠ 0 := by
  apply div_ne_zero _ (by rw [h0];exact E.rp_ne hg)
  intro hz
  have he : η ⬝ᵥ (E.D - A.slope η • E.R) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,E.hD,E.hR,smul_zero,sub_zero]
  have hp : (E.D - A.slope η • E.R) ⬝ᵥ B 0 = 0 := by
    rw [h0,sub_dotProduct,smul_dotProduct,smul_eq_mul,E.reduced_slope hg]
    unfold slope
    rw [mul_comm,sub_self]
  have hh := two_zeros B _ η he hp hz hη
  exact (linearIndependent_fin2.mp E.hi).2 (A.slope η) (sub_eq_zero.mp hh).symm

theorem ratio_all (B : Basis (Fin 3) K (ProfileCol K)) (h0 : B 0 = c.first)
    (hg : A.Good η) (h1 : E.R ⬝ᵥ B 1 = 0) (j : Fin 21) :
    A.offset j η * (B.coord 0 (A.observed j) * B.coord 2 η - B.coord 2 (A.observed j) * B.coord 0 η) =
    E.delta B * A.primary j η *
      (B.coord 1 (A.observed j) * B.coord 2 η - B.coord 2 (A.observed j) * B.coord 1 η) := by
  let g := E.D - A.slope η • E.R
  have he : η ⬝ᵥ g = 0 := by
    unfold g
    rw [dotProduct_sub,dotProduct_smul,E.hD,E.hR,smul_zero,sub_zero]
  have hp : g ⬝ᵥ B 0 = 0 := by
    rw [h0]
    unfold g
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,E.reduced_slope hg]
    unfold slope
    rw [mul_comm,sub_self]
  have hR := ratio_eval' B E.R η (A.observed j) E.hR h1
  have hD := ratio_eval B g η (A.observed j) he hp
  have hn : E.R ⬝ᵥ B 0 ≠ 0 := by rw [h0];exact E.rp_ne hg
  have hc : (g ⬝ᵥ A.observed j) * A.primary j η = (E.R ⬝ᵥ A.observed j) * A.offset j η :=
    E.first_shift hg j
  change _ = ((g ⬝ᵥ B 1) / (E.R ⬝ᵥ B 0)) * _ * _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff hn]
  linear_combination -(A.offset j η) * hR + (A.primary j η) * hD - B.coord 2 η * hc

#print axioms delta_ne
#print axioms ratio_all
end Relations
end Axes
end R21.Solo
