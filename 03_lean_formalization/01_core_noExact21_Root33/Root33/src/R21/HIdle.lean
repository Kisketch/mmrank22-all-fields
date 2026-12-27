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

def OnlyPivot (F : Plane A) : Prop :=
  ∀ j, j ≠ i → F.Z (A.observed j) = 0 → F.X (A.observed j) ≠ 0 → A.primary j = 0

theorem label_zero : F.Y (A.observed i) = 0 := by
  obtain ⟨n,hn⟩ := c.U_mem A.hi
  change vecMulVec c.first n = d.V i at hn
  rw [observed,← hn,vecMulVec_mulVec,op_smul_eq_smul,map_smul,← F.h0]
  simp [Y,Basis.coord_apply]

theorem silent (hd : R21.Joint.Dense (F.At p)) (j : Fin 21) (hz : F.Z (A.observed j) = 0)
    (hx : F.X (A.observed j) = 0) (hy : F.Y (A.observed j) ≠ 0) :
    A.primary j = 0 := by
  by_contra hn
  obtain ⟨t,_,⟨_,_,ht,H,E,_,_,hδ,he⟩,hj⟩ := dense_avoid hd _ hn 1 one_ne_zero
  have hh := he j
  simp only [hz,hx,zero_mul,sub_zero,mul_zero] at hh
  exact mul_ne_zero (mul_ne_zero hδ hj) (mul_ne_zero hy ht) hh.symm

theorem idle (hd : R21.Joint.Dense (F.At p)) (j : Fin 21) (hz : F.Z (A.observed j) = 0)
    (hx : F.X (A.observed j) ≠ 0) (h0 : A.primary j = 0) : A.cleared j = 0 := by
  apply dense_poly hd
  intro t ht
  obtain ⟨_,hg,ht,H,E,_,_,_,he⟩ := ht
  have hh := he j
  rw [hz,h0,LinearMap.zero_apply,mul_zero,zero_mul,sub_zero,zero_mul] at hh
  rw [clear_offset _ _ _ hg,(mul_eq_zero.mp hh).resolve_right (mul_ne_zero hx ht),mul_zero]

theorem off_at (hd : R21.Joint.Dense (F.At p)) (hp : F.OnlyPivot)
    (t : ProfileCol K) (hy : F.Y t ≠ 0) :
    ∃ j, F.Z (A.observed j) ≠ 0 ∧ A.primary j t ≠ 0 := by
  by_contra! hh
  have ht := test_sum (A := A) t c.last F.Y
  have hn : vecMulVec A.x c.last ≠ 0 := fun h =>
    ((outerProduct_eq_zero_iff _ _).mp h).elim A.hx c.last_ne_zero
  apply smul_ne_zero hy hn
  rw [← ht]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h0 : F.Y (A.observed j) = 0
  · rw [h0,mul_zero,zero_smul]
  have hj : j ≠ i := by intro h;subst j;exact h0 F.label_zero
  have hs : A.primary j t = 0 := by
    by_cases hz : F.Z (A.observed j) = 0
    · by_cases hx : F.X (A.observed j) = 0
      · rw [F.silent hd j hz hx h0,LinearMap.zero_apply]
      rw [hp j hj hz hx,LinearMap.zero_apply]
    exact hh j hz
  rw [show c.last ⬝ᵥ (d.U j *ᵥ t) = 0 from hs,zero_mul,zero_smul]

#print axioms silent
#print axioms idle
#print axioms off_at
end Plane
end Axes
end R21.Solo
