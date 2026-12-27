import R21.HRayUnique
import R21.HSideFactor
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


theorem no_flat_y (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed) (j : Fin 21)
    (hz : F.Z (A.observed j) = 0) (hy : F.Y (A.observed j) ≠ 0) : A.primary j = 0 := by
  by_cases hx : F.X (A.observed j) = 0
  · exact F.silent hd j hz hx hy
  by_contra ha
  have hj : j ≠ i := by intro h;subst j;exact hy F.label_zero
  exact hn ⟨j,hj,hz,hx,hy,ha,F.off_p hd j hj hx⟩

theorem no_flat_x (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed) (j : Fin 21)
    (hz : F.Z (A.observed j) = 0) (hx : F.X (A.observed j) ≠ 0) : A.cleared j = 0 := by
  by_cases hy : F.Y (A.observed j) = 0
  · obtain ⟨V⟩ := F.system_data hd
    apply dense_poly V.dense
    intro t ht
    have hh := V.mixed_ratio t ht j hz
    rw [hy,mul_zero,zero_mul] at hh
    rw [clear_offset _ _ _ (V.valid t ht).2.1,(mul_eq_zero.mp hh).resolve_left hx,mul_zero]
  exact F.idle hd j hz hx (F.no_flat_y hd hn j hz hy)

theorem off_pivot (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed) :
    ∃ j, F.Z (A.observed j) ≠ 0 ∧ A.primary j (F.B 1) ≠ 0 := by
  by_contra! hh
  have ht := test_sum (A := A) (F.B 1) c.last F.Y
  rw [show F.Y (F.B 1) = 1 by simp [Y,Basis.coord_apply],one_smul] at ht
  refine ((outerProduct_eq_zero_iff A.x c.last).mp ?_).elim A.hx c.last_ne_zero
  rw [← ht]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h0 : F.Y (A.observed j) = 0
  · rw [h0,mul_zero,zero_smul]
  have hs : A.primary j (F.B 1) = 0 := by
    by_cases hz : F.Z (A.observed j) = 0
    · rw [F.no_flat_y hd hn j hz h0,LinearMap.zero_apply]
    exact hh j hz
  rw [show c.last ⬝ᵥ (d.U j *ᵥ F.B 1) = 0 from hs,zero_mul,zero_smul]

theorem off_restrict (j : Fin 21) (hj : F.Z (A.observed j) ≠ 0)
    (t : ProfileCol K) (ht : F.Z t = 0) : A.primary j t = F.Y t * A.primary j (F.B 1) := by
  have h0 : A.primary j (F.B 0) = 0 := by
    rw [F.h0];by_contra h;exact hj (F.anchor_plane j (prim_at_p _ h)).1
  conv => lhs; rw [expand_basis F.B t]
  rw [map_add,map_add,map_smul,map_smul,map_smul,h0,smul_zero,zero_add,
    show F.B.coord 2 t = 0 from ht,zero_smul,add_zero,smul_eq_mul]

theorem flat_factor (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed)
    (t : ProfileCol K) (ht : F.Z t = 0) (hx : F.X t ≠ 0) (hy : F.Y t ≠ 0) :
    ∃ r : K, ∀ j, F.Z (A.observed j) ≠ 0 → eval t (A.cleared j) = r * A.primary j (F.B 1) := by
  obtain ⟨k,hk,hne⟩ := F.off_pivot hd hn
  refine ⟨eval t (A.cleared k) / A.primary k (F.B 1),?_⟩
  intro j hj
  have he := F.on_flat hd j k hj hk t ht hx hy
  rw [F.off_restrict j hj t ht,F.off_restrict k hk t ht] at he
  rw [div_mul_eq_mul_div,eq_div_iff hne]
  apply mul_left_cancel₀ hy
  linear_combination he

#print axioms no_flat_x
#print axioms flat_factor
end Plane
end Axes
end R21.Solo
