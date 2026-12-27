import R21.HFirstOrder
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

structure Variation (F : Plane A) (p : MvPolynomial (Fin 3) K) where
  P : ProfileCol K → Prop
  δ : ProfileCol K → K
  r : K
  hr : r ≠ 0
  dense : R21.Joint.Dense P
  valid : ∀ t, P t → F.At p t
  nz : ∀ t, P t → δ t ≠ 0
  good : ∀ t, P t → ∀ j, A.primary j ≠ 0 → A.primary j t ≠ 0
  factor : ∀ t, P t → ∀ j, F.firstFactor j ≠ 0 → F.firstFactor j t ≠ 0
  slope : ∀ t, P t → ∀ j, A.offset j t * F.firstFactor j t =
    δ t * A.primary j t * F.lastFactor j t
  diff : ∀ t, P t → ∀ j k, F.InMix j → F.InMix k →
    F.motion r (δ t) t j - F.motion r (δ t) t k ∈ Submodule.span K {t}

theorem system_data (hd : R21.Joint.Dense (F.At p)) : Nonempty (Variation F p) := by
  obtain ⟨r,hr,hr'⟩ := F.pick_rho
  let P := fun t => (F.At p t ∧ ∀ j, A.primary j ≠ 0 → A.primary j t ≠ 0) ∧
    ∀ j, F.firstFactor j ≠ 0 → F.firstFactor j t ≠ 0
  have hP : R21.Joint.Dense P := avoid_all (avoid_all hd A.primary) F.firstFactor
  have h (t) : ∃ δ, P t → δ ≠ 0 ∧
      (∀ j, A.offset j t * F.firstFactor j t = δ * A.primary j t * F.lastFactor j t) ∧
      ∀ j k, F.InMix j → F.InMix k →
        F.motion r δ t j - F.motion r δ t k ∈ Submodule.span K {t} := by
    by_cases ht : P t
    · obtain ⟨_,hg,hz,H,E,hR,⟨a,b,ha,_,hs⟩,hδ,he⟩ := ht.1.1
      refine ⟨E.delta F.B,fun _ => ⟨hδ,?_,?_⟩⟩
      · intro j
        simp only [firstFactor,lastFactor,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
        exact he j
      intro j k hj hk
      exact F.motion_diff E hg hz hR a b r ha hr' hs j k hj hk
        (ht.1.2 _ hj.2.2.2) (ht.1.2 _ hk.2.2.2)
    exact ⟨0,fun h => (ht h).elim⟩
  choose δ he using h
  exact ⟨⟨P,δ,r,hr,hP,fun _ ht => ht.1.1,fun t ht => (he t ht).1,
    fun _ ht => ht.1.2,fun _ ht => ht.2,fun t ht => (he t ht).2.1,
    fun t ht => (he t ht).2.2⟩⟩

theorem base_factors (j : Fin 21) :
    F.firstFactor j c.first = -F.Z (A.observed j) ∧ F.lastFactor j c.first = 0 := by
  simp [firstFactor,lastFactor,X,Y,Z,← F.h0,Basis.coord_apply]

theorem prim_at_p (j : Fin 21) (hj : A.primary j c.first ≠ 0) :
    j ∈ c.support := by
  change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val j ≠ 0
  rw [Coefficients.alpha_hyperplaneInput_apply]
  exact hj

theorem anchor_plane (j : Fin 21) (hj : j ∈ c.support) :
    F.Z (A.observed j) = 0 ∧ F.Y (A.observed j) = 0 := by
  obtain ⟨n,hn⟩ := c.U_mem hj
  change vecMulVec c.first n = d.V j at hn
  rw [observed,← hn,vecMulVec_mulVec,op_smul_eq_smul,map_smul,map_smul,← F.h0]
  simp [Y,Z,Basis.coord_apply]

#print axioms system_data
#print axioms base_factors
#print axioms anchor_plane
end Plane
end Axes
end R21.Solo
