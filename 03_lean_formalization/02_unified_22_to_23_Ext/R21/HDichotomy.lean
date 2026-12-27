import R21.HMatch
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

def Mixed (F : Plane A) : Prop :=
  ∃ j, j ≠ i ∧ F.Z (A.observed j) = 0 ∧ F.X (A.observed j) ≠ 0 ∧
    F.Y (A.observed j) ≠ 0 ∧ A.primary j ≠ 0 ∧ A.primary j c.first = 0

def Repeated (F : Plane A) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ (j : Fin 21) (L : Form K) (z : ProfileCol K),
    j ≠ i ∧ F.Z (A.observed j) = 0 ∧ F.X (A.observed j) ≠ 0 ∧ F.Y (A.observed j) = 0 ∧
    A.primary j ≠ 0 ∧ A.primary j c.first = 0 ∧ z ≠ 0 ∧ d.V i *ᵥ z = 0 ∧ d.V j *ᵥ z = 0 ∧
    (∀ t, A.primary i t ≠ 0 → A.slope t = L t) ∧
    R21.Joint.Dense (fun t => F.RepeatAt p j t ∧ Match d A.x z (A.side t - L t • c.last) t)

theorem matched_repeat {a : Alg21 K} (ho : OffAnchor a p) (hd : d ∈ orbit a)
    (hD : R21.Joint.Dense (F.At p)) (j : Fin 21) (hji : j ≠ i)
    (hX : F.X (A.observed j) ≠ 0) (hY : F.Y (A.observed j) = 0) (hZ : F.Z (A.observed j) = 0)
    (hA : A.primary j ≠ 0) : F.Repeated p := by
  have hv : A.observed j = F.X (A.observed j) • c.first := by
    have he := expand_basis F.B (A.observed j)
    change _ = F.X (A.observed j) • F.B 0 + F.Y (A.observed j) • F.B 1 +
      F.Z (A.observed j) • F.B 2 at he
    rwa [hY,hZ,zero_smul,zero_smul,add_zero,add_zero,F.h0] at he
  have hG := F.aligned_label ho hd hD j hji hX hY hZ hA
  obtain ⟨z,hz,hzi,hzj,hall⟩ := F.fixed_trans hG _ hv
  obtain ⟨L,hL⟩ := F.repeated_slope hD j hji hZ hX hY hA
  refine ⟨j,L,z,hji,hZ,hX,hY,hA,F.off_p hD j hji hX,hz,hzi,hzj,hL,?_⟩
  intro q hq
  obtain ⟨t,ht,hh⟩ := hG q hq
  refine ⟨t,ht,hh,?_⟩
  have hg := hh.1.2.1
  obtain ⟨H,E,_,_,_,htj,hfj⟩ := hh.2.2
  obtain ⟨m,hm,he⟩ := hall t hh H htj
  obtain ⟨r,hr,hx⟩ := H.x_fixed A.x A.hx A.hW
  have h := matched H hg j _ hX hv hh.2.1 htj hfj
  have heq : A.side t - L t • c.last = A.across t := by
    rw [across,hL t (hg.2.2.1 i A.hi)]
  rw [heq]
  exact h.scale A.x z r m hr hm hx he

theorem dichotomy {a : Alg21 K} (ho : OffAnchor a p) (hd : d ∈ orbit a)
    (hD : R21.Joint.Dense (F.At p)) : F.Mixed ∨ (¬ F.Mixed ∧ F.Repeated p) := by
  by_cases hm : F.Mixed
  · exact Or.inl hm
  obtain ⟨j,hji,hz,hx,ha⟩ := F.extra hD
  have hy : F.Y (A.observed j) = 0 := by
    by_contra hn
    exact hm ⟨j,hji,hz,hx,hn,ha,F.off_p hD j hji hx⟩
  exact Or.inr ⟨hm,F.matched_repeat ho hd hD j hji hx hy hz ha⟩

#print axioms matched_repeat
#print axioms dichotomy
end Plane
end Axes
end R21.Solo
