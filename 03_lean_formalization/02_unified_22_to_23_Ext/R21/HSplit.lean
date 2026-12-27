import R21.HTransverse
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

def Split (F : Plane A) : Prop :=
  ∃ j : Fin 21, j ≠ i ∧ F.Z (A.observed j) = 0 ∧ F.X (A.observed j) ≠ 0 ∧
    A.primary j ≠ 0 ∧ A.primary j c.first = 0 ∧
    (F.Y (A.observed j) ≠ 0 ∨
      (F.Y (A.observed j) = 0 ∧ ∃ L : Form K, ∀ t, A.primary i t ≠ 0 → A.slope t = L t))

theorem split (hd : R21.Joint.Dense (F.At p)) : F.Split := by
  obtain ⟨j,hj,hz,hx,ha⟩ := F.extra hd
  refine ⟨j,hj,hz,hx,ha,F.off_p hd j hj hx,?_⟩
  by_cases hy : F.Y (A.observed j) = 0
  · exact Or.inr ⟨hy,F.repeated_slope hd j hj hz hx hy ha⟩
  exact Or.inl hy

end Plane
end Axes
end R21.Solo

namespace R21.Route
open R21.Solo

def SplitSolo {K : Type*} [Field K] (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ d ∈ orbit a, ∃ (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21), 2 ≤ (d.U ξ).rank ∧
      ξ ∉ b.support ∧ ξ ∉ c.support ∧ ξ ∉ e.support ∧ SoloCase d c ξ p ∧
      ∃ (i : Fin 21) (A : Axes d c e ξ i) (F : Axes.Plane A), A.Projection p ∧
        R21.Joint.Dense (F.At p) ∧ F.Split

theorem split_solo {K : Type*} [Field K] [Infinite K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (h : ProjectedSolo a p) : SplitSolo a p := by
  obtain ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,hs,i,A,hp⟩ := h
  obtain ⟨F,hF⟩ := Axes.Plane.realize hp
  exact ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,hs,i,A,F,hp,hF,F.split hF⟩

theorem split_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧ OffAnchor a p ∧
      (MovingReads a p DoubleCase ∨ SplitSolo a p ∨ FixedDirections a p) := by
  obtain ⟨p,hp,ho,h⟩ := projection_fields K U V W h
  exact ⟨p,hp,ho,h.imp_right (Or.imp_left split_solo)⟩

#print axioms R21.Solo.Axes.Plane.split
#print axioms split_solo
#print axioms split_fields
end R21.Route
