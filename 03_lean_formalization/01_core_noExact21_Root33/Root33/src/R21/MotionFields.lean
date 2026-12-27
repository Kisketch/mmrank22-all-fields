import R21.HDichotomy
import R21.GDMotion
import R21.GDReduce
import R21.GDLeading
set_option autoImplicit false
set_option maxHeartbeats 950000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Joint R21.Solo
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def DoubleMotion (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ d ∈ orbit a, ∃ (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21), 2 ≤ (d.U ξ).rank ∧
      ξ ∉ b.support ∧ ξ ∉ c.support ∧ ξ ∉ e.support ∧
      ∃ i ∈ c.support, ∃ j ∈ c.support, i ≠ j ∧
        R21.Joint.Dense (fun η => OpenAt p η ∧ GD.DoubleAt d c ξ i j η) ∧
        ∃ A : GD.Coords d c e ξ i j, Nonempty (GD.Coords.Chart A)

def SoloMotion (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ d ∈ orbit a, ∃ (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21), 2 ≤ (d.U ξ).rank ∧
      ξ ∉ b.support ∧ ξ ∉ c.support ∧ ξ ∉ e.support ∧ SoloCase d c ξ p ∧
      ∃ (i : Fin 21) (A : Axes d c e ξ i) (F : Axes.Plane A), A.Projection p ∧
        R21.Joint.Dense (F.At p) ∧ F.Split ∧ (F.Mixed ∨ (¬ F.Mixed ∧ F.Repeated p))

theorem motion [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) :
    DoubleMotion a p ∨ SoloMotion a p ∨ FixedDirections a p := by
  rcases projection_split hr ho with hD|hS|hf
  · obtain ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,i,hi,j,hj,hne,h⟩ := hD
    obtain ⟨A⟩ := GD.coordinates hr hd c e hi hj hne hξ h
    obtain ⟨x,Z,hx,h1,h2,h3,h4⟩ := A.axes
    exact Or.inl ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,i,hi,j,hj,hne,h,A,⟨⟨x,Z,hx,h1,h2,h3,h4⟩⟩⟩
  · obtain ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,hs,i,A,F,hp,hD,hF⟩ := split_solo hS
    exact Or.inr (Or.inl ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,hs,i,A,F,hp,hD,hF,F.dichotomy ho hd hD⟩)
  exact Or.inr (Or.inr hf)

theorem motion_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧ OffAnchor a p ∧
      (DoubleMotion a p ∨ SoloMotion a p ∨ FixedDirections a p) := by
  obtain ⟨p,hp,ho,_⟩ := only_241_fields K U V W h
  exact ⟨p,hp,ho,motion hp ho⟩

#print axioms motion
#print axioms motion_fields
end R21.Route
