import R21.HProjection
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Pure R21.Solo
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def ProjectedSolo (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ d ∈ orbit a, ∃ (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21), 2 ≤ (d.U ξ).rank ∧
      ξ ∉ b.support ∧ ξ ∉ c.support ∧ ξ ∉ e.support ∧ SoloCase d c ξ p ∧
      ∃ (i : Fin 21) (A : Axes d c e ξ i), A.Projection p

theorem projection_split [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) :
    MovingReads a p DoubleCase ∨ ProjectedSolo a p ∨ FixedDirections a p := by
  rcases reads_split hr ho with hD|hS|hf
  · exact Or.inl hD
  · obtain ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,hs⟩ := hS
    exact Or.inr (Or.inl ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,hs,Axes.from_solo hr ho hd c e ξ hs⟩)
  exact Or.inr (Or.inr hf)

theorem projection_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧ OffAnchor a p ∧
      (MovingReads a p DoubleCase ∨ ProjectedSolo a p ∨ FixedDirections a p) := by
  obtain ⟨p,hp,ho,_⟩ := only_241_fields K U V W h
  exact ⟨p,hp,ho,projection_split hp ho⟩

#print axioms projection_split
#print axioms projection_fields
end R21.Route
