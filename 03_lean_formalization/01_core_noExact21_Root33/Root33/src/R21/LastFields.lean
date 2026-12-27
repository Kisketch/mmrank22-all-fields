import R21.GDFinal
import R21.HCorrection
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Joint R21.Solo
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

theorem no_double_motion [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) (h : DoubleMotion a p) : False := by
  obtain ⟨d,hd,_,c,_,ξ,hξ,_,_,_,i,hi,j,hj,hne,hh,_⟩ := h
  exact GD.no_double hr ho hd c ξ i j hi hj hne hξ hh

theorem last_cases [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) : OffAnchor a p ∧ (SoloMotion a p ∨ FixedDirections a p) := by
  have ho := only_anchors a p hr
  exact ⟨ho,(motion hr ho).resolve_left (no_double_motion hr ho)⟩

theorem last_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧ OffAnchor a p ∧
      (SoloMotion a p ∨ FixedDirections a p) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  exact ⟨p,hp,last_cases hp⟩

#print axioms R21.GD.no_double
#print axioms no_double_motion
#print axioms last_cases
#print axioms last_fields
end R21.Route
