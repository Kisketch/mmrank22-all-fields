import R21.HRayEnd
import R21.UnmixedFields
set_option autoImplicit false
set_option maxHeartbeats 820000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Joint R21.Solo
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

theorem no_unmixed [Infinite K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (h : Unmixed a p) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,F,_,hd,hn,hp⟩ := h
  exact F.no_repeated hd hn hp

theorem fixed_directions [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) : OffAnchor a p ∧ FixedDirections a p := by
  obtain ⟨ho,h⟩ := unmixed hr
  exact ⟨ho,h.resolve_left no_unmixed⟩

theorem fixed_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧ OffAnchor a p ∧
      FixedDirections a p := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  exact ⟨p,hp,fixed_directions hp⟩

#print axioms no_unmixed
#print axioms fixed_directions
#print axioms fixed_fields
end R21.Route
