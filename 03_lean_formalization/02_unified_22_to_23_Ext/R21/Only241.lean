import R21.TOffAnchor
import R21.EXFinal
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

theorem no_gap350 [IsAlgClosed K] (d : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (hp : p ≠ 0) (h : ∀ ξ, OpenAt p ξ → Gap350 d ξ) : False :=
  high_meets d p hp h (W.genericExclusion d)

theorem only_anchors [IsAlgClosed K] (a : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (hr : Remaining a p) : OffAnchor a p := by
  rcases split_final a p hr with ⟨d,_,hg⟩|ht
  · exact (no_gap350 d p hr.1 hg).elim
  exact off_anchor hr (fixed_open hr ht)

theorem only_241_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧ OffAnchor a p ∧
      ∀ ξ, OpenAt p ξ → ∀ d ∈ orbit a, profile d ξ = (2,4,1) ∧ Nonempty (PhysicalAtom d) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  have ht := only_anchors a p hp
  exact ⟨p,hp,ht,fun ξ hξ => (ht.1.1.1.1.1 ξ hξ).1.1⟩

#print axioms no_gap350
#print axioms only_anchors
#print axioms only_241_fields
#print axioms R21.W.genericExclusion
end R21.Route
