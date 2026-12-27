import R21.JoinW
import R21.TReducedPivot
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def GrowthCase (d : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  (∀ ξ, OpenAt p ξ → Gap350 d ξ) ∧
    ∃ (η : ProfileCol K) (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore),
      let e := d.rescale u
      OpenAt p η ∧ c.F = coordinateHyperplane η ∧ W.Five e η ∧
      W.NoRankTwo e η ∧ W.UniqueWord e η ∧
      ((∃ f : W.Frame e η, finrank K f.S₁ = finrank K f.S + 1 ∧
        finrank K f.S₂ = finrank K f.S + 2) ∨ Nonempty (W.Exceptional e η))

def AnchorCase (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  TripleCase a p ∧ ∀ d ∈ orbit a, ∀ c : PhysicalAtom d.rotate, Pole.ReducedPivot d p c

theorem refined_split [IsAlgClosed K] (a : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (h : Remaining a p) :
    (∃ d ∈ orbit a, GrowthCase d p) ∨ AnchorCase a p := by
  rcases split_final a p h with ⟨d,hd,hg⟩|ht
  · exact Or.inl ⟨d,hd,hg,gap_frame d p h.1 hg⟩
  exact Or.inr ⟨ht,fun _ hd c => Pole.reduce_pivot h ht hd c⟩

theorem refined_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧
      ((∃ d ∈ orbit a, GrowthCase d p) ∨ AnchorCase a p) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  exact ⟨p,hp,refined_split a p hp⟩

#print axioms refined_split
#print axioms refined_fields
end R21.Route
