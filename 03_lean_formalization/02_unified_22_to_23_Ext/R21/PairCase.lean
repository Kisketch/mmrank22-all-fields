import R21.Refined
import R21.WReal
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def PairCase (d : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  (∀ ξ, OpenAt p ξ → Gap350 d ξ) ∧
    ∃ (η : ProfileCol K) (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore),
      let e := d.rescale u
      OpenAt p η ∧ c.F = coordinateHyperplane η ∧ W.Five e η ∧
      W.NoRankTwo e η ∧ W.UniqueWord e η ∧
      ((∃ f : W.Frame e η, finrank K f.S₁ = finrank K f.S + 1 ∧
        finrank K f.S₂ = finrank K f.S + 2 ∧ finrank K f.K₁ = 2) ∨ Nonempty (W.Exceptional e η))

theorem pair_case [IsAlgClosed K] (d : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (h : GrowthCase d p) : PairCase d p := by
  obtain ⟨hg,η,u,c,ho,hf,h5,hn,hu,hx⟩ := h
  refine ⟨hg,η,u,c,ho,hf,h5,hn,hu,?_⟩
  rcases hx with ⟨f,h1,h2⟩|he
  · exact Or.inl ⟨f,h1,h2,f.rank_two_only⟩
  exact Or.inr he

#print axioms pair_case
#print axioms R21.W.Frame.rank_two_only
end R21.Route
