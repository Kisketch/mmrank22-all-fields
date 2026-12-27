import R21.TFixedOpen
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def NoHighOnOpen (d : Alg21 K) : Prop :=
  ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧
    ∀ η, MvPolynomial.eval η q ≠ 0 → ∀ u : Fin 21 → Kˣ,
      ¬ Nonempty (W.Exceptional (d.rescale u) η)

theorem high_meets [IsAlgClosed K] (d : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (hp : p ≠ 0) (hg : ∀ ξ, OpenAt p ξ → Gap350 d ξ) : ¬ NoHighOnOpen d := by
  rintro ⟨q,hq,h⟩
  have hg' (ξ) (hξ : OpenAt (p*q) ξ) : Gap350 d ξ := by
    unfold OpenAt at hξ
    rw [map_mul] at hξ
    exact hg ξ (left_ne_zero_of_mul hξ)
  have hw : GrowthCase d (p*q) := ⟨hg',gap_frame d (p*q) (mul_ne_zero hp hq) hg'⟩
  obtain ⟨_,η,u,_,ho,_,_,_,_,he,_⟩ := high_case d (p*q) hw
  unfold OpenAt at ho
  rw [map_mul] at ho
  exact h η (right_ne_zero_of_mul ho) u he

theorem open_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧
      ((∃ d ∈ orbit a, HighCase d p ∧ ¬ NoHighOnOpen d) ∨ FixedOrOpen a p) := by
  obtain ⟨p,hp,hh⟩ := c331_fields K U V W h
  refine ⟨p,hp,?_⟩
  rcases hh with ⟨d,hd,hg⟩|ht
  · exact Or.inl ⟨d,hd,hg,high_meets d p hp.1 hg.1⟩
  exact Or.inr ht

#print axioms high_meets
#print axioms open_fields
end R21.Route
