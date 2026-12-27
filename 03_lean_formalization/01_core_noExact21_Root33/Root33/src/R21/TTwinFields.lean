import R21.TTwinPoles
import R21.TLinearRatio
import R21.HighFields
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} (S : Samples b)


structure Inactive (S : Samples b) where
  Q : Form K
  L : Form K
  hQ : S.IsPole Q
  hL : S.IsPole L
  ne : Q ≠ L
  hq : Q (d.V b.r *ᵥ b.x) = 0
  hl : L (d.V b.r *ᵥ b.x) ≠ 0
  zero : b.row b.r = 0
  all : ∀ D, S.IsPole D → D = Q ∨ D = L

theorem inactive [Infinite K] (b : Family d) : ∃ S : Samples b, Nonempty (Inactive S) := by
  obtain ⟨S⟩ := exists_data b
  obtain ⟨Q,L,hQ,hL,hne,hq,hl,h0,hall⟩ := S.two_classes
  exact ⟨S,⟨⟨Q,L,hQ,hL,hne,hq,hl,h0,hall⟩⟩⟩

end Samples
end R21.Pole
open R21.Pole R21.Pure
namespace R21.Route

theorem twin_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧
      ((∃ d ∈ orbit a, HighCase d p) ∨
        (∃ d ∈ orbit a, ∃ (b : Family d) (S : Samples b), Nonempty (Samples.Inactive S)) ∨
        FixedOrOpen a p) := by
  obtain ⟨p,hp,hh⟩ := high_fields K U V W h
  refine ⟨p,hp,?_⟩
  rcases hh with hw|⟨d,hd,hf⟩|ht
  · exact Or.inl hw
  · obtain ⟨b⟩ := hf
    exact Or.inr (Or.inl ⟨d,hd,b,Samples.inactive b⟩)
  exact Or.inr (Or.inr ht)

#print axioms twin_fields
end R21.Route
