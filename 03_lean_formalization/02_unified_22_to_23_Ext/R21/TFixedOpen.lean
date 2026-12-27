import R21.TPoleClose
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

theorem fixed_open [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (h : TripleCase a p) : FixedOrOpen a p := by
  have h' : AnchorCase a p := ⟨h,fun _ hd c => Pole.reduce_pivot hr h hd c⟩
  rcases family_or_fixed hr (plane_case hr h') with ⟨d,_,hf⟩|hf
  · obtain ⟨b⟩ := hf
    exact (Pole.Samples.no_family b).elim
  exact hf

theorem c331_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧
      ((∃ d ∈ orbit a, HighCase d p) ∨ FixedOrOpen a p) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  refine ⟨p,hp,?_⟩
  rcases refined_split a p hp with ⟨d,hd,hW⟩|hT
  · exact Or.inl ⟨d,hd,high_case d p hW⟩
  exact Or.inr (fixed_open hp hT.1)

#print axioms fixed_open
#print axioms c331_fields
end R21.Route
