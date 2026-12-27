import R21.TPivot
import R21.TCancel
set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

def TripleCase (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  (∀ η, OpenAt p η → Joint241 a η ∧ ∀ d ∈ orbit a, Solid d η) ∧
    ∀ d ∈ orbit a, ∀ r : PhysicalAtom d.rotate,
      ∃ (i : Fin 21) (zero : Bool),
        let G := fun η => OpenAt p η ∧ PivotAt d r i zero η
        Dense G ∧ ((∃ x : ProfileCol K, x ≠ 0 ∧
          ∀ t, d.U i *ᵥ t ∈ Submodule.span K {x}) ∨
          (2 ≤ (d.U i).rank ∧ ∀ x : ProfileCol K, x ≠ 0 →
            Dense (fun η => G η ∧ d.U i *ᵥ η ∉ Submodule.span K {x})))

theorem split_final [IsAlgClosed K] (a : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (h : Remaining a p) :
    (∃ d ∈ orbit a, ∀ η, OpenAt p η → Gap350 d η) ∨ TripleCase a p := by
  rcases solid_or_gap a p h with hw|hj
  · exact Or.inl hw
  right
  refine ⟨hj,?_⟩
  intro d hd r
  have hc (η) (hη : OpenAt p η) : η ≠ 0 ∧ W72Generic d η ∧ Chart d η := by
    obtain ⟨hn,hu⟩ := h.2.1 η hη
    have hp := (hj η hη).1.1 d hd
    exact ⟨hn,(hu d hd).1.1.1,make_chart d η hn (hu d hd).2 (hu d hd).1 hp.1⟩
  obtain ⟨i,b,hb⟩ := dense_pivot r p h.1 hc
  exact ⟨i,b,hb,fixed_or_moving (d.U i) _ hb⟩

theorem final_two (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧
      ((∃ d ∈ orbit a, ∀ η, OpenAt p η → Gap350 d η) ∨ TripleCase a p) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  exact ⟨p,hp,split_final a p hp⟩

#print axioms split_final
#print axioms final_two
end R21.Joint
