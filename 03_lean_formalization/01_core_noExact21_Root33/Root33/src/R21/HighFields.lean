import R21.TPoleFamily
import R21.WFrameEnd
set_option autoImplicit false
set_option maxHeartbeats 840000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint R21.Pole
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def HighCase (d : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  (∀ ξ, OpenAt p ξ → Gap350 d ξ) ∧
  ∃ (η : ProfileCol K) (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore),
    let e := d.rescale u
    OpenAt p η ∧ c.F = coordinateHyperplane η ∧ W.Five e η ∧
    W.NoRankTwo e η ∧ W.UniqueWord e η ∧ Nonempty (W.Exceptional e η) ∧
    (∃ w ∈ W.D e η, IsPointWord (W.M e η) w) ∧ ¬ W.PureOn e η

theorem high_case [IsAlgClosed K] (d : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (h : GrowthCase d p) : HighCase d p := by
  obtain ⟨hg,η,u,c,ho,hf,h5,hn,hu,hx⟩ := h
  rcases hx with ⟨f,_⟩|he
  · exact (f.impossible (W.bounds _)).elim
  obtain ⟨E⟩ := he
  exact ⟨hg,η,u,c,ho,hf,h5,hn,hu,⟨E⟩,⟨E.point,E.hp,E.word⟩,E.bad⟩

def FixedOrOpen (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  PlaneCase a p ∧ ∀ d ∈ orbit a, ∀ c : PhysicalAtom d.rotate,
    ∃ i z, R21.Joint.Dense (fun ξ => OpenAt p ξ ∧ PivotAt d c i z ξ) ∧
      ((d.U i).rank ≤ 1 ∨ (2 ≤ (d.U i).rank ∧ z = false))

theorem family_or_fixed {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (h : PlaneCase a p) :
    (∃ d ∈ orbit a, Nonempty (Family d)) ∨ FixedOrOpen a p := by
  by_cases hf : ∃ d ∈ orbit a, Nonempty (Family d)
  · exact Or.inl hf
  right
  refine ⟨h,?_⟩
  intro d hd c
  obtain ⟨i,z,hh,_⟩ := h.1.2 d hd c
  obtain ⟨η,_,hp,_⟩ := hh 1 one_ne_zero
  obtain ⟨e⟩ := ((h.1.1.1 η hp).1.1 _ (cycle_mem (cycle_mem hd))).2
  obtain ⟨i',z',hh',hs⟩ := h.2 d hd c e
  refine ⟨i',z',hh',?_⟩
  rcases hs with hl|⟨hi,hz|⟨j,k,hk,hD⟩⟩
  · exact Or.inl hl
  · exact Or.inr ⟨hi,hz⟩
  exact (hf ⟨d,hd,family_of_moving hr h hd c e i' j k hk hD⟩).elim

theorem high_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧
      ((∃ d ∈ orbit a, HighCase d p) ∨ (∃ d ∈ orbit a, Nonempty (Family d)) ∨ FixedOrOpen a p) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  refine ⟨p,hp,?_⟩
  rcases refined_split a p hp with ⟨d,hd,hW⟩|hT
  · exact Or.inl ⟨d,hd,high_case d p hW⟩
  exact Or.inr (family_or_fixed hp (plane_case hp hT))

#print axioms high_case
#print axioms family_or_fixed
#print axioms high_fields
end R21.Route
