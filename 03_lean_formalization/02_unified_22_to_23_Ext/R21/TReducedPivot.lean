import R21.TSingleZero
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

def ReducedPivot (d : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (c : PhysicalAtom d.rotate) : Prop :=
  ∃ (i : Fin 21) (z : Bool),
    Dense (fun η => OpenAt p η ∧ PivotAt d c i z η) ∧
    ((d.U i).rank ≤ 1 ∨ (2 ≤ (d.U i).rank ∧ (z = false ∨
      ∃ j k, (∀ b : PhysicalAtom d, k ∈ b.support) ∧
        Dense (fun η => OpenAt p η ∧ SingleZero c i j k η))))

theorem reduce_pivot [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (h : Remaining a p) (ht : TripleCase a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) : ReducedPivot d p c := by
  obtain ⟨i,z,hh,_⟩ := ht.2 d hd c
  refine ⟨i,z,hh,?_⟩
  by_cases hr : (d.U i).rank ≤ 1
  · exact Or.inl hr
  refine Or.inr ⟨by omega,?_⟩
  cases z
  · exact Or.inl rfl
  right
  obtain ⟨η,_,hη,hp⟩ := hh 1 one_ne_zero
  have hj := (ht.1 η hη).1.1
  obtain ⟨b⟩ := (hj d hd).2
  obtain ⟨e⟩ := (hj _ (cycle_mem (cycle_mem hd))).2
  obtain ⟨k,hk,he⟩ := adjacent c e
  have hc (b' : PhysicalAtom d) : k ∈ b'.support := common b' c e hk he
  have hl : (d.U k).rank ≤ 1 := (b.ranks_eq_one (hc b)).1.le
  have hne : k ≠ i := by rintro rfl;exact hr hl
  have hi : i ∈ c.support := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hs⟩ := hp
    simp only [ite_true] at hs
    exact hs.2.1
  let F := fun j ξ => OpenAt p ξ ∧ SingleZero c i j k ξ
  have hs : Dense (fun ξ => DoubleZero c i ξ ∨ ∃ j, F j ξ) := by
    intro q hq
    obtain ⟨ξ,hq',hp',hx⟩ := hh q hq
    obtain ⟨hn,hg⟩ := h.2.1 ξ hp'
    refine ⟨ξ,hq',?_⟩
    rcases single_or_double c i k hk hne hc ξ hn (hg d hd).1.1.1 hx with hz|⟨j,hj⟩
    · exact Or.inl hz
    exact Or.inr ⟨j,hp',hj⟩
  rcases dense_or hs with hz|hf
  · exact (hr (double_zero_low c i k hi hk hne hl hz)).elim
  obtain ⟨j,hj'⟩ := dense_finite (P := F) hf
  exact ⟨j,k,hc,hj'⟩

#print axioms reduce_pivot
end R21.Pole
