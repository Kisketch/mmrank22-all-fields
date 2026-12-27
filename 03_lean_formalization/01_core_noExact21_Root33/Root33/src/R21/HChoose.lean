import R21.HSide
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
theorem third_index (G : Set (Fin 21)) (h : G.ncard = 3) (i k : Fin 21) :
    ∃ j ∈ G, j ≠ k ∧ j ≠ i := by
  by_contra! hh
  have hl : G ⊆ {k,i} := by
    intro j hj
    by_cases he : j = k
    · exact Or.inl he
    exact Or.inr (hh j hj he)
  have hle := Set.ncard_le_ncard hl (Set.toFinite _)
  rw [h] at hle
  by_cases he : k = i
  · rw [he,show ({i,i} : Set (Fin 21)) = {i} by simp,Set.ncard_singleton] at hle
    omega
  rw [Set.ncard_pair he] at hle
  omega

theorem axes_dense [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ : Fin 21) (hs : SoloCase d c ξ p) :
    ∃ (i : Fin 21) (A : Axes d c e ξ i), R21.Joint.Dense
      (fun η => (OpenAt p η ∧ Nonempty (Data d c e ξ i η)) ∧ A.Good η) := by
  obtain ⟨i,hi,h⟩ := dense_data hr hd c e ξ hs
  obtain ⟨θ,_,hp,_⟩ := h 1 one_ne_zero
  have hli : LinearIndependent K (fun i : e.support => d.V i.val) :=
    ((ho.1.1.1.1.1 θ hp).2 _ (cycle_mem (cycle_mem hd))).2 e
  obtain ⟨k,hk,he⟩ := adjacent c e
  obtain ⟨j,hj,hjk,hji⟩ := third_index c.support c.card_support i k
  obtain ⟨r,hr',hrk,_⟩ := third_index e.support e.card_support k k
  obtain ⟨t,ht,htk,htr⟩ := third_index e.support e.card_support r k
  obtain ⟨x,hx,hw⟩ := next_row c i hi
  obtain ⟨v,hv⟩ := e.exists_basis
  let R : e.support := ⟨r,hr'⟩
  let T : e.support := ⟨t,ht⟩
  let g : Fin 2 → e.support := ![R,T]
  have hin : Function.Injective g := by
    have hn : T ≠ R := fun h => htr (congrArg Subtype.val h)
    intro i j h'
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hn h'.symm).elim
    · exact (hn h').elim
    · rfl
  have hh : LinearIndependent K ![d.V r,d.V t] := by
    have h' := hli.comp g hin
    rw [show (fun i : e.support => d.V i.val) ∘ g = ![d.V r,d.V t] by
      funext i;fin_cases i <;> rfl] at h'
    exact h'
  let A : Axes d c e ξ i :=
    ⟨k,j,r,t,v R,v T,x,hk,he,hj,hi,hjk,hji,hr',ht,hrk,htk,htr.symm,hx,hw,
      hv R,hv T,hh,hs.2.2.1,hs.2.1⟩
  refine ⟨i,A,?_⟩
  intro q hq
  obtain ⟨t,ht,hp',hD,hG⟩ := A.good_dense h q hq
  exact ⟨t,ht,⟨hp',hD⟩,hG⟩

#print axioms third_index
#print axioms axes_dense
end R21.Solo
