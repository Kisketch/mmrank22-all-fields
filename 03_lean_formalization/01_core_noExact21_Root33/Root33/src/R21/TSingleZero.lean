import R21.TDoubleZero
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

def SingleZero (c : PhysicalAtom d.rotate) (i j k : Fin 21) (η : ProfileCol K) : Prop :=
  c.support = {i,j,k} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ u J a y h f, StableInput d η u J a y h f ∧ h ⬝ᵥ c.first = 0 ∧
    d.U i *ᵥ η ≠ 0 ∧ d.U i *ᵥ η ∈ Submodule.span K {y} ∧
    d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧
    (∃ t : K, t ≠ 0 ∧ d.W i = vecMulVec (t • (J.val *ᵥ a)) c.last) ∧
    (∀ l ∈ c.support, l ≠ i → d.V l *ᵥ (J.val *ᵥ a) = 0) ∧
    a ⬝ᵥ (d.U j *ᵥ η) ≠ 0 ∧ a ⬝ᵥ (d.U k *ᵥ η) = 0

theorem single_or_double (c : PhysicalAtom d.rotate) (i k : Fin 21)
    (hk : k ∈ c.support) (hne : k ≠ i) (hcommon : ∀ b : PhysicalAtom d, k ∈ b.support)
    (η : ProfileCol K) (hn : η ≠ 0) (hg : W72Generic d η) (hp : PivotAt d c i true η) :
    DoubleZero c i η ∨ ∃ j, SingleZero c i j k η := by
  obtain ⟨u,J,a,y,h,f,hs,hui,hiy,hc⟩ := hp
  simp only [if_true] at hc
  obtain ⟨h0,hi,hv,hw,hu⟩ := hc
  have hall (l) (hl : l ∈ c.support) (hli : l ≠ i) : d.V l *ᵥ (J.val *ᵥ a) = 0 := by
    by_contra hh
    exact hli (hu l hl hh)
  by_cases hz : ∀ j ∈ c.support, j ≠ i → a ⬝ᵥ (d.U j *ᵥ η) = 0
  · exact Or.inl ⟨hn,hg,u,J,a,y,h,f,hs,h0,hui,hiy,hall,hz⟩
  push Not at hz
  obtain ⟨j,hj,hji,hj0⟩ := hz
  have hk0 : a ⬝ᵥ (d.U k *ᵥ η) = 0 := by
    obtain ⟨_,b,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := hs
    obtain ⟨q,hq⟩ := b.U_mem (hcommon b)
    change vecMulVec b.first q = d.U k at hq
    rw [← hq,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hb,smul_zero]
  have hjk : j ≠ k := fun he => hj0 (he.symm ▸ hk0)
  refine Or.inr ⟨j,?_,hji.symm,hne.symm,hjk,u,J,a,y,h,f,hs,h0,hui,hiy,hv,hw,hall,hj0,hk0⟩
  symm
  apply Set.eq_of_subset_of_ncard_le (show ({i,j,k} : Set (Fin 21)) ⊆ c.support from by
    intro l hl
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl
    rcases hl with rfl|rfl|rfl <;> assumption)
  rw [show c.support.ncard = 3 from c.card_support,Set.ncard_insert_of_notMem
    (by simp [hji.symm,hne.symm]) (Set.toFinite _),Set.ncard_pair hjk]

#print axioms single_or_double
end R21.Pole
