import R21.CGroup

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {D : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

theorem class_erase (V : Terms K) (J : Finset (Fin 21)) (i j : Fin 21) :
    classAt V (J.erase i) j = (classAt V J j).erase i := by
  ext k
  simp only [class_iff,Finset.mem_erase,and_assoc]

theorem deletion_same (i j : Fin 21) (hi : i ∈ J) (hj : j ∈ J)
    (hu : GroupsOfThree V (J.erase i)) (hv : GroupsOfThree V (J.erase j)) :
    imageSpace (V i) = imageSpace (V j) := by
  classical
  by_contra hn
  have hne : j ≠ i := fun he => hn (by rw [he])
  have hm : j ∈ classAt V J j := (class_iff _ _).mpr ⟨hj,rfl⟩
  have hno : i ∉ classAt V J j := fun hh => hn ((class_iff _ _).mp hh).2
  have h3 := hu j (Finset.mem_erase.mpr ⟨hne,hj⟩)
  rw [class_erase,Finset.erase_eq_of_notMem hno] at h3
  have hp : 0 < ((classAt V J j).erase j).card := by rw [Finset.card_erase_of_mem hm,h3]; decide
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hp
  obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
  obtain ⟨hkJ,hke⟩ := (class_iff _ _).mp hk'
  have h4 := hv k (Finset.mem_erase.mpr ⟨hkj,hkJ⟩)
  have eq : classAt V J k = classAt V J j := by
    ext l
    rw [class_iff,class_iff,hke]
  rw [class_erase,eq,Finset.card_erase_of_mem hm,h3] at h4
  omega

theorem at_most_four_deletions (G : Finset (Fin 21)) (hs : G ⊆ J)
    (hv : ∀ i ∈ G, GroupsOfThree V (J.erase i)) : G.card ≤ 4 := by
  by_cases hn : G.Nonempty
  · obtain ⟨i,hi⟩ := hn
    by_cases hm : (G.erase i).Nonempty
    · obtain ⟨j,hj⟩ := hm
      have he := (Finset.mem_erase.mp hj).2
      have hsub : G.erase i ⊆ classAt V (J.erase i) j := by
        intro k hk
        obtain ⟨hki,hkg⟩ := Finset.mem_erase.mp hk
        exact (class_iff _ _).mpr ⟨Finset.mem_erase.mpr ⟨hki,hs hkg⟩,
          deletion_same k j (hs hkg) (hs he) (hv k hkg) (hv j he)⟩
      have hu := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hi,hv i hi j
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,hs he⟩)] at hu
      omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp hm
      have hd := Finset.card_erase_of_mem hi
      rw [he,Finset.card_empty] at hd
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty];decide

def cutSpace (D : Submodule K (Mat K)) (A : Mat K) : Submodule K (Mat K) :=
  D ⊓ (slicePair A).ker

theorem cut_mem (A X : Mat K) :
    X ∈ cutSpace D A ↔ X ∈ D ∧ trace (A * X) = 0 := by
  change X ∈ D ∧ trace (X * A) = 0 ↔ _
  rw [trace_mul_comm X]

theorem SliceCover.erase_cover (h : SliceCover U V W D J) (i : Fin 21) :
    SliceCover U V W (cutSpace D (U i)) (J.erase i) := by
  intro X hx B
  obtain ⟨hm,hz⟩ := (cut_mem _ _).mp hx
  rw [h X hm B]
  symm
  apply Finset.sum_subset (Finset.erase_subset _ _)
  intro j hj hn
  have he : j = i := by
    by_contra hne
    exact hn (Finset.mem_erase.mpr ⟨hne,hj⟩)
  subst j
  rw [hz,zero_mul,zero_smul]

theorem SliceCover.cut_four [IsAlgClosed K] (h : SliceCover U V W D J)
    (hd : finrank K D = 5) (hc : J.card = 13) (i : Fin 21) (hi : i ∈ J) :
    finrank K (cutSpace D (U i)) = 4 := by
  obtain ⟨F,hf,hl,hz,_⟩ := h.cut i
  have hs : F ≤ cutSpace D (U i) := fun X hx => (cut_mem _ _).mpr ⟨hf hx,hz X hx⟩
  have hu := Submodule.finrank_mono hs
  have hlt : cutSpace D (U i) < D := lt_of_le_of_ne inf_le_left (by
    intro he
    have hh := h.erase_cover i
    rw [he] at hh
    have hb := hh.five_min hd
    rw [Finset.card_erase_of_mem hi,hc] at hb
    omega)
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  omega

theorem SliceCover.few_good [IsAlgClosed K] (h : SliceCover U V W D J)
    (hd : finrank K D = 5) (hc : J.card = 13) (G : Finset (Fin 21)) (hs : G ⊆ J)
    (hg : ∀ i ∈ G, AllReads (cutSpace D (U i))) : G.card ≤ 4 := by
  apply at_most_four_deletions (V := V) G hs
  intro i hi
  exact (h.erase_cover i).groups (by rw [Finset.card_erase_of_mem (hs hi),hc])
    (h.cut_four hd hc i (hs hi)) (hg i hi)

end R21
