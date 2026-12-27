import R21.CPointCost

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {D : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

def Defect (D : Submodule K (Mat K)) (v : Fin 3 → K) : Prop :=
  v ≠ 0 ∧ finrank K (evalOn D v).range = 2

def ShortRead (T : Submodule K (Mat K)) : Prop :=
  ∃ v : Fin 3 → K, v ≠ 0 ∧ finrank K (evalOn T v).range < 2

def FewPoints (D : Submodule K (Mat K)) : Prop :=
  ∀ a b c : Fin 3 → K, Defect D a → Defect D b → Defect D c →
    b ∈ K ∙ a ∨ c ∈ K ∙ a ∨ c ∈ K ∙ b

theorem defect_of_short {T : Submodule K (Mat K)} (hd : finrank K D = 5)
    (hr : AllReads D) (ht : finrank K T = 4) (hs : T ≤ D)
    (v : Fin 3 → K) (hv : v ≠ 0) (h : finrank K (evalOn T v).range < 2) :
    Defect D v ∧ vanishAt D v ≤ T := by
  have he := (hr v hv).1
  have h1 := eval_vanish_dim T v
  have h2 := eval_vanish_dim D v
  have hl : vanishAt T v ≤ vanishAt D v := by
    intro X hx
    obtain ⟨ha,hz⟩ := (vanish_iff _ _).mp hx
    exact (vanish_iff _ _).mpr ⟨hs ha,hz⟩
  have hu := Submodule.finrank_mono hl
  have eq := Submodule.eq_of_le_of_finrank_eq hl (by omega)
  refine ⟨⟨hv,by omega⟩,?_⟩
  rw [← eq]
  exact fun X hx => ((vanish_iff _ _).mp hx).1

theorem vanish_mono {x y : Fin 3 → K} (h : y ∈ K ∙ x) :
    vanishAt D x ≤ vanishAt D y := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  intro X hx
  obtain ⟨ha,hz⟩ := (vanish_iff _ _).mp hx
  exact (vanish_iff _ _).mpr ⟨ha,by rw [Matrix.mulVec_smul,hz,smul_zero]⟩

noncomputable def badSet (D : Submodule K (Mat K)) (U : Terms K) (J : Finset (Fin 21)) : Finset (Fin 21) := by
  classical
  exact J.filter fun i => ShortRead (cutSpace D (U i))

theorem bad_iff (i : Fin 21) :
    i ∈ badSet D U J ↔ i ∈ J ∧ ShortRead (cutSpace D (U i)) := by
  classical
  exact Finset.mem_filter

theorem SliceCover.bad_bound [IsAlgClosed K] (h : SliceCover U V W D J)
    (hd : finrank K D = 5) (hc : J.card = 13) (hr : AllReads D) (hf : FewPoints D) :
    (badSet D U J).card ≤ 4 := by
  classical
  let B := badSet D U J
  let S (v : Fin 3 → K) := B.filter fun i => vanishAt D v ≤ cutSpace D (U i)
  have hs (v) (hv : Defect D v) : (S v).card ≤ 2 := by
    have he := eval_vanish_dim D v
    rw [hv.2,hd] at he
    apply h.point_cost hc v (by omega) hv.2.ge
    · intro i hi
      exact ((bad_iff i).mp (Finset.mem_filter.mp hi).1).1
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
  have hw (i) (hi : i ∈ B) : ∃ v, Defect D v ∧
      ∀ u, v ∈ K ∙ u → i ∈ S u := by
    obtain ⟨hj,v,hv,hz⟩ := (bad_iff _).mp hi
    obtain ⟨he,hl⟩ := defect_of_short hd hr (h.cut_four hd hc i hj) inf_le_left v hv hz
    exact ⟨v,he,fun u hu => Finset.mem_filter.mpr ⟨hi,(vanish_mono hu).trans hl⟩⟩
  change B.card ≤ 4
  by_contra! hn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨a,ha,hA⟩ := hw i hi
  obtain ⟨j,hj,hja⟩ := Finset.exists_mem_notMem_of_card_lt_card ((hs a ha).trans_lt (by omega : 2 < B.card))
  obtain ⟨b,hb,hB⟩ := hw j hj
  have hba : b ∉ K ∙ a := fun he => hja (hB a he)
  have hsub : B ⊆ S a ∪ S b := by
    intro k hk
    obtain ⟨c,he,hc'⟩ := hw k hk
    exact Finset.mem_union.mpr (((hf a b c ha hb he).resolve_left hba).imp (hc' a) (hc' b))
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := hs a ha
  have h2 := hs b hb
  omega

theorem trans_cut (D : Submodule K (Mat K)) (A : Mat K) :
    transposeSpace (cutSpace D A) = cutSpace (transposeSpace D) Aᵀ := by
  ext X
  change Xᵀ ∈ cutSpace D A ↔ _
  have he := Matrix.trace_transpose_mul A Xᵀ
  rw [Matrix.transpose_transpose] at he
  rw [cut_mem,cut_mem,he]
  rfl

theorem SliceCover.too_many [IsAlgClosed K] (h : SliceCover U V W D J)
    (hd : finrank K D = 5) (hc : J.card = 13) (hr : AllReads D)
    (hf : FewPoints D) (ht : FewPoints (transposeSpace D)) : False := by
  classical
  let A := badSet D U J
  let B := badSet (transposeSpace D) (fun i => (U i)ᵀ) J
  have h1 : A.card ≤ 4 := h.bad_bound hd hc hr hf
  have hrt : AllReads (transposeSpace D) := by
    intro v hv
    rw [trans_twice]
    exact (hr v hv).symm
  have h2 : B.card ≤ 4 := h.dual.bad_bound ((trans_dim D).trans hd) hc hrt ht
  have h3 := h.few_good hd hc (J \ (A ∪ B)) Finset.sdiff_subset (by
    intro i hi v hv
    obtain ⟨hiJ,hm⟩ := Finset.mem_sdiff.mp hi
    rw [trans_cut]
    constructor
    · by_contra! hbad
      exact hm (Finset.mem_union.mpr (Or.inl ((bad_iff _).mpr ⟨hiJ,v,hv,hbad⟩)))
    · by_contra! hbad
      exact hm (Finset.mem_union.mpr (Or.inr ((bad_iff _).mpr ⟨hiJ,v,hv,hbad⟩))))
  have hs : J ⊆ (J \ (A ∪ B)) ∪ (A ∪ B) := by
    intro i hi
    by_cases hm : i ∈ A ∪ B
    · exact Finset.mem_union.mpr (Or.inr hm)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi,hm⟩))
  have h4 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h5 := Finset.card_union_le A B
  omega

end R21
