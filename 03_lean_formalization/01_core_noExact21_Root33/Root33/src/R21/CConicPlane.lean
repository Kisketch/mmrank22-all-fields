import R21.CConic

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}

def conicBasis (K : Type u) [Field K] : Fin 3 → Mat K :=
  ![Matrix.single 0 0 1, Matrix.single 1 1 1, Matrix.single 0 1 1 + Matrix.single 1 0 1]

def conicSpace (K : Type u) [Field K] : Submodule K (Mat K) :=
  Submodule.span K (Set.range (conicBasis K))

theorem conic_dim : finrank K (conicSpace K) = 3 := by
  have hi : LinearIndependent K (conicBasis K) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have e (r c : Fin 3) := congrArg (fun X : Mat K => X r c) ha
    fin_cases i
    · simpa [conicBasis, Matrix.single_apply,Matrix.sum_apply,Fin.sum_univ_succ] using e 0 0
    · simpa [conicBasis, Matrix.single_apply,Matrix.sum_apply,Fin.sum_univ_succ] using e 1 1
    · simpa [conicBasis, Matrix.single_apply,Matrix.sum_apply,Fin.sum_univ_succ] using e 0 1
  rw [conicSpace,finrank_span_eq_card hi,Fintype.card_fin]

theorem conic_kill (A : Mat K) (h : skewTop A) : conicSpace K ≤ (slicePair A).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change trace (conicBasis K i * A) = 0
  obtain ⟨ha,hb,hc⟩ := h
  fin_cases i <;> simp [conicBasis, Matrix.add_mul,trace_add,trace_single_mul,ha,hb,hc]

def changeCoeff (P Q : (Mat K)ˣ) : Mat K →ₗ[K] Mat K :=
  (mulRightLinearMap (Fin 3) K (P : Mat K)).comp (mulLeftLinearMap (Fin 3) K (Q : Mat K))

def HasConic (E : Submodule K (Mat K)) : Prop :=
  ∃ P Q : (Mat K)ˣ, conicSpace K ≤ E.map (changeCoeff P Q)

theorem conic_cut (E : Submodule K (Mat K)) (hd : finrank K E = 4)
    (P Q : (Mat K)ˣ) (hc : conicSpace K ≤ E.map (changeCoeff P Q)) :
    ∃ H, SkewCut H (pullSpace (sliceSpace E) P Q) := by
  classical
  let R := E.map (changeCoeff P Q)
  have hR : finrank K R ≤ 4 := (Submodule.finrank_map_le _ _).trans_eq hd
  have hx : ∃ H : Mat K, R ≤ conicSpace K ⊔ K ∙ H := by
    by_cases he : R ≤ conicSpace K
    · exact ⟨0,he.trans le_sup_left⟩
    obtain ⟨H,hH,hout⟩ := Set.not_subset.mp
      (show ¬ (R : Set (Mat K)) ⊆ conicSpace K from he)
    let S := conicSpace K ⊔ K ∙ H
    have hsub : S ≤ R := sup_le hc ((Submodule.span_singleton_le_iff_mem _ _).mpr hH)
    have hlt : conicSpace K < S := lt_of_le_of_ne le_sup_left (by
      intro heq
      have incl : (K ∙ H) ≤ S := le_sup_right
      exact hout (heq.symm ▸ incl (Submodule.mem_span_singleton_self H)))
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    rw [conic_dim] at h1
    have h2 := Submodule.finrank_mono hsub
    exact ⟨H,(Submodule.eq_of_le_of_finrank_eq hsub (by omega)).ge⟩
  obtain ⟨H,hh⟩ := hx
  refine ⟨H,?_⟩
  intro A ha hz
  have hker : R ≤ (slicePair A).ker :=
    hh.trans (sup_le (conic_kill A ha) ((Submodule.span_singleton_le_iff_mem _ _).mpr hz))
  change (P : Mat K) * A * (Q : Mat K) ∈ sliceSpace E
  apply (mem_sliceSpace E _).mpr
  intro C hC
  have h0 : trace (((Q : Mat K) * C * (P : Mat K)) * A) = 0 :=
    hker (Submodule.mem_map_of_mem hC)
  rw [← Matrix.mul_assoc C, trace_mul_comm _ (Q : Mat K)]
  simpa only [Matrix.mul_assoc] using h0

theorem Exact21.no_conic [IsAlgClosed K] (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hd : finrank K E = 4) (hm : HasConic E)
    (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 := by
  by_contra! hb
  obtain ⟨S,hS,h8⟩ := Finset.exists_subset_card_eq (show 8 ≤ I.card by omega)
  have he : ∀ i ∈ S, U i ∈ E := fun i hsi => hi i (hS hsi)
  have hs := (h.last_eight E hd S h8 he).2.2.2.2.1
  obtain ⟨P,Q,hc⟩ := hm
  obtain ⟨H,ht⟩ := conic_cut E hd P Q hc
  have hj : Sᶜ.card = 13 := by simp [Finset.card_compl,h8]
  exact ((h.cover_compl E S he).pull P Q).no_skew hj (hs.pull P Q) H ht

end R21
