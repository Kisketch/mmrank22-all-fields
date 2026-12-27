import R21.GMixedRays
set_option autoImplicit false
open MMRank Module Matrix
open scoped Classical BigOperators
namespace D4R21

variable {K J : Type*} [Field K] [Fintype J]

theorem ratio_zero_reverse
    (V : J → Matrix (Fin 3) (Fin 3) K) (a b l : J → K)
    (hrel : ∀ c : J → K, (∑ i, c i • V i) = 0 ↔ ∃ k : K, k • l = c)
    (h : (∑ i, (l i * (a i / b i)) • V i) = 0) :
    (∑ i, (l i * (b i / a i)) • V i) = 0 := by
  obtain ⟨k,hk⟩ := (hrel (fun i => l i * (a i / b i))).mp h
  apply (hrel (fun i => l i * (b i / a i))).mpr
  refine ⟨k⁻¹,?_⟩
  funext i
  change k⁻¹ * l i = l i * (b i / a i)
  by_cases hl : l i = 0
  · simp [hl]
  have hki := congrFun hk i
  change k * l i = l i * (a i / b i) at hki
  rw [mul_comm k] at hki
  rw [mul_left_cancel₀ hl hki, inv_div, mul_comm]

theorem ratio_mem_span (V : J → Matrix (Fin 3) (Fin 3) K) (a b l : J → K)
    (M : Set J) (hm : ∀ i, l i ≠ 0 → i ∈ M) :
    (∑ i, (l i * (a i / b i)) • V i) ∈ Submodule.span K (V '' M) := by
  apply Submodule.sum_mem
  intro i _
  by_cases hi : l i = 0
  · simp [hi]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hm i hi,rfl⟩)

theorem relation_support_rank (V : J → Matrix (Fin 3) (Fin 3) K) (l : J → K)
    (M : Set J) (hm : ∀ i, l i ≠ 0 ↔ i ∈ M) (hne : M.Nonempty)
    (hz : (∑ i, l i • V i) = 0) :
    finrank K (Submodule.span K (V '' M)) ≤ M.ncard - 1 := by
  obtain ⟨j,hj⟩ := hne
  let S := Submodule.span K (V '' (M \ {j}))
  have hs : ∑ i ∈ Finset.univ.erase j, l i • V i ∈ S := by
    apply S.sum_mem
    intro i hi
    by_cases hl : l i = 0
    · simp [hl]
    exact S.smul_mem _ (Submodule.subset_span
      ⟨i,⟨(hm i).mp hl,(Finset.mem_erase.mp hi).1⟩,rfl⟩)
  have hv : V j ∈ S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hz
    have hscaled : l j • V j ∈ S := by
      rw [eq_neg_of_add_eq_zero_left hz]
      exact S.neg_mem hs
    simpa only [inv_smul_smul₀ ((hm j).mpr hj)] using S.smul_mem (l j)⁻¹ hscaled
  have hle : Submodule.span K (V '' M) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases hij : i = j
    · subst i; exact hv
    exact Submodule.subset_span ⟨i,⟨hi,hij⟩,rfl⟩
  have hbound := finrank_span_le_card (R := K) (V '' (M \ {j}))
  simp only [Set.toFinset_card, Set.fintypeCard_eq_ncard] at hbound
  have hcard := Set.ncard_image_le (f := V) (Set.toFinite (M \ {j}))
  rw [Set.ncard_diff_singleton_of_mem hj] at hcard
  exact (Submodule.finrank_mono hle).trans (hbound.trans hcard)

#print axioms ratio_zero_reverse
#print axioms ratio_mem_span
#print axioms relation_support_rank
end D4R21
