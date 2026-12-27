import R21.GRatioSpace
set_option autoImplicit false
open Matrix MMRank Module
open scoped Classical BigOperators
namespace D4R21

theorem mixed_space_of_axes {K J : Type*} [Field K] [Fintype J]
    (V : J → Matrix (Fin 3) (Fin 3) K) (a b l : J → K)
    (M : Set J) (hm : ∀ i, l i ≠ 0 ↔ i ∈ M) (hne : M.Nonempty)
    (hz : (∑ i, l i • V i) = 0)
    (hrel : ∀ c : J → K, (∑ i, c i • V i) = 0 ↔ ∃ k : K, k • l = c) :
    let X := ∑ i, (l i * (a i / b i)) • V i
    let Y := ∑ i, (l i * (b i / a i)) • V i
    (X ≠ 0 ∨ Y ≠ 0) →
    (M.ncard = 2 ∨ (M.ncard = 3 ∧ LinearIndependent K ![X,Y])) →
    X ≠ 0 ∧ Y ≠ 0 ∧
    Submodule.span K (V '' M) = Submodule.span K {X,Y} ∧
    (M.ncard = 2 → Submodule.span K (V '' M) = Submodule.span K {X} ∧
      Submodule.span K (V '' M) = Submodule.span K {Y}) := by
  intro X Y hn hcase
  have hx : X ≠ 0 := by
    intro hx
    exact (hn.resolve_left (not_not.mpr hx)) (ratio_zero_reverse V a b l hrel hx)
  have hy : Y ≠ 0 := fun h => hx (ratio_zero_reverse V b a l hrel h)
  let S := Submodule.span K (V '' M)
  have hX : X ∈ S := ratio_mem_span V a b l M (fun i => (hm i).mp)
  have hY : Y ∈ S := ratio_mem_span V b a l M (fun i => (hm i).mp)
  have hle : Submodule.span K {X,Y} ≤ S :=
    Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hX,Set.singleton_subset_iff.mpr hY⟩)
  have hub : finrank K S ≤ M.ncard - 1 := relation_support_rank V l M hm hne hz
  have htwo (h2 : M.ncard = 2) : S = Submodule.span K {X} ∧ S = Submodule.span K {Y} := by
    have hf : finrank K S = 1 := by
      have hbot : S ≠ ⊥ := fun h => hx (by simpa [h] using hX)
      have hpos : finrank K S ≠ 0 := fun hz => hbot (Submodule.finrank_eq_zero.mp hz)
      omega
    exact ⟨eq_span_singleton_of_mem_of_finrank_eq_one hf hX hx,
      eq_span_singleton_of_mem_of_finrank_eq_one hf hY hy⟩
  refine ⟨hx,hy,?_,htwo⟩
  apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rcases hcase with h2|⟨h3,hli⟩
  · rw [(htwo h2).1]
    exact Submodule.finrank_mono (Submodule.span_mono (by simp))
  · have he : Set.range (![X,Y] : Fin 2 → Matrix (Fin 3) (Fin 3) K) = {X,Y} := by
      ext Z; simp [or_comm]
    rw [← he, finrank_span_eq_card hli,Fintype.card_fin]
    omega

#print axioms mixed_space_of_axes
end D4R21
