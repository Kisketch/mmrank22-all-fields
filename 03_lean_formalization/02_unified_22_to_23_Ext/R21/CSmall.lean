import R21.CCapacity

set_option autoImplicit false
open Matrix Module
open scoped BigOperators
universe u
namespace R21

theorem Exact21.span_U {K : Type u} [Field K] {U V W : Terms K}
    (h : Exact21 U V W) : Submodule.span K (Set.range U) = ⊤ := by
  apply top_unique
  intro A _
  have he := h.cyclic 1 A
  rw [mul_one] at he
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

def SmallCapacity {K : Type u} [Field K] (U : Terms K) : Prop :=
  ∀ E : Submodule K (Mat K), finrank K E ≤ 4 →
    ∀ I : Finset (Fin 21), (∀ i ∈ I, U i ∈ E) → I.card ≤ finrank K E + 3

theorem Exact21.smallCapacity {K : Type u} [Field K] {U V W : Terms K}
    (h : Exact21 U V W) : SmallCapacity U := by
  classical
  intro E hd I hi
  suffices ∀ m, finrank K E + m = 4 → I.card + m ≤ 7 by
    have := this (4 - finrank K E) (by omega)
    omega
  intro m
  clear hd
  induction m generalizing E I with
  | zero =>
    intro he
    exact h.four_space_seven E (by omega) I hi
  | succ m ih =>
    intro he
    have hex : ∃ j, U j ∉ E := by
      by_contra! hn
      have hs : Submodule.span K (Set.range U) ≤ E := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact hn j
      rw [h.span_U] at hs
      rw [top_unique hs,finrank_top,show finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at he
      omega
    obtain ⟨j,hj⟩ := hex
    have hne : j ∉ I := fun hm => hj (hi j hm)
    have hz : U j ≠ 0 := by intro hh; rw [hh] at hj; exact hj E.zero_mem
    let F := E ⊔ K ∙ U j
    have hm : U j ∈ F := (show (K ∙ U j) ≤ F from le_sup_right) (Submodule.mem_span_singleton_self _)
    have hlt : E < F := lt_of_le_of_ne le_sup_left (by intro hh;exact hj (hh.symm ▸ hm))
    have hh := Submodule.finrank_lt_finrank_of_lt hlt
    have ha := Submodule.finrank_sup_add_finrank_inf_eq E (K ∙ U j)
    rw [finrank_span_singleton hz] at ha
    change finrank K F + _ = _ at ha
    have hi' : ∀ i ∈ insert j I, U i ∈ F := by
      intro i hii
      rcases Finset.mem_insert.mp hii with rfl|hii
      · exact hm
      · exact hlt.le (hi i hii)
    have hb := ih F (insert j I) hi' (by omega)
    rw [Finset.card_insert_of_notMem hne] at hb
    omega

theorem Exact21.sixSmall {K : Type u} [Field K] {U V W : Terms K}
    (h : Exact21 U V W) :
    SmallCapacity U ∧ SmallCapacity V ∧ SmallCapacity W ∧
    SmallCapacity (fun i => (U i)ᵀ) ∧ SmallCapacity (fun i => (V i)ᵀ) ∧ SmallCapacity (fun i => (W i)ᵀ) :=
  ⟨h.smallCapacity,h.cyclic.smallCapacity,h.cyclic.cyclic.smallCapacity,
    h.reflect.cyclic.smallCapacity,h.reflect.smallCapacity,h.reflect.cyclic.cyclic.smallCapacity⟩

theorem no_capacity_counterexample (K : Type u) [Field K] :
    ¬ ∃ (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
        (E : Submodule K (Matrix (Fin 3) (Fin 3) K)) (I : Finset (Fin 21)),
      (∀ A B : Matrix (Fin 3) (Fin 3) K,
        B * A = ∑ i : Fin 21, (trace (U i * A) * trace (V i * B)) • W i) ∧
      finrank K E ≤ 4 ∧ finrank K E + 3 < I.card ∧
      ((∀ i ∈ I, U i ∈ E) ∨ (∀ i ∈ I, V i ∈ E) ∨ (∀ i ∈ I, W i ∈ E)) := by
  rintro ⟨U,V,W,E,I,h,hd,hl,hI⟩
  have he : Exact21 U V W := h
  rcases hI with hu|hv|hw
  · exact hl.not_ge (he.smallCapacity E hd I hu)
  · exact hl.not_ge (he.cyclic.smallCapacity E hd I hv)
  · exact hl.not_ge (he.cyclic.cyclic.smallCapacity E hd I hw)

end R21
