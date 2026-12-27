import R21.D0Directions

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem active_nonzero (cap : EveryY K I) (holes : p.activeYᶜ.ncard = 4)
    (i : p.J) (hi : i ∈ p.activeY) : d.W i.val ≠ 0 := by
  classical
  intro hw
  let a : Coefficients K (Fin 3) (Fin 3) (Fin 3) I := ⟨d.U, Function.update d.V i.val 0, d.W⟩
  have he : a.IsExact := by
    intro A B
    rw [d.exact_formula]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = i.val
    · subst k; simp [a, hw]
    · simp [a, Function.update_of_ne hk]
  let d' : Alg K I := ⟨a, he⟩
  have hh : (insert i p.activeYᶜ).ncard ≤ 4 := by
    apply p.Yslots cap d'
    · intro k hk v
      change trace ((Function.update d.V i.val 0) k.val * vecMulVec v p.r) = 0
      rcases Set.mem_insert_iff.mp hk with rfl | hn
      · simp
      · have hki : k.val ≠ i.val := fun h => hn ((Subtype.ext h : k = i).symm ▸ hi)
        rw [Function.update_of_ne hki]
        exact Classical.byContradiction (fun h => hn ⟨v, h⟩)
    · intro k hk
      exact Function.update_of_ne (show k ≠ i.val from fun he' => i.property (Or.inl (he' ▸ hk))) _ _
  rw [Set.ncard_insert_of_notMem (by simpa using hi) (Set.toFinite _), holes] at hh
  omega

theorem group_count (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (a b : Vec K) (c : K) :
    (p.groupY a b c).ncard + (p.restY a b c).ncard = 11 := by
  classical
  have hcard := p.activeY.ncard_add_ncard_compl
  rw [holes, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hcard
  have hd : Disjoint (p.groupY a b c) (p.restY a b c) :=
    Set.disjoint_left.mpr fun _ hi hj => hj.2 hi.2
  have hu : p.groupY a b c ∪ p.restY a b c = p.activeY := by
    unfold groupY restY
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hu]
  omega

theorem group_two (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (dark2 : 2 ≤ p.dark.ncard) (h : p.faithful e) (cap : WPlanes d)
    (a : Vec K) (ha : p.sees a) (b : Vec K) (hb : p.directions a b) (c : K) :
    finrank K (p.image (p.groupY a b c)) ≤ 2 := by
  classical
  have hu := p.group_cap e len holes h a ha b c (p.dir_diff hb c)
  by_contra hn
  have hr := p.group_budget e len holes h a ha b c
  have hl := p.rest_small cap _ (p.dir_diff hb c) _ (p.avoids a ha b c) (by omega)
  have he := p.group_count len holes a b c
  have h1 := p.size_eq e len holes h a ha (p.groupY a b c) Set.inter_subset_left
  have h2 := p.motion_bound e holes (p.groupY a b c)
  have h3 := p.pure_bound e len holes (p.groupY a b c)
  omega

theorem group_size (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (dark2 : 2 ≤ p.dark.ncard) (h : p.faithful e) (cap : WPlanes d) (allY : EveryY K I)
    (a : Vec K) (ha : p.sees a) (b : Vec K) (hb : p.directions a b) (c : K) :
    let s := p.groupY a b c
    2 * s.ncard ≤ 3 * finrank K (p.image s) ∨
      (s.ncard = 4 ∧ finrank K (p.image s) = 2 ∧ finrank K (p.motion e s).ker = 1) := by
  classical
  intro s
  have hu : finrank K (p.image s) ≤ 2 := p.group_two e len holes dark2 h cap a ha b hb c
  by_cases hz : finrank K (p.image s) = 0
  · left
    have hs : s = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      have hm := p.memImage s i hi
      rw [Submodule.finrank_eq_zero.mp hz] at hm
      exact p.active_nonzero allY holes i hi.1 hm
    rw [hs, Set.ncard_empty]
    omega
  by_cases hr : finrank K (p.image s) ≤ 1
  · have hc : s.ncard ≤ 1 := p.group_pair len holes allY a ha b hb c hr
    left
    omega
  have hs : s ⊆ p.activeY := Set.inter_subset_left
  have h1 := p.size_eq e len holes h a ha s hs
  have h2 := p.motion_one e len holes h a ha cap s hs (by omega)
  have h3 := p.pure_bound e len holes s
  omega

end Kernel21.D0.Pair