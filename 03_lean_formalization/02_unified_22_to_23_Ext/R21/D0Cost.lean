import R21.D0Shape

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem parts (s : Set p.J) (hs : s ⊆ p.darkᶜ) :
    s.ncard = (p.both s).ncard + (p.onlyX s).ncard + (p.onlyY s).ncard := by
  classical
  have hd : Disjoint (p.both s) (p.onlyX s) := Set.disjoint_left.mpr fun _ h k => k.2.2 h.2.2
  have hd' : Disjoint (p.both s ∪ p.onlyX s) (p.onlyY s) := by
    rw [Set.disjoint_left]
    rintro _ (h | h) k <;> exact k.2.2 h.2.1
  have hu : p.both s ∪ p.onlyX s ∪ p.onlyY s = s := by
    ext i
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hi
      by_cases hx : i ∈ p.activeX
      · by_cases hy : i ∈ p.activeY
        · exact Or.inl (Or.inl ⟨hi, hx, hy⟩)
        · exact Or.inl (Or.inr ⟨hi, hx, hy⟩)
      · refine Or.inr ⟨hi, ?_, hx⟩
        by_contra hy
        exact hs hi ⟨fun x => Classical.byContradiction fun h => hx ⟨x, h⟩, hy⟩
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    ← Set.ncard_union_eq hd' (Set.toFinite _) (Set.toFinite _), hu]

theorem single_limits (len : Fintype.card I = 21) (allY : EveryY K I) (s : Set p.J) :
    (p.onlyX s).ncard + p.dark.ncard ≤ 4 ∧ (p.onlyY s).ncard + p.dark.ncard ≤ 4 := by
  classical
  constructor
  · have h : p.onlyX s ⊆ p.singleX := fun _ hi => hi.2
    have hm := Set.ncard_le_ncard h (Set.toFinite _)
    have hs := p.single_add
    have hl := p.holes_le_four allY
    omega
  · have hd : Disjoint (p.onlyY s) p.dark := Set.disjoint_left.mpr fun _ h k => k.2 h.2.1
    have h : p.onlyY s ∪ p.dark ⊆ p.activeXᶜ := by
      rintro _ (h | h)
      · exact h.2.2
      · rintro ⟨x, hx⟩
        exact hx (h.1 x)
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    have hm := Set.ncard_le_ncard h (Set.toFinite _)
    have hl := p.activeX_lower len allY
    have hc := p.activeX.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hc
    omega

theorem low_shape (s : Set p.J) (hs : p.stable s) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    (hl : finrank K (p.rel s) ≤ 2) :
    ((p.onlyX s).ncard = 0 ∧ (p.onlyY s).ncard = 0) ∨
    (finrank K (p.rel s) = 2 ∧ (p.both s).ncard = 0) ∨
    (1 ≤ finrank K (p.rel s) ∧ ((p.onlyX s).ncard = 0 ∨ (p.onlyY s).ncard = 0) ∧
      (p.both s).ncard ≤ finrank K (p.rel s) ∧
      (finrank K (p.rel s) ≤ 1 → (p.both s).ncard = 0)) := by
  classical
  by_cases hc : finrank K (p.rel s) ≤ 1 ∨ (p.both s).Nonempty
  · by_cases hX : (p.onlyX s).Nonempty
    · obtain ⟨h, h0, h1, h2⟩ := p.shapeX e s hs x y hx hy he hX hl hc
      exact Or.inr (Or.inr ⟨h, Or.inr (by rw [h0, Set.ncard_empty]), h1,
        fun ht => by rw [h2 ht, Set.ncard_empty]⟩)
    by_cases hY : (p.onlyY s).Nonempty
    · obtain ⟨h, h0, h1, h2⟩ := p.shapeY e s hs x y hx hy he hY hl hc
      exact Or.inr (Or.inr ⟨h, Or.inl (by rw [h0, Set.ncard_empty]), h1,
        fun ht => by rw [h2 ht, Set.ncard_empty]⟩)
    exact Or.inl ⟨by rw [Set.not_nonempty_iff_eq_empty.mp hX, Set.ncard_empty],
      by rw [Set.not_nonempty_iff_eq_empty.mp hY, Set.ncard_empty]⟩
  · rw [not_or] at hc
    exact Or.inr (Or.inl ⟨by omega, by rw [Set.not_nonempty_iff_eq_empty.mp hc.2, Set.ncard_empty]⟩)

theorem group_inequality (len : Fintype.card I = 21) (allY : EveryY K I)
    (s : Set p.J) (hs : p.stable s) (hs' : s ⊆ p.darkᶜ) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    (hr : finrank K (p.image s) + p.dark.ncard ≤ 5) :
    (p.dark.ncard = 2 → 2 * finrank K (p.image s) ≤ s.ncard) ∧
    (p.dark.ncard = 3 → 5 * finrank K (p.image s) ≤ 2 * s.ncard) := by
  classical
  have hcount := p.parts s hs'
  obtain ⟨hsx, hsy⟩ := p.single_limits len allY s
  have hcard : finrank K (p.image s) + finrank K (p.rel s) = s.ncard := p.card_rel s
  by_cases hl : finrank K (p.rel s) ≤ 2
  · have h := p.low_shape e s hs x y hx hy he hl
    have h2 := p.common_bound e s hs x y hx hy 2 hl
    have h1 := p.common_bound e s hs x y hx hy 1
    have h0 := p.common_bound e s hs x y hx hy 0
    change 2 * (p.both s).ncard ≤ 6 at h2
    change finrank K (p.rel s) ≤ 1 → 2 * (p.both s).ncard ≤ 2 at h1
    change finrank K (p.rel s) ≤ 0 → 2 * (p.both s).ncard ≤ 0 at h0
    omega
  · omega

end Kernel21.D0.Pair