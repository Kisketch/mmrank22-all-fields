import R21.D0Balance

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem fewer_common (len : Fintype.card I = 21) (allY : EveryY K I)
    (f : p.J → K) (c : K) (u : Vec K) (hu : u ∉ K ∙ p.a)
    (hs : ∀ i, p.readU p.q u i ≠ 0 → i ∈ p.outside f c)
    (hd : 1 ≤ p.dark.ncard) :
    (p.both (p.inside f c)).ncard < (p.both p.darkᶜ).ncard := by
  classical
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun _ h => ⟨h.1.1, h.2⟩, ?_⟩
  intro h
  have hi : p.DX u ⊆ Subtype.val '' p.onlyX p.darkᶜ := by
    intro i hi
    let j : p.J := ⟨i, hi.1⟩
    have hx : j ∈ p.activeX := ⟨u, hi.2⟩
    have hj := hs j hi.2
    refine ⟨j, ⟨hj.1, hx, ?_⟩, rfl⟩
    intro hy
    exact hj.2 (h ⟨hj.1, hx, hy⟩).1.2
  have ht := (p.count_DX len u hu).trans (Set.ncard_le_ncard hi (Set.toFinite _))
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at ht
  have h0 := (p.single_limits len allY p.darkᶜ).1
  omega

theorem one_exceptional (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 1) :
    ∃ s : Set p.J, p.stable s ∧ s ⊆ p.darkᶜ ∧ p.exceptional s := by
  classical
  obtain ⟨hm, _, hc, he⟩ := p.small_dark e len allY x y hx hy hd.le
  obtain ⟨u, v, f, hn, hf, hg, _, hp⟩ :=
    p.common_spectrum e len allY x y hx hy hd.ge (by omega) hm
  have hz := p.dark_vanish e x y he
  have hb := p.level_bound len allY x y u v f hy hd.ge hn hf hg hz hp
  have hstable (c : K) : p.stable (p.inside f c) := by
    intro w hw
    have h : coordinateProjection K (p.inside f c) w =
        coordinateProjection K {i | f i = c} w := by
      ext i
      by_cases hi : i ∈ p.dark
      · by_cases h' : f i = c <;> simp [inside, hi, hz w hw i hi, h']
      · by_cases h' : f i = c <;> simp [inside, hi, h']
    rw [h]
    exact hp c _ hw
  by_contra hno
  have hcost (c : K) : p.balance (p.inside f c) := by
    obtain ⟨hu, _, h1, _⟩ := p.ratio_words len allY hd.ge x y u v f hy hn hf hg c
    have hr := hb c
    have hlt := p.fewer_common len allY f c _ hu h1 hd.ge
    exact p.single_slice e len allY _ (hstable c) Set.inter_subset_left x y hx hy he hd
      (by omega) (by omega) (fun h => hno ⟨_, hstable c, Set.inter_subset_left, h⟩)
  have htot := p.all_balance f hcost _ (show p.saturated f p.darkᶜ from
    ⟨le_rfl, fun _ _ => Set.inter_subset_left⟩)
  have hcard := p.dark.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hcard
  have hr := p.nondark len hz
  have hp' := p.parts p.darkᶜ le_rfl
  obtain ⟨hX, hY⟩ := p.single_limits len allY p.darkᶜ
  unfold balance at htot
  omega

end Kernel21.D0.Pair