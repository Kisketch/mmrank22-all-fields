import R21.D0Cases

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem small_dark_line (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (small : finrank K (p.image p.dark) ≤ 2) :
    ∃ a ∈ (p.projection e x y).range, a.1 ≠ 0 ∧ a.2 ≠ 0 ∧
      ((∀ b ∈ (p.projection e x y).range, b.1 ∈ K ∙ a.1) ∨
       (∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ a.2)) := by
  classical
  let M := (p.projection e x y).range
  obtain ⟨a, ha, ha1, ha2⟩ := p.mixed e len allY x y hx hy
  refine ⟨a, ha, ha1, ha2, ?_⟩
  by_contra! h
  obtain ⟨hleft, hright⟩ := h
  have hmr := p.projected_exact e len allY x y hx hy (Or.inr hd)
  have hn : ¬ finrank K (p.projection e x y).range ≤ 2 := by omega
  obtain ⟨b, hb1, hb2⟩ : ∃ b ∈ M, b.1 ∉ K ∙ a.1 ∧ b.2 ∉ K ∙ a.2 := by
    obtain ⟨u, hu, hu'⟩ := hleft
    obtain ⟨v, hv, hv'⟩ := hright
    by_cases h1 : u.2 ∈ K ∙ a.2
    · by_cases h2 : v.1 ∈ K ∙ a.1
      · refine ⟨u + v, M.add_mem hu hv, ?_, ?_⟩
        · intro h
          exact hu' (by simpa using (K ∙ a.1).sub_mem (show u.1 + v.1 ∈ K ∙ a.1 from h) h2)
        · intro h
          exact hv' (by simpa using (K ∙ a.2).sub_mem (show u.2 + v.2 ∈ K ∙ a.2 from h) h1)
      · exact ⟨v, hv, h2, hv'⟩
    · exact ⟨u, hu, hu', h1⟩
  let f := alternateMap a
  have hl : M.map f ≤ p.image p.dark := by
    rintro _ ⟨b, hb, rfl⟩
    exact p.alternating e x y hx hy a b ha hb
  have h1 := (Submodule.finrank_mono hl).trans small
  have h2 := Submodule.finrank_mono ((show M ⊓ f.ker ≤ f.ker from inf_le_right).trans
    (alternate_line a ha1 ha2))
  rw [finrank_span_singleton (show a ≠ 0 from fun h => ha1 (congrArg Prod.fst h))] at h2
  have ht := (f.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq M, Submodule.map_comap_subtype] at ht
  have heq : M.map f = p.image p.dark := by
    apply Submodule.eq_of_le_of_finrank_eq hl
    have hu := small
    change ¬ finrank K M ≤ 2 at hn
    have hf := Submodule.finrank_mono hl
    omega
  apply hn
  apply alt_reduce M a b ha1 ha2 hb2.1 hb2.2
  intro c hc
  rw [heq]
  exact p.alternating e x y hx hy b c hb1 hc

theorem triple_rank (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3) :
    finrank K (p.image p.dark) = 3 := by
  classical
  have hu := (p.image_le p.dark).trans hd.le
  rcases p.delta_three_dimensions e len allY x y hx hy hd with ⟨hm,_⟩ | ⟨hm,_⟩
  · have hz := p.dark_vanish e x y ((p.match_rank e len x y).2 hm)
    have h0 : p.rel p.dark = ⊥ := by
      apply eq_bot_iff.mpr
      intro z h
      obtain ⟨h1, h2⟩ := mem_coordinateSection.mp h
      change z = 0
      funext i
      by_cases hi : i ∈ p.dark
      · exact hz _ h1 i hi
      · exact h2 i hi
    have h : finrank K (p.image p.dark) + finrank K (p.rel p.dark) = p.dark.ncard := p.card_rel _
    rw [h0, finrank_bot, add_zero, hd] at h
    exact h
  · by_contra hn
    obtain ⟨a, _, _, _, h | h⟩ := p.small_dark_line e len allY x y hx hy hd (by omega)
    · obtain ⟨b, hb, hb'⟩ := p.first_free e len allY x y hx hm.ge a.1
      exact hb' (h b hb)
    · obtain ⟨b, hb, hb'⟩ := p.second_free e len allY x y hy hm.ge a.2
      exact hb' (h b hb)

theorem triple_relations (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3) :
    p.rel p.dark = ⊥ := by
  have h : finrank K (p.image p.dark) + finrank K (p.rel p.dark) = p.dark.ncard := p.card_rel _
  rw [p.triple_rank e len allY x y hx hy hd, hd] at h
  classical
  exact Submodule.finrank_eq_zero.mp (by omega)

end Kernel21.D0.Pair