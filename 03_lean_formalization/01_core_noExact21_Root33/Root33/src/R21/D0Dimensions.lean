import R21.D0Wedge

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem projected_exact (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 2 ∨ p.dark.ncard = 3) :
    finrank K (p.projection e x y).range = 3 := by
  classical
  have h0 := p.projection_three e len allY x y hx hy (by omega)
  have h1 := p.pure_two e len allY x y hx (by omega)
  have h2 := (p.match_rank e len x y).1
  have h3 := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := Vec K × Vec K) (p.projection e x y)
  by_contra hn
  exact p.spectral_exclusion e len allY x y hx hy hd (by omega) (by omega)

theorem delta_two_line (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2) :
    ∃ a ∈ (p.projection e x y).range, a.1 ≠ 0 ∧ a.2 ≠ 0 ∧
      ((∀ b ∈ (p.projection e x y).range, b.1 ∈ K ∙ a.1) ∨
       (∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ a.2)) := by
  classical
  let M := (p.projection e x y).range
  obtain ⟨a, ha, ha1, ha2⟩ := p.mixed e len allY x y hx hy
  refine ⟨a, ha, ha1, ha2, ?_⟩
  by_contra! h
  obtain ⟨hleft, hright⟩ := h
  have hmr := p.projected_exact e len allY x y hx hy (Or.inl hd)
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
  have h1 := (Submodule.finrank_mono hl).trans ((p.image_le _).trans hd.le)
  have h2 := Submodule.finrank_mono ((show M ⊓ f.ker ≤ f.ker from inf_le_right).trans
    (alternate_line a ha1 ha2))
  rw [finrank_span_singleton (show a ≠ 0 from fun h => ha1 (congrArg Prod.fst h))] at h2
  have ht := (f.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq M, Submodule.map_comap_subtype] at ht
  have heq : M.map f = p.image p.dark := by
    apply Submodule.eq_of_le_of_finrank_eq hl
    have hu := (p.image_le p.dark).trans hd.le
    change ¬ finrank K M ≤ 2 at hn
    have hf := Submodule.finrank_mono hl
    omega
  apply hn
  apply alt_reduce M a b ha1 ha2 hb2.1 hb2.2
  intro c hc
  rw [heq]
  exact p.alternating e x y hx hy b c hb1 hc

theorem delta_two_dimensions (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2) :
    finrank K (p.matching e x y) = 4 ∧ finrank K (p.projection e x y).ker = 1 := by
  classical
  have h1 := (p.match_rank e len x y).1
  have h2 := p.projected_exact e len allY x y hx hy (Or.inl hd)
  have h3 := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := Vec K × Vec K) (p.projection e x y)
  by_contra hn
  have hm : 5 ≤ finrank K (p.matching e x y) := by omega
  obtain ⟨a, _, _, _, ha | ha⟩ := p.delta_two_line e len allY x y hx hy hd
  · obtain ⟨b, hb, hb'⟩ := p.first_free e len allY x y hx hm a.1
    exact hb' (ha b hb)
  · obtain ⟨b, hb, hb'⟩ := p.second_free e len allY x y hy hm a.2
    exact hb' (ha b hb)

theorem delta_three_dimensions (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3) :
    (finrank K (p.matching e x y) = 4 ∧ finrank K (p.projection e x y).ker = 1) ∨
    (finrank K (p.matching e x y) = 5 ∧ finrank K (p.projection e x y).ker = 2) := by
  classical
  have h1 := (p.match_rank e len x y).1
  have h2 := p.projected_exact e len allY x y hx hy (Or.inr hd)
  have h3 := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := Vec K × Vec K) (p.projection e x y)
  have h4 := p.pure_two e len allY x y hx (by omega)
  omega

end Kernel21.D0.Pair