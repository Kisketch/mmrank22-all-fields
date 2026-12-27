import R21.D333Subspaces

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem alternating_small_projection_line (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (A : Submodule K (Mat K)) (haA : ∀ a ∈ (p.projection e x y).range,
      ∀ b ∈ (p.projection e x y).range, alternateMap a b ∈ A)
    (hsmall : finrank K A ≤ 2) :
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
  have hl : M.map f ≤ A := by
    rintro _ ⟨b, hb, rfl⟩
    exact haA a ha b hb
  have h1 := (Submodule.finrank_mono hl).trans hsmall
  have h2 := Submodule.finrank_mono ((show M ⊓ f.ker ≤ f.ker from inf_le_right).trans
    (alternate_line a ha1 ha2))
  rw [finrank_span_singleton (show a ≠ 0 from fun h => ha1 (congrArg Prod.fst h))] at h2
  have ht := (f.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq M, Submodule.map_comap_subtype] at ht
  have heq : M.map f = A := by
    apply Submodule.eq_of_le_of_finrank_eq hl
    have hu := hsmall
    change ¬ finrank K M ≤ 2 at hn
    have hf := Submodule.finrank_mono hl
    omega
  apply hn
  apply alt_reduce M a b ha1 ha2 hb2.1 hb2.2
  intro c hc
  rw [heq]
  exact haA b hb1 c hc

theorem full_alternating_space (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    let M := (p.projection e x y).range
    Submodule.span K {z | ∃ a ∈ M, ∃ b ∈ M, alternateMap a b = z} = p.image p.dark := by
  let M := (p.projection e x y).range
  let A := Submodule.span K {z | ∃ a ∈ M, ∃ b ∈ M, alternateMap a b = z}
  have hsub : A ≤ p.image p.dark := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact p.alternating e x y hx hy a b ha hb
  apply Submodule.eq_of_le_of_finrank_le hsub
  rw [p.dark_rank_three e len allY x y hx hy hd hX hY]
  by_contra hn
  obtain ⟨a,ha,_,_,h|h⟩ := p.alternating_small_projection_line e len allY x y hx hy hd A
    (fun a ha b hb => Submodule.subset_span ⟨a,ha,b,hb,rfl⟩) (by omega)
  · exact (p.projection_free e len allY x y hx hy hd hX hY a.1).1 h
  · exact (p.projection_free e len allY x y hx hy hd hX hY a.2).2 h

#print axioms full_alternating_space
end Kernel21.D0.Pair