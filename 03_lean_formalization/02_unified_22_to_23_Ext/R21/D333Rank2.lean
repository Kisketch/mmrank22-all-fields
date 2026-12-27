import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem three_second_line_four (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (a : Vec K × Vec K) (ha : a ∈ (p.projection e x y).range) (ha' : a.2 ≠ 0)
    (hline : ∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ a.2) :
    p.ZY.ncard = 4 := by
  classical
  have hs : p.ZY.ncard ≤ 4 := by rw [p.count_Y]; exact p.holes_le_four allY
  have hk := p.right_line_kernel e len x y hy a.2 hline
  have hole := p.hole_DX (by rw [p.count_dark, hd]; decide)
  obtain ⟨c, hc, hrow⟩ := p.row_witness e len p.ZY hs hole hk
  have hr := p.projected_exact e len allY x y hx hy (Or.inr hd)
  have h4 := strip_four _ (Submodule.span K (d.W '' p.ZY)) hr a ha' hline
    (fun b hb => p.dark_span Set.inter_subset_right (p.alternating e x y hx hy a b ha hb))
    c hc hrow
  exact Nat.le_antisymm hs (h4.trans (d.rotate.rotate.finrank_span_coefficients_le_ncard p.ZY))

theorem three_first_line_four (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (a : Vec K × Vec K) (ha : a ∈ (p.projection e x y).range) (ha' : a.1 ≠ 0)
    (hline : ∀ b ∈ (p.projection e x y).range, b.1 ∈ K ∙ a.1) :
    p.ZX.ncard = 4 := by
  classical
  have hs : p.ZX.ncard ≤ 4 := by rw [← p.swap_Y, p.swap.count_Y]; exact p.swap.holes_le_four allY
  have hk := p.left_line_kernel e len x y hx a.1 hline
  have hole := p.swap.hole_DX (by rw [p.swap_X, p.swap_Y, Set.inter_comm, p.count_dark, hd]; decide)
  rw [p.swap_Y] at hole
  obtain ⟨c, hc, hrow⟩ := p.swap.row_witness (p.dualFrame e) len p.ZX hs hole hk
  let M := (p.projection e x y).range
  let F := LinearEquiv.prodComm K (Vec K) (Vec K)
  let A := Submodule.span K (d.rotate.reflect.W '' p.ZX)
  have hr : finrank K (M.map F.toLinearMap) = 3 := by
    rw [LinearEquiv.finrank_map_eq]
    exact p.projected_exact e len allY x y hx hy (Or.inr hd)
  have ht : Submodule.span K (d.W '' p.ZX) ≤
      A.comap (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have h4 : 4 ≤ finrank K A := by
    refine strip_four _ A hr (a.2, a.1) ha' ?_ ?_ c hc hrow
    · rintro _ ⟨b, hb, rfl⟩
      exact hline b hb
    · rintro _ ⟨b, hb, rfl⟩
      have hm := ht (p.dark_span Set.inter_subset_left (p.alternating e x y hx hy b a hb ha))
      change (vecMulVec a.2 b.1 - vecMulVec b.2 a.1)ᵀ ∈ A at hm
      rw [transpose_sub, transpose_vecMulVec, transpose_vecMulVec] at hm
      exact hm
  exact Nat.le_antisymm hs (h4.trans (d.rotate.reflect.rotate.rotate.finrank_span_coefficients_le_ncard p.ZX))

theorem three_low_line (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (hsmall : finrank K (p.image p.dark) ≤ 2) :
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
  have h1 := (Submodule.finrank_mono hl).trans hsmall
  have h2 := Submodule.finrank_mono ((show M ⊓ f.ker ≤ f.ker from inf_le_right).trans
    (alternate_line a ha1 ha2))
  rw [finrank_span_singleton (show a ≠ 0 from fun h => ha1 (congrArg Prod.fst h))] at h2
  have ht := (f.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq M, Submodule.map_comap_subtype] at ht
  have heq : M.map f = p.image p.dark := by
    apply Submodule.eq_of_le_of_finrank_eq hl
    have hu := hsmall
    change ¬ finrank K M ≤ 2 at hn
    have hf := Submodule.finrank_mono hl
    omega
  apply hn
  apply alt_reduce M a b ha1 ha2 hb2.1 hb2.2
  intro c hc
  rw [heq]
  exact p.alternating e x y hx hy b c hb1 hc

include e in
theorem dark_rank_three (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    finrank K (p.image p.dark) = 3 := by
  have hu := (p.image_le p.dark).trans hd.le
  by_contra hn
  obtain ⟨a,ha,ha1,ha2,h|h⟩ := p.three_low_line e len allY x y hx hy hd (by omega)
  · have := p.three_first_line_four e len allY x y hx hy hd a ha ha1 h
    omega
  · have := p.three_second_line_four e len allY x y hx hy hd a ha ha2 h
    omega

#print axioms dark_rank_three
end Kernel21.D0.Pair