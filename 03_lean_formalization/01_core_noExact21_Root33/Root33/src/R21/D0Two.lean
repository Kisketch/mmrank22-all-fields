import R21.D0Strip

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem left_line_kernel (len : Fintype.card I = 21) (x y : Vec K)
    (hx : p.seesX x) (a : Vec K)
    (hline : ∀ b ∈ (p.projection e x y).range, b.1 ∈ K ∙ a) :
    p.swap.onSet (p.dualFrame e) p.ZX ≠ ⊥ := by
  classical
  have hl : (p.leftRead e x y).range ≤ K ∙ p.readULin e.t a ⊔ (p.readULin p.q).range := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := p.expandE e w.val.1.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline _ ⟨w, rfl⟩)
    change c • a = p.parameter e w.val.1.val at hc
    change w.val.1.val ∈ _
    rw [hu, ← hc, add_comm]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr
      ⟨c, (map_smul (p.readULin e.t) c a).symm⟩, _, ⟨u, rfl⟩, rfl⟩
  have hu := (Submodule.finrank_mono hl).trans (one_more _ _)
  rw [p.rankX len] at hu
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := p.J → K) (p.leftRead e x y)
  have hdim := (p.match_rank e len x y).1
  have hn : (p.leftRead e x y).ker ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hr; omega
  obtain ⟨w, hw, hw'⟩ := (p.leftRead e x y).ker.ne_bot_iff.mp hn
  have hz : w.val.1.val = 0 := hw
  have hs : p.switchWord w.val.2.val ∈ p.swap.onSet (p.dualFrame e) p.ZX := by
    apply mem_coordinateSection.mpr
    refine ⟨p.switch_G e w.val.2.property, ?_⟩
    intro j hj
    let i := p.fromSwap j
    have hai : i ∈ p.activeX := by
      by_contra hn
      exact hj ⟨i.property, fun z => Classical.byContradiction (fun h => hn ⟨z, h⟩)⟩
    have hm := p.matched e x y w i
    rw [hz, Pi.zero_apply, zero_mul] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (hx i hai)
  intro he
  rw [he] at hs
  have h0 : w.val.2.val = 0 := p.switch_inj ((show p.switchWord w.val.2.val = 0 from hs).trans
    (map_zero p.switchWord).symm)
  exact hw' (Subtype.ext (Prod.ext (Subtype.ext hz) (Subtype.ext h0)))

theorem second_line_four (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2)
    (a : Vec K × Vec K) (ha : a ∈ (p.projection e x y).range) (ha' : a.2 ≠ 0)
    (hline : ∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ a.2) :
    p.ZY.ncard = 4 := by
  classical
  have hs : p.ZY.ncard ≤ 4 := by rw [p.count_Y]; exact p.holes_le_four allY
  have hk := p.right_line_kernel e len x y hy a.2 hline
  have hole := p.hole_DX (by rw [p.count_dark, hd])
  obtain ⟨c, hc, hrow⟩ := p.row_witness e len p.ZY hs hole hk
  have hr := p.projected_exact e len allY x y hx hy (Or.inl hd)
  have h4 := strip_four _ (Submodule.span K (d.W '' p.ZY)) hr a ha' hline
    (fun b hb => p.dark_span Set.inter_subset_right (p.alternating e x y hx hy a b ha hb))
    c hc hrow
  exact Nat.le_antisymm hs (h4.trans (d.rotate.rotate.finrank_span_coefficients_le_ncard p.ZY))

theorem first_line_four (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2)
    (a : Vec K × Vec K) (ha : a ∈ (p.projection e x y).range) (ha' : a.1 ≠ 0)
    (hline : ∀ b ∈ (p.projection e x y).range, b.1 ∈ K ∙ a.1) :
    p.ZX.ncard = 4 := by
  classical
  have hs : p.ZX.ncard ≤ 4 := by rw [← p.swap_Y, p.swap.count_Y]; exact p.swap.holes_le_four allY
  have hk := p.left_line_kernel e len x y hx a.1 hline
  have hole := p.swap.hole_DX (by rw [p.swap_X, p.swap_Y, Set.inter_comm, p.count_dark, hd])
  rw [p.swap_Y] at hole
  obtain ⟨c, hc, hrow⟩ := p.swap.row_witness (p.dualFrame e) len p.ZX hs hole hk
  let M := (p.projection e x y).range
  let F := LinearEquiv.prodComm K (Vec K) (Vec K)
  let A := Submodule.span K (d.rotate.reflect.W '' p.ZX)
  have hr : finrank K (M.map F.toLinearMap) = 3 := by
    rw [LinearEquiv.finrank_map_eq]
    exact p.projected_exact e len allY x y hx hy (Or.inl hd)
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

theorem delta_two_four (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2) :
    p.ZX.ncard = 4 ∨ p.ZY.ncard = 4 := by
  obtain ⟨a, ha, ha1, ha2, h | h⟩ := p.delta_two_line e len allY x y hx hy hd
  · exact Or.inl (p.first_line_four e len allY x y hx hy hd a ha ha1 h)
  · exact Or.inr (p.second_line_four e len allY x y hx hy hd a ha ha2 h)

theorem delta_two_transfer (len : Fintype.card I = 21) (allY : EveryY (RatFunc K) I)
    (hd : (p.ZX ∩ p.ZY).ncard = 2) : p.ZX.ncard = 4 ∨ p.ZY.ncard = 4 := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let r := p.extend (algebraMap K (RatFunc K))
  obtain ⟨e'⟩ := r.frame_exists
  obtain ⟨x, hx⟩ := r.seesX_exists
  obtain ⟨y, hy⟩ := r.sees_exists
  have h := r.delta_two_four e' len allY x y hx hy
    (by rw [← r.count_dark]; unfold r; rw [p.lift_X, p.lift_Y, hd])
  unfold r at h
  rwa [p.lift_X, p.lift_Y] at h

end Kernel21.D0.Pair