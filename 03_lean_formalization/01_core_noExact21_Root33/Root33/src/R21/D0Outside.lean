import R21.D0TripleSpan

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def joint := p.activeX ∩ p.activeY

theorem labels : Subtype.val '' p.jointᶜ = p.ZX ∪ p.ZY := by
  classical
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j ∈ p.activeY
    · left
      exact ⟨j.property, fun x => Classical.byContradiction fun hn => hj ⟨⟨x, hn⟩, h⟩⟩
    · exact Or.inr ⟨j.property, p.invisible h⟩
  · rintro (h | h)
    · refine ⟨⟨i, h.1⟩, ?_, rfl⟩
      rintro ⟨⟨x,hx⟩, _⟩
      exact hx (h.2 x)
    · refine ⟨⟨i, h.1⟩, ?_, rfl⟩
      rintro ⟨_, ⟨y,hy⟩⟩
      exact hy (h.2 y)

theorem union_count (hd : p.dark.ncard = 3) :
    (p.ZX ∪ p.ZY).ncard + 3 = p.ZX.ncard + p.ZY.ncard := by
  have h := Set.ncard_union_add_ncard_inter p.ZX p.ZY
  rwa [p.count_dark, hd] at h

theorem union_five (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (e' : p.swap.Frame) (hk : p.onSet e p.ZY ≠ ⊥) (hk' : p.swap.onSet e' p.ZX ≠ ⊥) :
    finrank K (Submodule.span K (d.W '' (p.ZX ∪ p.ZY))) = 5 := by
  classical
  let A := Submodule.span K (d.W '' (p.ZX ∪ p.ZY))
  have hd' : 2 ≤ (p.ZX ∩ p.ZY).ncard := by rw [p.count_dark, hd]; decide
  obtain ⟨c, hc, hrow⟩ := p.row_witness e len p.ZY hY.le (p.hole_DX hd') hk
  have hole := p.swap.hole_DX (by rw [p.swap_X, p.swap_Y, Set.inter_comm]; exact hd')
  rw [p.swap_Y] at hole
  obtain ⟨v, hv, hcol⟩ := p.swap.row_witness e' len p.ZX hX.le hole hk'
  have hT : Submodule.span K (d.rotate.reflect.W '' p.ZX) ≤
      A.comap (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change ((d.W i)ᵀ)ᵀ ∈ A
    rw [transpose_transpose]
    exact Submodule.subset_span ⟨i, Or.inl hi, rfl⟩
  have ha : Submodule.span K (d.W '' p.ZY) ≤ A :=
    Submodule.span_mono (Set.image_mono Set.subset_union_right)
  have hb := cross_five A hc hv (fun u => ha (hrow u)) (by
    intro u
    have hh : (vecMulVec u v)ᵀ ∈ A := hT (hcol u)
    rwa [transpose_vecMulVec] at hh)
  have ht := p.union_count hd
  exact le_antisymm ((d.rotate.rotate.finrank_span_coefficients_le_ncard _).trans (by omega)) hb

theorem outside_basis [Infinite K] (e : p.Frame) (len : Fintype.card I = 21)
    (allY : EveryY K I) (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4) :
    finrank K (p.image p.jointᶜ) = p.jointᶜ.ncard ∧ p.rel p.jointᶜ = ⊥ := by
  classical
  have hd' : 2 ≤ (p.ZX ∩ p.ZY).ncard := by rw [p.count_dark, hd]; decide
  have hk : p.onSet e p.ZY ≠ ⊥ := by
    have h := p.four_kernel e len hY hd' cap allY
    intro he
    rw [he, finrank_bot] at h
    omega
  have he : finrank K (Submodule.span K (d.W '' (p.ZX ∪ p.ZY))) = (p.ZX ∪ p.ZY).ncard := by
    have hu : p.ZX.ncard ≤ 4 := by rw [← p.swap_Y, p.swap.count_Y]; exact p.swap.holes_le_four allY
    by_cases hx : p.ZX.ncard = 4
    · obtain ⟨e'⟩ := p.swap.frame_exists
      have hk' := p.swap.four_kernel e' len (by rw [p.swap_Y, hx])
        (by rw [p.swap_X, p.swap_Y, Set.inter_comm]; exact hd') (dual_planes cap) allY
      rw [p.swap_Y] at hk'
      have hn : p.swap.onSet e' p.ZX ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hk'
        omega
      rw [p.union_five e len allY hd hx hY e' hk hn]
      have h := p.union_count hd
      omega
    have hs : p.ZX ⊆ p.ZY := by
      intro i hi
      by_contra h
      have hl := Set.ncard_lt_ncard (show p.ZX ∩ p.ZY ⊂ p.ZX from
        ⟨Set.inter_subset_left, fun h' => h (h' hi).2⟩) (Set.toFinite _)
      rw [p.count_dark] at hl
      omega
    obtain ⟨x,hx'⟩ := p.seesX_exists
    obtain ⟨y,hy'⟩ := p.sees_exists
    rw [Set.union_eq_right.mpr hs, p.four_span e len allY x y hx' hy' hd hY hk, hY]
  have hsub : Submodule.span K (d.W '' (p.ZX ∪ p.ZY)) ≤ p.image p.jointᶜ := by
    rw [← p.labels]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact p.memImage _ _ hi
  have hsize := congrArg Set.ncard p.labels
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hsize
  have hfin := Nat.le_antisymm (p.image_le p.jointᶜ)
    (hsize.le.trans (he.ge.trans (Submodule.finrank_mono hsub)))
  have hm : finrank K (p.image p.jointᶜ) + finrank K (p.rel p.jointᶜ) = p.jointᶜ.ncard :=
    p.card_rel _
  exact ⟨hfin, Submodule.finrank_eq_zero.mp (by omega)⟩

end Kernel21.D0.Pair