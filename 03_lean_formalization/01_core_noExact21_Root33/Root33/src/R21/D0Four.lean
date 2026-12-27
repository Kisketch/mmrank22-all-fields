import R21.D0Forced
import R21.D0Cross

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def ZX : Set I := {i | i ∈ p.J ∧ ∀ x, trace (d.U i * vecMulVec p.q x) = 0}
def ZY : Set I := {i | i ∈ p.J ∧ ∀ y, trace (d.V i * vecMulVec y p.r) = 0}

theorem swap_X : p.swap.ZX = p.ZY := by
  ext i
  change (i ∈ p.swap.J ∧ ∀ x, trace ((d.V i)ᵀ * vecMulVec p.r x) = 0) ↔ _
  rw [p.swap_J]
  simp only [trace_flip]
  rfl

theorem swap_Y : p.swap.ZY = p.ZX := by
  ext i
  change (i ∈ p.swap.J ∧ ∀ x, trace ((d.U i)ᵀ * vecMulVec x p.q) = 0) ↔ _
  rw [p.swap_J]
  simp only [trace_flip]
  rfl

theorem count_Y : p.ZY.ncard = p.activeYᶜ.ncard := by
  classical
  have he : p.ZY = Subtype.val '' p.activeYᶜ := by
    ext i
    constructor
    · intro hi
      refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
      rintro ⟨y, hy⟩
      exact hy (hi.2 y)
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.property, fun y => Classical.byContradiction (fun hn => hj ⟨y, hn⟩)⟩
  rw [he, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem count_dark : (p.ZX ∩ p.ZY).ncard = p.dark.ncard := by
  classical
  have he : p.ZX ∩ p.ZY = Subtype.val '' p.dark := by
    ext i
    constructor
    · intro hi
      refine ⟨⟨i, hi.1.1⟩, ⟨hi.1.2, ?_⟩, rfl⟩
      rintro ⟨y, hy⟩
      exact hy (hi.2.2 y)
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.property, hj.1⟩,
        j.property, fun y => Classical.byContradiction (fun hn => hj.2 ⟨y, hn⟩)⟩
  rw [he, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem hole_DX (dark2 : 2 ≤ (p.ZX ∩ p.ZY).ncard) : ∃ j ∈ p.ZY, ∀ x, j ∉ p.DX x := by
  obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (show (p.ZX ∩ p.ZY).ncard ≠ 0 by omega)
  exact ⟨i, hi.2, fun x hx => hx.2 (hi.1.2 x)⟩

theorem four_kernel [Infinite K] (len : Fintype.card I = 21) (holes : p.ZY.ncard = 4)
    (dark2 : 2 ≤ (p.ZX ∩ p.ZY).ncard) (cap : WPlanes d) (allY : EveryY K I) :
    finrank K (p.onSet e p.ZY) = 1 := by
  classical
  obtain ⟨a, ha⟩ := p.sees_exists
  have hu := p.omission_le_one e len p.ZY holes.le (p.hole_DX dark2)
  have hn := p.no_faithful e len (p.count_Y.symm.trans holes)
    (dark2.trans_eq p.count_dark) cap allY a ha
  have hne : p.onSet e p.ZY ≠ ⊥ := by
    intro he
    apply hn
    intro w hw hz
    have hm : w ∈ p.onSet e p.ZY := by
      refine mem_coordinateSection.mpr ⟨hw, ?_⟩
      intro i hi
      apply hz
      by_contra hh
      exact hi ⟨i.property, fun v => Classical.byContradiction (fun h0 => hh ⟨v, h0⟩)⟩
    rw [he] at hm
    exact hm
  have hl := mt Submodule.finrank_eq_zero.mp hne
  omega

theorem four_cross [Infinite K] (len : Fintype.card I = 21)
    (dark4 : (p.ZX ∩ p.ZY).ncard = 4)
    (cap : WPlanes d) (cap' : WPlanes d.rotate.reflect) (allY : EveryY K I) : False := by
  classical
  have hx : p.ZX.ncard ≤ 4 := by
    rw [← p.swap_Y, p.swap.count_Y]
    exact p.swap.holes_le_four allY
  have hy : p.ZY.ncard ≤ 4 := by
    rw [p.count_Y]
    exact p.holes_le_four allY
  have he : p.ZX = p.ZY := by
    apply Set.Subset.antisymm
    · intro i hi
      by_contra hn
      have hlt := Set.ncard_lt_ncard (show p.ZX ∩ p.ZY ⊂ p.ZX from
        ⟨Set.inter_subset_left, fun h => hn (h hi).2⟩) (Set.toFinite _)
      omega
    · intro i hi
      by_contra hn
      have hlt := Set.ncard_lt_ncard (show p.ZX ∩ p.ZY ⊂ p.ZY from
        ⟨Set.inter_subset_right, fun h => hn (h hi).1⟩) (Set.toFinite _)
      omega
  have hd : p.ZY.ncard = 4 := by simpa only [he, Set.inter_self] using dark4
  obtain ⟨u⟩ := p.frame_exists
  obtain ⟨v⟩ := p.swap.frame_exists
  have hk := p.four_kernel u len hd (by omega) cap allY
  have hk' := p.swap.four_kernel v len (by rw [p.swap_Y, he, hd])
    (by rw [p.swap_X, p.swap_Y, Set.inter_comm, dark4]; decide) cap' allY
  rw [p.swap_Y, he] at hk'
  have holeY : ∃ j ∈ p.ZY, ∀ y, j ∉ p.DY y := by
    obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero (show p.ZY.ncard ≠ 0 by omega)
    exact ⟨j, hj, fun y hh => hh.2 (hj.2 y)⟩
  apply p.both_witnesses u len p.ZY hy (p.hole_DX (by omega)) holeY v
  · intro h
    rw [h, finrank_bot] at hk
    omega
  · intro h
    rw [h, finrank_bot] at hk'
    omega

end Kernel21.D0.Pair