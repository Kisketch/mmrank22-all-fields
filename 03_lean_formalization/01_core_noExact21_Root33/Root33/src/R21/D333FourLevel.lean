import R21.D333PureDims

set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem joint_five (e : p.Frame) (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (w : ↥(p.darkᶜ) → K) (hw : w ≠ 0)
    (hwX : w ∈ (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x)))
    (hwY : w ∈ (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))) :
    5 ≤ {j | w j ≠ 0}.ncard := by
  obtain ⟨_, ⟨u, rfl⟩, hwu⟩ := hwX
  obtain ⟨_, ⟨v, rfl⟩, hwv⟩ := hwY
  have hu : u ∉ K ∙ p.a := by
    intro h
    rw [← p.kerX len, LinearMap.mem_ker] at h
    exact hw (by rw [← hwu, h, map_zero])
  have hv : v ∉ K ∙ p.z := by
    intro h
    rw [← p.kerY len, LinearMap.mem_ker] at h
    exact hw (by rw [← hwv, h, map_zero])
  let T : Set (↥(p.darkᶜ)) := {j | w j ≠ 0}
  let S : Set p.J := Subtype.val '' T
  have hden := p.sees_active x y hx hy hd hX hY
  have hreadU (i : ↥(p.darkᶜ)) :
      p.readU p.q u i.val / p.readU p.q x i.val = w i := congrFun hwu i
  have hreadV (i : ↥(p.darkᶜ)) :
      p.readV p.r v i.val / p.readV p.r y i.val = w i := congrFun hwv i
  have hsU (i : p.J) (hi : p.readU p.q u i ≠ 0) : i ∈ S := by
    have ha : i ∈ p.darkᶜ := fun h => hi (h.1 u)
    refine ⟨⟨i, ha⟩, ?_, rfl⟩
    change w ⟨i, ha⟩ ≠ 0
    rw [← hreadU ⟨i, ha⟩]
    exact div_ne_zero hi (hden i ha).1
  have hsV (i : p.J) (hi : p.readV p.r v i ≠ 0) : i ∈ S := by
    have ha : i ∈ p.darkᶜ := fun h => h.2 ⟨v, hi⟩
    refine ⟨⟨i, ha⟩, ?_, rfl⟩
    change w ⟨i, ha⟩ ≠ 0
    rw [← hreadV ⟨i, ha⟩]
    exact div_ne_zero hi (hden i ha).2
  have hrank := p.joint_lower S u v hu hv hsU hsV
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hn
    apply hw
    funext i
    by_contra hi
    exact hn ⟨i, hi⟩
  have hui : p.readU p.q u i.val ≠ 0 := by
    intro h
    apply hi
    rw [← hreadU i, h, zero_div]
  have hvi : p.readV p.r v i.val ≠ 0 := by
    intro h
    apply hi
    rw [← hreadV i, h, zero_div]
  let z := p.readU p.q u * p.readV p.r v
  have hz : z ∈ p.rel S := mem_coordinateSection.mpr ⟨(p.four e u v).1, by
    intro j hj
    change p.readU p.q u j * p.readV p.r v j = 0
    have hzero : p.readU p.q u j = 0 := by
      by_contra h
      exact hj (hsU j h)
    rw [hzero, zero_mul]⟩
  have hz0 : z ≠ 0 := by
    intro h
    exact mul_ne_zero hui hvi (congrFun h i.val)
  have hrel : 0 < finrank K (p.rel S) := by
    by_contra hn
    have hbot : p.rel S = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    exact hz0 (by simpa only [hbot, Submodule.mem_bot] using hz)
  have hcard : finrank K (p.image S) + finrank K (p.rel S) = S.ncard := p.card_rel S
  have hle : S.ncard ≤ T.ncard := Set.ncard_image_le (Set.toFinite T)
  change 5 ≤ T.ncard
  omega

#print axioms joint_five

end Kernel21.D0.Pair
