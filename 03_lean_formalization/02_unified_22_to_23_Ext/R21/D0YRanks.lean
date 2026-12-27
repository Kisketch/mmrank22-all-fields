import R21.D0FullN

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem image_Y_all (e : p.Frame) (x : Vec K) (hx : p.seesX x)
    (hn : (p.singleN e).range = p.block p.singleX)
    (hz : ∀ z ∈ p.synth.ker, ∀ i ∈ p.dark, z i = 0) :
    p.image p.activeY = p.image p.darkᶜ := by
  classical
  apply le_antisymm (p.block_mono (show p.activeY ⊆ p.darkᶜ from fun _ hi h => h.2 hi))
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨z, hker, hl⟩ := p.single_lift e x hx hn w
  refine ⟨w - z, mem_coordinateSection.mpr ⟨Submodule.mem_top, ?_⟩, ?_⟩
  · intro i hi
    rw [Pi.sub_apply]
    by_cases hX : i ∈ p.activeX
    · rw [hl i ⟨hX, hi⟩, sub_self]
    · have h : i ∈ p.dark :=
        ⟨fun u => Classical.byContradiction fun h => hX ⟨u, h⟩, hi⟩
      rw [(mem_coordinateSection.mp hw).2 i (fun h' => h' h), hz z hker i h, sub_self]
  · rw [map_sub, LinearMap.mem_ker.mp hker, sub_zero]

theorem image_Y_ranks (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2)
    (a : Vec K × Vec K) (ha : a ∈ (p.projection e x y).range) (ha' : a.2 ≠ 0)
    (hline : ∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ a.2) :
    finrank K (p.image p.activeY) = 7 ∧ finrank K p.relationsY = 4 := by
  classical
  have h4 := p.second_line_four e len allY x y hx hy hd a ha ha' hline
  have hn := p.singleN_range e len allY x y hx hy hd a ha ha' hline
  have he := (p.match_rank e len x y).2 (p.delta_two_dimensions e len allY x y hx hy hd).1
  have hz := p.dark_vanish e x y he
  have hr := p.nondark len hz
  rw [← p.image_Y_all e x hx hn hz] at hr
  have hc := p.activeY.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len, ← p.count_Y, h4] at hc
  have hm : finrank K (p.image p.activeY) + finrank K p.relationsY = p.activeY.ncard :=
    p.card_rel p.activeY
  omega

theorem image_Y_relation (len : Fintype.card I = 21) (hd : p.dark.ncard = 2)
    (h4 : p.ZY.ncard = 4) (hr : finrank K p.relationsY = 4)
    (y : Vec K) (hy : p.sees y) :
    (p.spaceE e).map (LinearMap.mulLeft K (p.readV p.r y)) = p.relationsY := by
  classical
  let f := LinearMap.mulLeft K (p.readV p.r y)
  have hl : (p.spaceE e).map f ≤ p.relationsY := by
    rintro _ ⟨w, hw, rfl⟩
    exact p.relation_product e y w hw
  have hk : p.spaceE e ⊓ f.ker ≤ p.onSet e p.ZY := by
    intro w hw
    refine mem_coordinateSection.mpr ⟨hw.1, ?_⟩
    intro i hi
    have h : i ∈ p.activeY := by
      by_contra h
      exact hi ⟨i.property, p.invisible h⟩
    have he : p.readV p.r y i * w i = 0 := congrFun (LinearMap.mem_ker.mp hw.2) i
    exact (mul_eq_zero.mp he).resolve_left (hy i h)
  have hu := (Submodule.finrank_mono hk).trans
    (p.omission_le_one e len _ h4.le (p.hole_DX (by rw [p.count_dark, hd])))
  have ht := (f.domRestrict (p.spaceE e)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq (p.spaceE e),
    Submodule.map_comap_subtype, p.rankE e len] at ht
  apply Submodule.eq_of_le_of_finrank_eq hl
  exact le_antisymm (Submodule.finrank_mono hl) (by omega)

theorem moving_groups (e : p.Frame) (len : Fintype.card I = 21) (hd : p.dark.ncard = 2)
    (h4 : p.ZY.ncard = 4) (hr : finrank K p.relationsY = 4)
    (a : Vec K) (ha : p.sees a) (b : Vec K) :
    ∀ x ∈ p.relationsY, p.ratio b a * x ∈ p.relationsY := by
  intro x hx
  rw [← p.image_Y_relation e len hd h4 hr a ha] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  change p.ratio b a * (p.readV p.r a * w) ∈ p.relationsY
  have he : p.ratio b a * p.readV p.r a = p.readV p.r b := by
    ext i
    change p.readV p.r b i / p.readV p.r a i * p.readV p.r a i = p.readV p.r b i
    by_cases hi : i ∈ p.activeY
    · exact div_mul_cancel₀ _ (ha i hi)
    · simp [p.invisible hi]
  rw [← mul_assoc, he]
  exact p.relation_product e b w hw

end Kernel21.D0.Pair