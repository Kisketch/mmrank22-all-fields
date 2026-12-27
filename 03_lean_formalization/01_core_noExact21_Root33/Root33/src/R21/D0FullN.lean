import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

noncomputable def singleN : Vec K →ₗ[K] (p.J → K) :=
  (coordinateProjection K p.singleX).comp (p.readVLin e.τ)

theorem singleN_range (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2)
    (a : Vec K × Vec K) (ha : a ∈ (p.projection e x y).range) (ha' : a.2 ≠ 0)
    (hline : ∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ a.2) :
    (p.singleN e).range = p.block p.singleX := by
  classical
  have h4 := p.second_line_four e len allY x y hx hy hd a ha ha' hline
  have hk := p.right_line_kernel e len x y hy a.2 hline
  obtain ⟨w, hw, hw0⟩ := (p.onSet e p.ZY).ne_bot_iff.mp hk
  let c := p.parameter e w
  have hc : c ≠ 0 := fun h => hw0 (congrArg Subtype.val
    (p.pure_supported e len _ h4.le (p.hole_DX (by rw [p.count_dark, hd])) ⟨w, hw⟩ h))
  let g := p.synth.comp (LinearMap.mulLeft K w)
  let B := (p.singleN e).range.map g
  have hr (v : Vec K) : vecMulVec v c ∈ p.image p.dark ⊔ B := by
    let b := p.readV e.τ v
    have he : vecMulVec v c = p.synth (w * b) :=
      (p.outputE e (mem_coordinateSection.mp hw).1 v).symm
    let z := p.singleN e v
    have hm : w * b - w * z ∈ p.block p.dark := by
      refine mem_coordinateSection.mpr ⟨Submodule.mem_top, ?_⟩
      intro i hi
      rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply]
      by_cases hY : i ∈ p.activeY
      · have hn : i.val ∉ p.ZY := by
          intro h
          obtain ⟨v', hv'⟩ := hY
          exact hv' (h.2 v')
        rw [(mem_coordinateSection.mp hw).2 i hn, zero_mul, zero_mul, sub_self]
      · have hX : i ∈ p.activeX := by
          by_contra hn
          exact hi ⟨fun u => Classical.byContradiction (fun h => hn ⟨u, h⟩), hY⟩
        have hsi : i ∈ p.singleX := ⟨hX, hY⟩
        have hzi : z i = b i := by
          change coordinateProjection K p.singleX b i = b i
          rw [coordinateProjection_apply, Set.indicator_of_mem hsi]
        rw [hzi, sub_self]
    rw [he]
    refine Submodule.mem_sup.mpr ⟨_, ⟨_, hm, rfl⟩, _, ⟨z, ⟨v, rfl⟩, rfl⟩, ?_⟩
    change p.synth (w * b - w * z) + p.synth (w * z) = _
    rw [map_sub, sub_add_cancel]
  have hproj := p.projected_exact e len allY x y hx hy (Or.inl hd)
  have hlow := strip_four _ (p.image p.dark ⊔ B) hproj a ha' hline
    (fun b hb => Submodule.mem_sup_left (p.alternating e x y hx hy a b ha hb)) c hc hr
  have hhigh := Submodule.finrank_sup_add_finrank_inf_eq (p.image p.dark) B
  have hB : finrank K B ≤ finrank K (p.singleN e).range := Submodule.finrank_map_le _ _
  have hb : 4 ≤ 2 + finrank K (p.singleN e).range :=
    hlow.trans (((Nat.le_add_right _ _).trans hhigh.le).trans
      (Nat.add_le_add ((p.image_le _).trans hd.le) hB))
  have hle : (p.singleN e).range ≤ p.block p.singleX := by
    rintro _ ⟨v, rfl⟩
    refine mem_coordinateSection.mpr ⟨Submodule.mem_top, ?_⟩
    intro i hi
    change coordinateProjection K p.singleX _ i = _
    simp [hi]
  apply Submodule.eq_of_le_of_finrank_eq hle
  refine Nat.le_antisymm (Submodule.finrank_mono hle) ?_
  rw [p.block_card]
  have hm := p.single_add
  rw [← p.count_Y, h4, hd] at hm
  omega

theorem single_lift (x : Vec K) (hx : p.seesX x) (hn : (p.singleN e).range = p.block p.singleX)
    (w : p.J → K) :
    ∃ z ∈ p.synth.ker, ∀ i ∈ p.singleX, z i = w i := by
  classical
  let u := coordinateProjection K p.singleX (fun i => w i / p.readU p.q x i)
  have hu : u ∈ (p.singleN e).range := by
    rw [hn]
    exact mem_coordinateSection.mpr ⟨Submodule.mem_top, fun i hi => by simp [u, hi]⟩
  obtain ⟨v, hv⟩ := hu
  refine ⟨_, (p.four e x v).2.1, ?_⟩
  intro i hi
  have h := congrFun hv i
  change coordinateProjection K p.singleX (p.readV e.τ v) i = u i at h
  simp only [u, coordinateProjection_apply, Set.indicator_of_mem hi] at h
  rw [Pi.mul_apply, h, mul_div_cancel₀ _ (hx i hi.1)]

end Kernel21.D0.Pair