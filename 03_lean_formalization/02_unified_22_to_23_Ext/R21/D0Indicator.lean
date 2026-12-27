import R21.D0Unit

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem joint_Y (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) :
    p.joint = p.activeY := by
  have hs : p.ZX ⊆ p.ZY := by
    intro i hi
    by_contra hn
    have h := Set.ncard_lt_ncard (show p.ZX ∩ p.ZY ⊂ p.ZX from
      ⟨Set.inter_subset_left, fun h => hn (h hi).2⟩) (Set.toFinite _)
    rw [p.count_dark] at h
    omega
  apply Set.Subset.antisymm Set.inter_subset_right
  intro i hi
  refine ⟨?_, hi⟩
  by_contra hn
  have hz : i.val ∈ p.ZX := ⟨i.property, fun u => Classical.byContradiction fun hu => hn ⟨u, hu⟩⟩
  obtain ⟨v,hv⟩ := hi
  exact hv ((hs hz).2 v)

theorem y_true (x y : Vec K) (hj : p.joint = p.activeY) :
    p.Pspace e x * p.axisY y ≤ p.trueR x y := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨w,hw,rfl⟩ _ ⟨_,⟨v,rfl⟩,rfl⟩
  refine ⟨_, mem_coordinateSection.mpr ⟨p.vanish_product e v hw, ?_⟩,
    p.norm_factor x y w (p.readV p.r v)⟩
  intro i hi
  rw [hj] at hi
  rw [Pi.mul_apply, p.invisible hi, mul_zero]

theorem norm_restrict {x y : Vec K} (hx : p.seesX x) (hy : p.sees y)
    (s : Set p.joint) (hs : ∀ w ∈ p.trueR x y, coordinateProjection K s w ∈ p.trueR x y)
    (w : p.J → K) (hw : w ∈ p.rel p.joint) :
    coordinateProjection K (Subtype.val '' s) w ∈ p.rel p.joint := by
  classical
  have hn : p.normXY x y w ∈ p.trueR x y := ⟨w,hw,rfl⟩
  obtain ⟨v,hv,he⟩ := hs _ hn
  have eq : coordinateProjection K (Subtype.val '' s) w = v := by
    funext i
    rw [coordinateProjection_apply]
    by_cases hi : i ∈ p.joint
    · let j : p.joint := ⟨i,hi⟩
      have hh := congrFun he j
      rw [coordinateProjection_apply] at hh
      have hz := mul_ne_zero (hx i hi.1) (hy i hi.2)
      have he' : i ∈ Subtype.val '' s ↔ j ∈ s := by
        constructor
        · rintro ⟨k,hk,h⟩
          exact (Subtype.ext h : k = j) ▸ hk
        · exact fun h => ⟨j,h,rfl⟩
      by_cases h : j ∈ s
      · rw [Set.indicator_of_mem h] at hh
        rw [Set.indicator_of_mem (he'.mpr h)]
        change v i / (p.readU p.q x i * p.readV p.r y i) = w i / (p.readU p.q x i * p.readV p.r y i) at hh
        exact mul_right_cancel₀ hz (by rw [← div_mul_cancel₀ (w i) hz, ← div_mul_cancel₀ (v i) hz, hh])
      · rw [Set.indicator_of_notMem h] at hh
        rw [Set.indicator_of_notMem (mt he'.mp h)]
        exact ((div_eq_zero_iff.mp hh).resolve_right hz).symm
    · have hne : i ∉ Subtype.val '' s := by
        rintro ⟨k,_,rfl⟩
        exact hi k.property
      rw [Set.indicator_of_notMem hne, (mem_coordinateSection.mp hv).2 i hi]
  rw [eq]
  exact hv

theorem axis_label (y : Vec K) (hy : p.sees y) (hj : p.joint = p.activeY)
    (s : Set p.joint) (hs : s.Nonempty) (h : coordinateProjection K s 1 ∈ p.axisY y) :
    ∃ v : Vec K, v ∉ K ∙ p.z ∧ p.DY v = Subtype.val '' (Subtype.val '' s) ∧
      ∀ i, p.readV p.r v i ≠ 0 → i ∈ Subtype.val '' s := by
  classical
  obtain ⟨_, ⟨v,rfl⟩,hv⟩ := h
  have hh (j : p.joint) : p.readV p.r v j.val ≠ 0 ↔ j ∈ s := by
    have h1 := congrFun hv j
    rw [coordinateProjection_apply] at h1
    change p.readV p.r v j.val / p.readV p.r y j.val = _ at h1
    have h2 := hy j.val j.property.2
    by_cases hn : j ∈ s
    · rw [Set.indicator_of_mem hn, Pi.one_apply] at h1
      have he := (div_eq_iff h2).mp h1
      rw [one_mul] at he
      exact iff_of_true (he.symm ▸ h2) hn
    · rw [Set.indicator_of_notMem hn] at h1
      exact iff_of_false (not_not.mpr ((div_eq_zero_iff.mp h1).resolve_right h2)) hn
  have hinc (i : p.J) (hi : p.readV p.r v i ≠ 0) : i ∈ Subtype.val '' s := by
    have h0 : i ∈ p.joint := hj.symm ▸ (show i ∈ p.activeY from ⟨v,hi⟩)
    exact ⟨⟨i,h0⟩, (hh _).mp hi, rfl⟩
  refine ⟨v, ?_, ?_, hinc⟩
  · intro hmem
    obtain ⟨j,hj'⟩ := hs
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hmem
    have hz : p.readVLin p.r p.z j.val = 0 := by
      by_contra hn
      exact j.val.property (Or.inr hn)
    apply (hh j).mpr hj'
    change p.readVLin p.r (c • p.z) j.val = 0
    rw [map_smul, Pi.smul_apply, hz, smul_zero]
  · ext i
    constructor
    · intro hi
      exact ⟨⟨i,hi.1⟩, hinc _ hi.2, rfl⟩
    · rintro ⟨_,⟨j,hj',rfl⟩,rfl⟩
      exact ⟨j.val.property,(hh j).mpr hj'⟩

end Kernel21.D0.Pair