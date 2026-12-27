import R21.D4MixedGraph05b
import R21.D333Last

set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I}
  (p : Pair d) (e : p.Frame)

private theorem le_of_common_word {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (S T : Submodule K W)
    (oneWord w : W) (hone : oneWord ≠ 0)
    (hOneS : oneWord ∈ S) (hOneT : oneWord ∈ T)
    (hwS : w ∈ S) (hwT : w ∈ T) (hNot : w ∉ K ∙ oneWord)
    (hDim : finrank K S ≤ 2) : S ≤ T := by
  have hC : K ∙ oneWord ≤ S ⊓ T :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hOneS, hOneT⟩
  have hClt : K ∙ oneWord < S ⊓ T := by
    apply lt_of_le_of_ne hC
    intro h
    apply hNot
    rw [h]
    exact ⟨hwS, hwT⟩
  have hLower := Submodule.finrank_lt_finrank_of_lt hClt
  rw [finrank_span_singleton hone] at hLower
  have hUpper := Submodule.finrank_mono (show S ⊓ T ≤ S from inf_le_left)
  have hEq : S ⊓ T = S := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  rw [← hEq]
  exact inf_le_right

theorem shared_axes05 (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (hLeft : finrank K ((p.projection e x y).range.map
      (LinearMap.fst K (Vec K) (Vec K))) = 2)
    (hRight : finrank K ((p.projection e x y).range.map
      (LinearMap.snd K (Vec K) (Vec K))) = 2) :
    let P := p.left12 e x
    let Q := p.right12 e y
    let D := P ⊓ Q
    let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
    let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
    X ≤ D ∧ Y ≤ D := by
  classical
  intro P Q D X Y
  let M := (p.projection e x y).range
  let left : M →ₗ[K] Vec K := (LinearMap.fst K (Vec K) (Vec K)).comp M.subtype
  let right : M →ₗ[K] Vec K := (LinearMap.snd K (Vec K) (Vec K)).comp M.subtype
  have hd : p.dark.ncard = 3 := by rw [← p.count_dark, p.actual_three len]
  have allY : EveryY K I := actual_every_Y len
  have hdim : finrank K M = 3 :=
    (p.last_dimensions e len x y hx hy hX hY).2.2.1
  have hLeftRank : finrank K left.range = 2 := by
    change finrank K (((LinearMap.fst K (Vec K) (Vec K)).comp M.subtype).range) = 2
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact hLeft
  have hRightRank : finrank K right.range = 2 := by
    change finrank K (((LinearMap.snd K (Vec K) (Vec K)).comp M.subtype).range) = 2
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact hRight
  have kernel_ne_bot (f : M →ₗ[K] Vec K) (hRank : finrank K f.range = 2) :
      f.ker ≠ ⊥ := by
    intro h
    have hTotal := f.finrank_range_add_finrank_ker
    rw [hRank, h, finrank_bot, hdim] at hTotal
    omega
  have hmatch (t : p.matching e x y) :
      p.normalizeWord (p.readU p.q x) t.val.1.val =
        p.normalizeWord (p.readV p.r y) t.val.2.val :=
    (p.equal_visible05 x y hx hy hd hX hY _ _).mpr (funext (p.matched e x y t))
  let oneWord : ↥(p.darkᶜ) → K := 1
  haveI : Nonempty (↥(p.darkᶜ)) :=
    Fintype.card_pos_iff.mp (by rw [p.twelve_active len hd]; decide)
  have hOne : oneWord ≠ 0 := one_ne_zero
  have hpure := p.pure12 e x y hx hy hd hX hY
  have hXQ : X ≤ Q := by
    obtain ⟨a, ha, ha0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (kernel_ne_bot left hLeftRank)
    have hal : a.val.1 = 0 := LinearMap.mem_ker.mp ha
    obtain ⟨t, ht⟩ := a.property
    have htLeft : p.parameter e t.val.1.val = 0 :=
      (congrArg Prod.fst ht).trans hal
    obtain ⟨u, hu⟩ := p.expandE e t.val.1.property
    rw [htLeft, show p.readU e.t 0 = 0 from map_zero (p.readULin e.t), add_zero] at hu
    let w := p.normalizeWord (p.readV p.r y) t.val.2.val
    have hwQ : w ∈ Q := ⟨_, t.val.2.property, rfl⟩
    have hwX : w ∈ X := ⟨_, ⟨u, hu.symm⟩, hmatch t⟩
    have hNot : w ∉ K ∙ oneWord := by
      intro hw
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
      have hnorm : p.normalizeWord (p.readV p.r y) (p.readVLin p.r y) = oneWord := by
        funext i
        exact div_self (p.sees_active x y hx hy hd hX hY i.val i.property).2
      let z := t.val.2.val - c • p.readVLin p.r y
      have hzG : z ∈ p.spaceG e :=
        (p.spaceG e).sub_mem t.val.2.property
          ((p.spaceG e).smul_mem c (Submodule.mem_sup_left ⟨y, rfl⟩))
      have hzNorm : p.normalizeWord (p.readV p.r y) z = 0 := by
        change p.normalizeWord (p.readV p.r y) (t.val.2.val - c • p.readVLin p.r y) = 0
        rw [map_sub, map_smul, hnorm]
        exact sub_eq_zero.mpr hc.symm
      have hzProd := (p.equal_visible05 x y hx hy hd hX hY 0 z).mp
        ((map_zero _).trans hzNorm.symm)
      have hz : z = 0 := (p.three_injections e len allY x y hx hy hd hX hY).2
        z hzG (by simpa only [zero_mul] using hzProd.symm)
      have htRight : p.parameterV e t.val.2.val = 0 := by
        have hwEq := sub_eq_zero.mp (show t.val.2.val - c • p.readVLin p.r y = 0 from hz)
        rw [hwEq, map_smul, p.parameter_Y, smul_zero]
      apply ha0
      apply Subtype.ext
      exact Prod.ext hal ((congrArg Prod.snd ht).symm.trans htRight)
    have hDim : finrank K X ≤ 2 := (Submodule.finrank_map_le _ _).trans (p.rankX len).le
    exact le_of_common_word X Q oneWord w hOne
      hpure.1 (hpure.2.2.2.1 hpure.2.1) hwX hwQ hNot hDim
  have hYP : Y ≤ P := by
    obtain ⟨a, ha, ha0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (kernel_ne_bot right hRightRank)
    have har : a.val.2 = 0 := LinearMap.mem_ker.mp ha
    obtain ⟨t, ht⟩ := a.property
    have htRight : p.parameterV e t.val.2.val = 0 :=
      (congrArg Prod.snd ht).trans har
    obtain ⟨v, hv⟩ := p.expandG e t.val.2.property
    rw [htRight, show p.readV e.τ 0 = 0 from map_zero (p.readVLin e.τ), add_zero] at hv
    let w := p.normalizeWord (p.readU p.q x) t.val.1.val
    have hwP : w ∈ P := ⟨_, t.val.1.property, rfl⟩
    have hwY : w ∈ Y := ⟨_, ⟨v, hv.symm⟩, (hmatch t).symm⟩
    have hNot : w ∉ K ∙ oneWord := by
      intro hw
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
      have hnorm : p.normalizeWord (p.readU p.q x) (p.readULin p.q x) = oneWord := by
        funext i
        exact div_self (p.sees_active x y hx hy hd hX hY i.val i.property).1
      let z := t.val.1.val - c • p.readULin p.q x
      have hzE : z ∈ p.spaceE e :=
        (p.spaceE e).sub_mem t.val.1.property
          ((p.spaceE e).smul_mem c (Submodule.mem_sup_left ⟨x, rfl⟩))
      have hzNorm : p.normalizeWord (p.readU p.q x) z = 0 := by
        change p.normalizeWord (p.readU p.q x) (t.val.1.val - c • p.readULin p.q x) = 0
        rw [map_sub, map_smul, hnorm]
        exact sub_eq_zero.mpr hc.symm
      have hzProd := (p.equal_visible05 x y hx hy hd hX hY z 0).mp
        (hzNorm.trans (map_zero _).symm)
      have hz : z = 0 := (p.three_injections e len allY x y hx hy hd hX hY).1
        z hzE (by simpa only [mul_zero] using hzProd)
      have htLeft : p.parameter e t.val.1.val = 0 := by
        have hwEq := sub_eq_zero.mp (show t.val.1.val - c • p.readULin p.q x = 0 from hz)
        rw [hwEq, map_smul, p.parameter_X, smul_zero]
      apply ha0
      apply Subtype.ext
      exact Prod.ext ((congrArg Prod.fst ht).symm.trans htLeft) har
    have hDim : finrank K Y ≤ 2 := (Submodule.finrank_map_le _ _).trans (p.rankY len).le
    exact le_of_common_word Y P oneWord w hOne
      hpure.2.1 (hpure.2.2.1 hpure.1) hwY hwP hNot hDim
  exact ⟨le_inf hpure.2.2.1 hXQ, le_inf hYP hpure.2.2.2.1⟩

#print axioms shared_axes05

end Kernel21.D0.Pair
