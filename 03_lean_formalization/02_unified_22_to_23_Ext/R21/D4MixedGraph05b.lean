import R21.D4Full05b

set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I}
  (p : Pair d) (e : p.Frame)

theorem mixed_projection_graph_sup (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (hLeft : finrank K ((LinearMap.fst K (Vec K) (Vec K)).comp
      (p.projection e x y).range.subtype).range = 3)
    (hRight : finrank K ((LinearMap.snd K (Vec K) (Vec K)).comp
      (p.projection e x y).range.subtype).range = 2) :
    let M := (p.projection e x y).range
    let P := p.left12 e x
    let Q := p.right12 e y
    let D := P ⊓ Q
    let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
    let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
    (∃ B : Vec K →ₗ[K] Vec K, ∀ a ∈ M, a.2 = B a.1) ∧
      P = D ⊔ X ∧ Y ≤ P := by
  classical
  intro M P Q D X Y
  let left : M →ₗ[K] Vec K := (LinearMap.fst K (Vec K) (Vec K)).comp M.subtype
  let right : M →ₗ[K] Vec K := (LinearMap.snd K (Vec K) (Vec K)).comp M.subtype
  have hVec : finrank K (Vec K) = 3 := by
    change finrank K (Fin 3 → K) = 3
    rw [Module.finrank_pi, Fintype.card_fin]
  have hdim : finrank K M = finrank K (Vec K) :=
    (p.projected_exact e len allY x y hx hy (Or.inr hd)).trans hVec.symm
  have hleft : Function.Surjective left := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top, hVec]
    exact hLeft
  have hmatch (t : p.matching e x y) :
      p.normalizeWord (p.readU p.q x) t.val.1.val =
        p.normalizeWord (p.readV p.r y) t.val.2.val :=
    (p.equal_visible05 x y hx hy hd hX hY _ _).mpr (funext (p.matched e x y t))
  let leftEquiv : M ≃ₗ[K] Vec K :=
    LinearEquiv.ofBijective left
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := left)).mpr
        hleft, hleft⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨right.comp leftEquiv.symm.toLinearMap, ?_⟩
    intro a ha
    let b : M := ⟨a, ha⟩
    change right b = right (leftEquiv.symm (leftEquiv b))
    rw [LinearEquiv.symm_apply_apply]
  · apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, ha⟩ := hleft (p.parameter e w)
      obtain ⟨t, ht⟩ := a.property
      have hparam : p.parameter e t.val.1.val = p.parameter e w :=
        (congrArg Prod.fst ht).trans ha
      have hdiff : w - t.val.1.val ∈ p.spaceE e := Submodule.sub_mem _ hw t.val.1.property
      have hz : p.parameter e (w - t.val.1.val) = 0 := by
        rw [map_sub, hparam, sub_self]
      obtain ⟨u, hu⟩ := p.expandE e hdiff
      rw [hz, show p.readU e.t 0 = 0 from map_zero (p.readULin e.t), add_zero] at hu
      have hcommon : p.normalizeWord (p.readU p.q x) t.val.1.val ∈ D :=
        ⟨⟨_, t.val.1.property, rfl⟩, ⟨_, t.val.2.property, (hmatch t).symm⟩⟩
      have hpure : p.normalizeWord (p.readU p.q x) (w - t.val.1.val) ∈ X :=
        ⟨_, ⟨u, hu.symm⟩, rfl⟩
      refine Submodule.mem_sup.mpr ⟨_, hcommon, _, hpure, ?_⟩
      rw [← map_add, add_comm t.val.1.val, sub_add_cancel]
    · exact sup_le inf_le_left (Submodule.map_mono le_sup_left)
  · let oneWord : ↥(p.darkᶜ) → K := 1
    let C : Submodule K (↥(p.darkᶜ) → K) := Submodule.span K {oneWord}
    have hpure := p.pure12 e x y hx hy hd hX hY
    have hOneY : oneWord ∈ Y := hpure.2.1
    have hOneP : oneWord ∈ P := hpure.2.2.1 hpure.1
    have hker : right.ker ≠ ⊥ := by
      intro h
      have hRank := right.finrank_range_add_finrank_ker
      change finrank K right.range = 2 at hRight
      rw [hRight, h, finrank_bot, hdim, hVec] at hRank
      omega
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have har : a.val.2 = 0 := LinearMap.mem_ker.mp ha
    obtain ⟨t, ht⟩ := a.property
    have htRight : p.parameterV e t.val.2.val = 0 :=
      (congrArg Prod.snd ht).trans har
    obtain ⟨v, hv⟩ := p.expandG e t.val.2.property
    rw [htRight, show p.readV e.τ 0 = 0 from map_zero (p.readVLin e.τ), add_zero] at hv
    let w := p.normalizeWord (p.readU p.q x) t.val.1.val
    have hwP : w ∈ P := ⟨_, t.val.1.property, rfl⟩
    have hwY : w ∈ Y := ⟨_, ⟨v, hv.symm⟩, (hmatch t).symm⟩
    have hwn : w ∉ C := by
      intro hw
      change w ∈ Submodule.span K {oneWord} at hw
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
    haveI : Nonempty (↥(p.darkᶜ)) :=
      Fintype.card_pos_iff.mp (by rw [p.twelve_active len hd]; decide)
    have hC : C ≤ Y ⊓ P := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hOneY, hOneP⟩
    have hClt : C < Y ⊓ P := by
      apply lt_of_le_of_ne hC
      intro h
      apply hwn
      rw [h]
      exact ⟨hwY, hwP⟩
    have hLower := Submodule.finrank_lt_finrank_of_lt hClt
    change finrank K (Submodule.span K {oneWord}) < finrank K ↥(Y ⊓ P) at hLower
    rw [finrank_span_singleton (one_ne_zero : oneWord ≠ 0)] at hLower
    have hUpper := Submodule.finrank_mono (show Y ⊓ P ≤ Y from inf_le_left)
    have hYdim : finrank K Y ≤ 2 := (Submodule.finrank_map_le _ _).trans (p.rankY len).le
    have hEq : Y ⊓ P = Y := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    rw [← hEq]
    exact inf_le_right

#print axioms mixed_projection_graph_sup

end Kernel21.D0.Pair
