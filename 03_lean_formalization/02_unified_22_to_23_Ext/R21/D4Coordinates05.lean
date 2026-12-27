import R21.D4Full05b

set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I}
  (p : Pair d) (e : p.Frame)

theorem coordinate_extensions05 (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    ∃ A C : (↥(p.darkᶜ) → K) →ₗ[K] Vec K,
      (∀ w ∈ p.spaceE e, A (p.normalizeWord (p.readU p.q x) w) = p.parameter e w) ∧
      (∀ z ∈ p.spaceG e, C (p.normalizeWord (p.readV p.r y) z) = p.parameterV e z) := by
  classical
  let normU := p.normalizeWord (p.readU p.q x)
  let normV := p.normalizeWord (p.readV p.r y)
  let restrictedU := normU.domRestrict (p.spaceE e)
  let restrictedV := normV.domRestrict (p.spaceG e)
  obtain ⟨leftZero, rightZero⟩ := p.three_injections e len allY x y hx hy hd hX hY
  have injectiveU : Function.Injective restrictedU := by
    intro a b hab
    apply Subtype.ext
    apply sub_eq_zero.mp
    have diffZero : normU (a.val - b.val) = 0 := by
      change normU a.val = normU b.val at hab
      rw [map_sub, hab, sub_self]
    have productZero := (p.equal_visible05 x y hx hy hd hX hY (a.val - b.val) 0).mp
      (diffZero.trans (map_zero normV).symm)
    exact leftZero _ ((p.spaceE e).sub_mem a.property b.property)
      (by simpa only [mul_zero] using productZero)
  have injectiveV : Function.Injective restrictedV := by
    intro a b hab
    apply Subtype.ext
    apply sub_eq_zero.mp
    have diffZero : normV (a.val - b.val) = 0 := by
      change normV a.val = normV b.val at hab
      rw [map_sub, hab, sub_self]
    have productZero := (p.equal_visible05 x y hx hy hd hX hY 0 (a.val - b.val)).mp
      ((map_zero normU).trans diffZero.symm)
    exact rightZero _ ((p.spaceG e).sub_mem a.property b.property)
      (by simpa only [zero_mul] using productZero.symm)
  obtain ⟨retractU, hRetractU⟩ :=
    restrictedU.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injectiveU)
  obtain ⟨retractV, hRetractV⟩ :=
    restrictedV.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injectiveV)
  refine ⟨((p.parameter e).domRestrict (p.spaceE e)).comp retractU,
    ((p.parameterV e).domRestrict (p.spaceG e)).comp retractV, ?_, ?_⟩
  · intro w hw
    let word : p.spaceE e := ⟨w, hw⟩
    change (p.parameter e) ((retractU (restrictedU word)).val) = p.parameter e w
    rw [← LinearMap.comp_apply retractU restrictedU, hRetractU, LinearMap.id_apply]
  · intro z hz
    let word : p.spaceG e := ⟨z, hz⟩
    change (p.parameterV e) ((retractV (restrictedV word)).val) = p.parameterV e z
    rw [← LinearMap.comp_apply retractV restrictedV, hRetractV, LinearMap.id_apply]

#print axioms coordinate_extensions05

end Kernel21.D0.Pair
