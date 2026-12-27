import R21.D333PureDims
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem equal_active_iff (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (u v : p.J → K) :
    p.normalizeWord (p.readU p.q x) u = p.normalizeWord (p.readV p.r y) v ↔
    u * p.readV p.r y = p.readU p.q x * v := by
  have hh := p.sees_active x y hx hy hd hX hY
  constructor
  · intro he
    funext i
    rw [Pi.mul_apply,Pi.mul_apply,mul_comm (p.readU p.q x i)]
    by_cases hi : i ∈ p.dark
    · rw [hi.1 x,p.invisible hi.2 y,mul_zero,mul_zero]
    exact (div_eq_div_iff (hh i hi).1 (hh i hi).2).mp (congrFun he ⟨i,hi⟩)
  · intro he
    funext i
    apply (div_eq_div_iff (hh i.val i.property).1 (hh i.val i.property).2).mpr
    simpa only [Pi.mul_apply,mul_comm (p.readU p.q x i.val)] using congrFun he i.val

theorem pure_intersection (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
    let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
    finrank K (X ⊓ Y : Submodule K (↥(p.darkᶜ) → K)) = finrank K (p.projection e x y).ker := by
  intro X Y
  letI : AddCommGroup ↥(p.matching e x y) := inferInstance
  letI : AddCommGroup ↥(p.projection e x y).ker := inferInstance
  let f := (p.normalizeWord (p.readU p.q x)).comp (p.pureRead e x y)
  have heq : f.range = X ⊓ Y := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      have h0 := LinearMap.mem_ker.mp z.property
      have hu0 : p.parameter e z.val.val.1.val = 0 := congrArg Prod.fst h0
      have hv0 : p.parameterV e z.val.val.2.val = 0 := congrArg Prod.snd h0
      obtain ⟨u,hu⟩ := p.expandE e z.val.val.1.property
      obtain ⟨v,hv⟩ := p.expandG e z.val.val.2.property
      rw [hu0, show p.readU e.t 0 = 0 from map_zero (p.readULin e.t),add_zero] at hu
      rw [hv0, show p.readV e.τ 0 = 0 from map_zero (p.readVLin e.τ),add_zero] at hv
      refine ⟨⟨_,⟨u,hu.symm⟩,rfl⟩,⟨_,⟨v,hv.symm⟩,?_⟩⟩
      symm
      apply (p.equal_active_iff x y hx hy hd hX hY _ _).mpr
      exact funext (p.matched e x y z.val)
    · rintro ⟨⟨_,⟨u,rfl⟩,rfl⟩,⟨_,⟨v,rfl⟩,he⟩⟩
      let t : p.spaceE e × p.spaceG e :=
        (⟨p.readU p.q u,Submodule.mem_sup_left ⟨u,rfl⟩⟩,⟨p.readV p.r v,Submodule.mem_sup_left ⟨v,rfl⟩⟩)
      have ht : t ∈ p.matching e x y :=
        sub_eq_zero.mpr ((p.equal_active_iff x y hx hy hd hX hY _ _).mp he.symm)
      have hk : (⟨t,ht⟩ : p.matching e x y) ∈ (p.projection e x y).ker := by
        apply LinearMap.mem_ker.mpr
        exact Prod.ext (p.parameter_X e u) (p.parameter_Y e v)
      exact ⟨⟨⟨t,ht⟩,hk⟩,rfl⟩
  rw [← heq]
  apply LinearMap.finrank_range_of_inj
  have hi : f.ker = ⊥ → Function.Injective f := LinearMap.ker_eq_bot.mp
  apply hi
  apply eq_bot_iff.mpr
  intro z hz
  have he : p.normalizeWord (p.readU p.q x) z.val.val.1.val =
      p.normalizeWord (p.readV p.r y) z.val.val.2.val :=
    (p.equal_active_iff x y hx hy hd hX hY _ _).mpr (funext (p.matched e x y z.val))
  have hu : p.normalizeWord (p.readU p.q x) z.val.val.1.val = 0 := hz
  have hv := he.symm.trans hu
  obtain ⟨hl,hr⟩ := p.three_injections e len allY x y hx hy hd hX hY
  change z = 0
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply hl _ z.val.val.1.property
    have h := (p.equal_active_iff x y hx hy hd hX hY _ 0).mp (hu.trans (map_zero _).symm)
    simpa using h
  · apply Subtype.ext
    apply hr _ z.val.val.2.property
    have h := (p.equal_active_iff x y hx hy hd hX hY 0 _).mp ((map_zero _).trans hv.symm)
    simpa using h.symm

#print axioms pure_intersection
end Kernel21.D0.Pair
