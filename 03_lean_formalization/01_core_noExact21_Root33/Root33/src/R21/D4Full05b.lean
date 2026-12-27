import R21.D333Algebra2

set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I}
  (p : Pair d) (e : p.Frame)

theorem equal_visible05 (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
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

theorem full_projection_graph_sup (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (hLeft : finrank K ((LinearMap.fst K (Vec K) (Vec K)).comp
      (p.projection e x y).range.subtype).range = 3)
    (hRight : finrank K ((LinearMap.snd K (Vec K) (Vec K)).comp
      (p.projection e x y).range.subtype).range = 3) :
    let M := (p.projection e x y).range
    let P := p.left12 e x
    let Q := p.right12 e y
    let D := P ⊓ Q
    let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
    let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
    (∃ B : Vec K ≃ₗ[K] Vec K, ∀ a ∈ M, a.2 = B a.1) ∧
      P = D ⊔ X ∧ Q = D ⊔ Y := by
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
  have hright : Function.Surjective right := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top, hVec]
    exact hRight
  have hmatch (t : p.matching e x y) :
      p.normalizeWord (p.readU p.q x) t.val.1.val =
        p.normalizeWord (p.readV p.r y) t.val.2.val :=
    (p.equal_visible05 x y hx hy hd hX hY _ _).mpr (funext (p.matched e x y t))
  let leftEquiv : M ≃ₗ[K] Vec K :=
    LinearEquiv.ofBijective left
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := left)).mpr
        hleft, hleft⟩
  let rightEquiv : M ≃ₗ[K] Vec K :=
    LinearEquiv.ofBijective right
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := right)).mpr
        hright, hright⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨leftEquiv.symm.trans rightEquiv, ?_⟩
    intro a ha
    let b : M := ⟨a, ha⟩
    change rightEquiv b = rightEquiv (leftEquiv.symm (leftEquiv b))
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
  · apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, ha⟩ := hright (p.parameterV e w)
      obtain ⟨t, ht⟩ := a.property
      have hparam : p.parameterV e t.val.2.val = p.parameterV e w :=
        (congrArg Prod.snd ht).trans ha
      have hdiff : w - t.val.2.val ∈ p.spaceG e := Submodule.sub_mem _ hw t.val.2.property
      have hz : p.parameterV e (w - t.val.2.val) = 0 := by
        rw [map_sub, hparam, sub_self]
      obtain ⟨v, hv⟩ := p.expandG e hdiff
      rw [hz, show p.readV e.τ 0 = 0 from map_zero (p.readVLin e.τ), add_zero] at hv
      have hcommon : p.normalizeWord (p.readV p.r y) t.val.2.val ∈ D :=
        ⟨⟨_, t.val.1.property, hmatch t⟩, ⟨_, t.val.2.property, rfl⟩⟩
      have hpure : p.normalizeWord (p.readV p.r y) (w - t.val.2.val) ∈ Y :=
        ⟨_, ⟨v, hv.symm⟩, rfl⟩
      refine Submodule.mem_sup.mpr ⟨_, hcommon, _, hpure, ?_⟩
      rw [← map_add, add_comm t.val.2.val, sub_add_cancel]
    · exact sup_le inf_le_right (Submodule.map_mono le_sup_left)

#print axioms full_projection_graph_sup

end Kernel21.D0.Pair

