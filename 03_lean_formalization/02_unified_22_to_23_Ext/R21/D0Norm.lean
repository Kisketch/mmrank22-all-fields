import R21.D0Outside

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

def normRead (s : Set I) (z : I → K) : (I → K) →ₗ[K] (s → K) where
  toFun w i := w i.val / z i.val
  map_add' x y := by ext i; simp [add_div]
  map_smul' a x := by ext i; simp [mul_div_assoc]

theorem norm_dimension (s : Set I) (z : I → K) (hz : ∀ i ∈ s, z i ≠ 0)
    (L : Submodule K (I → K)) :
    finrank K (L.map (normRead s z)) + finrank K (coordinateSection K L sᶜ) = finrank K L := by
  classical
  let f := normRead s z
  have he : L ⊓ f.ker = coordinateSection K L sᶜ := by
    ext w
    rw [Submodule.mem_inf, LinearMap.mem_ker, mem_coordinateSection]
    constructor
    · rintro ⟨hw, hh⟩
      refine ⟨hw, fun i hi => ?_⟩
      have hi' : i ∈ s := by simpa using hi
      have hu : w i / z i = 0 := congrFun hh ⟨i, hi'⟩
      exact (div_eq_zero_iff.mp hu).resolve_right (hz i hi')
    · rintro ⟨hw, hh⟩
      refine ⟨hw, ?_⟩
      funext i
      change w i.val / z i.val = 0
      rw [hh _ (fun hn => hn i.property), zero_div]
  have h := (f.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq L,
    Submodule.map_comap_subtype, he] at h
  exact h

namespace Pair
variable {d : Alg K I} (p : Pair d) (e : p.Frame)

def Pspace (x : Vec K) := (p.spaceE e).map (normRead p.joint (p.readU p.q x))
def Qspace (y : Vec K) := (p.spaceG e).map (normRead p.joint (p.readV p.r y))
noncomputable def Kspace (x y : Vec K) :=
  p.synth.ker.map (normRead p.joint (p.readU p.q x * p.readV p.r y))
noncomputable def trueR (x y : Vec K) :=
  (p.rel p.joint).map (normRead p.joint (p.readU p.q x * p.readV p.r y))

theorem joint_size (len : Fintype.card I = 21) (hd : p.dark.ncard = 3)
    (hY : p.ZY.ncard = 4) : p.joint.ncard + p.ZX.ncard = 14 := by
  classical
  have he := congrArg Set.ncard p.labels
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at he
  have h := p.union_count hd
  have hc := p.joint.ncard_add_ncard_compl
  rw [he, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hc
  omega

theorem joint_preimage : {i : p.J | i.val ∈ p.ZX ∪ p.ZY} = p.jointᶜ := by
  ext i
  change i.val ∈ p.ZX ∪ p.ZY ↔ _
  rw [← p.labels]
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [← (Subtype.ext he : j = i)]
  · exact fun h => ⟨i, h, rfl⟩

theorem E_section :
    p.onSet e (p.ZX ∪ p.ZY) = coordinateSection K (p.spaceE e) p.jointᶜ := by
  unfold onSet
  rw [p.joint_preimage]

theorem P_dim [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I) (cap : WPlanes d)
    (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4) (x : Vec K) (hx : p.seesX x) :
    finrank K (p.Pspace e x) = 4 := by
  classical
  have hX : p.ZX.ncard ≤ 4 := by
    rw [← p.swap_Y, p.swap.count_Y]
    exact p.swap.holes_le_four allY
  have hc := p.union_count hd
  have hu := p.deletion e allY len (p.ZX ∪ p.ZY) (by omega)
  have hl : p.onSet e p.ZY ≤ p.onSet e (p.ZX ∪ p.ZY) := by
    intro w hw
    obtain ⟨hm, hz⟩ := mem_coordinateSection.mp hw
    exact mem_coordinateSection.mpr ⟨hm, fun i hi => hz i (fun h => hi (Or.inr h))⟩
  have hb := Submodule.finrank_mono hl
  rw [p.four_kernel e len hY (by rw [p.count_dark, hd]; decide) cap allY] at hb
  have he := norm_dimension p.joint (p.readU p.q x) (fun i hi => hx i hi.1) (p.spaceE e)
  rw [← p.E_section e, p.rankE e len] at he
  unfold Pspace
  omega

theorem K_dim [Infinite K] (e : p.Frame) (len : Fintype.card I = 21)
    (allY : EveryY K I) (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    finrank K (p.Kspace x y) = 6 := by
  classical
  have he := norm_dimension p.joint (p.readU p.q x * p.readV p.r y)
    (fun i hi => mul_ne_zero (hx i hi.1) (hy i hi.2)) p.synth.ker
  change finrank K (p.Kspace x y) + finrank K (p.rel p.jointᶜ) = finrank K p.synth.ker at he
  rw [(p.outside_basis e len allY cap hd hY).2, finrank_bot, add_zero, p.rank_kernel len] at he
  exact he

end Pair
end Kernel21.D0