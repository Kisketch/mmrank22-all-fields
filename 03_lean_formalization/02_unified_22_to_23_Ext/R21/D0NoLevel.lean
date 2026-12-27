import R21.D0Indicator

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem level_minimum (len : Fintype.card I = 21) (y : Vec K) (hy : p.sees y)
    (hj : p.joint = p.activeY) (s : Set p.joint) (hs : s.Nonempty)
    (h : coordinateProjection K s 1 ∈ p.axisY y) :
    4 ≤ s.ncard := by
  obtain ⟨v, hv, he, _⟩ := p.axis_label y hy hj s hs h
  have hb := p.count_DY len v hv
  rwa [he, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective] at hb

theorem no_stable_R (len : Fintype.card I = 21) (cap : WPlanes d)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (s : Set p.joint) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (h1 : coordinateProjection K s 1 ∈ p.axisY y)
    (h2 : coordinateProjection K sᶜ 1 ∈ p.axisY y)
    (hst : ∀ w ∈ p.trueR x y, coordinateProjection K s w ∈ p.trueR x y)
    (hr : finrank K (p.image p.joint) ≤ 6) : False := by
  classical
  have hj := p.joint_Y hd hX
  let A : Set p.J := Subtype.val '' s
  let B : Set p.J := Subtype.val '' sᶜ
  have HA : p.piece A := by
    constructor
    · rintro _ ⟨i,_,rfl⟩
      exact i.property.2
    · intro w hw
      have hmem : w ∈ p.rel p.joint := by unfold rel; rw [hj]; exact hw
      have he := p.norm_restrict hx hy s hst w hmem
      have eq : p.rel p.joint = p.relationsY := congrArg (coordinateSection K p.synth.ker) hj
      rw [eq] at he
      exact he
  have HB : B ⊆ p.activeY := by
    rintro _ ⟨i,_,rfl⟩
    exact i.property.2
  have hab : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj',he⟩
    exact hj' ((Subtype.ext he : j = i).symm ▸ hi)
  have he : A ∪ B = p.joint := by
    unfold A B
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ, Subtype.range_coe]
  have hit := p.split_rank HA HB hab
  rw [he] at hit
  obtain ⟨v, hv, _, hA⟩ := p.axis_label y hy hj s hs h1
  obtain ⟨v',hv',_,hB⟩ := p.axis_label y hy hj sᶜ ht h2
  have ha := p.image_lower A v hv hA
  have hb := p.image_lower B v' hv' hB
  have hc := p.rest_small cap v hv A hA (by omega)
  have hc' := p.rest_small cap v' hv' B hB (by omega)
  have hcnt := p.joint_size len hd hY
  have hh := Set.ncard_union_eq hab (Set.toFinite _) (Set.toFinite _)
  rw [he] at hh
  omega

theorem D5_true_upper (len : Fintype.card I = 21)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    finrank K (p.trueR x y) ≤ 5 := by
  classical
  have hcard := p.joint_size len hd hY
  have h := p.card_rel p.joint
  change finrank K (p.image p.joint) + finrank K (p.rel p.joint) = _ at h
  have hlow : 6 ≤ finrank K (p.image p.joint) := by
    rw [p.joint_Y hd hX]
    exact p.graph_bound
  rw [p.true_rel_rank x y hx hy]
  omega

theorem stable_P [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I) (cap : WPlanes d)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (s : Set p.joint) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (h1 : coordinateProjection K s 1 ∈ p.axisY y)
    (h2 : coordinateProjection K sᶜ 1 ∈ p.axisY y) :
    ∀ w ∈ p.Pspace e x, coordinateProjection K s w ∈ p.Pspace e x := by
  classical
  let P := p.Pspace e x
  let R := p.trueR x y
  let f := coordinateProjection K s
  have hmul := p.y_true e x y (p.joint_Y hd hX)
  have hP : P ≤ R := by
    intro u hu
    have hunit : (1 : p.joint → K) ∈ p.axisY y := ⟨_, ⟨y,rfl⟩, p.normY_unit y hy⟩
    simpa only [mul_one] using hmul (Submodule.mul_mem_mul hu hunit)
  have hsub : P ⊔ P.map f ≤ R := by
    apply sup_le hP
    rintro _ ⟨w, hw, rfl⟩
    rw [show f w = w * coordinateProjection K s 1 from coordinateProjection_eq_mul _ _]
    exact hmul (Submodule.mul_mem_mul hw h1)
  intro u hu
  by_contra hn
  have hlt : P < P ⊔ P.map f := lt_of_le_of_ne le_sup_left (fun h =>
    hn (show f u ∈ P by rw [h]; exact Submodule.mem_sup_right ⟨u,hu,rfl⟩))
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  have hp : finrank K P = 4 := p.P_dim e len allY cap hd hY x hx
  have hr : finrank K R ≤ 5 := p.D5_true_upper len hd hX hY x y hx hy
  have hi := Submodule.finrank_mono hsub
  have he := Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  have hst : ∀ w ∈ R, f w ∈ R := by
    rw [← he]
    rintro w hw
    obtain ⟨a, ha, _, ⟨b,hb,rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
    have hf : f (f b) = f b := by
      ext i
      by_cases hi : i ∈ s <;> simp [f, hi]
    rw [map_add, hf]
    exact Submodule.mem_sup_right ⟨a+b, P.add_mem ha hb, map_add _ _ _⟩
  apply p.no_stable_R len cap hd hX hY x y hx hy s hs ht h1 h2 hst
  have hcard := p.joint_size len hd hY
  have h := p.card_rel p.joint
  change finrank K (p.image p.joint) + finrank K (p.rel p.joint) = _ at h
  have hR : finrank K R = finrank K (p.rel p.joint) := p.true_rel_rank x y hx hy
  omega

end Kernel21.D0.Pair