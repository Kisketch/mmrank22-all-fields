import R21.D0Marked

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem cost_rel (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (s : Set p.joint) :
    finrank K (coordinateSection K (p.trueR x y) s) +
      finrank K (p.image (Subtype.val '' s)) ≤ s.ncard := by
  classical
  let U := Subtype.val '' s
  have hle : coordinateSection K (p.trueR x y) s ≤ (p.rel U).map (p.normXY x y) := by
    intro w hw
    obtain ⟨⟨z,hz,rfl⟩,hs⟩ := mem_coordinateSection.mp hw
    refine ⟨z,mem_coordinateSection.mpr ⟨(mem_coordinateSection.mp hz).1,?_⟩,rfl⟩
    intro i hi
    by_cases hj : i ∈ p.joint
    · have h0 := hs ⟨i,hj⟩ (fun h => hi ⟨⟨i,hj⟩,h,rfl⟩)
      exact (div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero (hx i hj.1) (hy i hj.2))
    · exact (mem_coordinateSection.mp hz).2 i hj
  have h := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  have hc : finrank K (p.image U) + finrank K (p.rel U) = s.ncard :=
    (p.card_rel U).trans (Set.ncard_image_of_injective _ Subtype.val_injective)
  rw [add_comm]
  exact (Nat.add_le_add_left h _).trans hc.le

theorem cost_X (cap : WPlanes d) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (u : Vec K) (hu : u ∉ K ∙ p.a) (h : ∀ i ∉ p.joint, p.readU p.q u i = 0)
    (s : Set p.joint)
    (hs : ∀ i, p.normX x (p.readU p.q u) i ≠ 0 → i ∈ s) :
    let r := finrank K (coordinateSection K (p.trueR x y) s)
    r + 3 ≤ s.ncard ∧ (r + 3 = s.ncard → s.ncard ≤ 4) := by
  classical
  let S := Subtype.val '' s
  have hsub (i : p.J) (hi : p.readU p.q u i ≠ 0) : i ∈ S := by
    have hj : i ∈ p.joint := Classical.byContradiction fun hn => hi (h _ hn)
    exact ⟨⟨i,hj⟩,hs _ (div_ne_zero hi (hx i hj.1)),rfl⟩
  have hb := p.X_size_lower S u hu hsub
  have hc := p.cost_rel x y hx hy s
  change _ + finrank K (p.image S) ≤ s.ncard at hc
  intro r
  unfold r
  refine ⟨by omega,fun he => ?_⟩
  have hle := p.rest_X cap u hu S hsub (by omega)
  rwa [show S.ncard = s.ncard from Set.ncard_image_of_injective _ Subtype.val_injective] at hle

theorem cost_Y (cap : WPlanes d) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (u : Vec K) (hu : u ∉ K ∙ p.z) (h : ∀ i ∉ p.joint, p.readV p.r u i = 0)
    (s : Set p.joint)
    (hs : ∀ i, p.normY y (p.readV p.r u) i ≠ 0 → i ∈ s) :
    let r := finrank K (coordinateSection K (p.trueR x y) s)
    r + 3 ≤ s.ncard ∧ (r + 3 = s.ncard → s.ncard ≤ 4) := by
  classical
  let S := Subtype.val '' s
  have hsub (i : p.J) (hi : p.readV p.r u i ≠ 0) : i ∈ S := by
    have hj : i ∈ p.joint := Classical.byContradiction fun hn => hi (h _ hn)
    exact ⟨⟨i,hj⟩,hs _ (div_ne_zero hi (hy i hj.2)),rfl⟩
  have hb := p.image_lower S u hu hsub
  have hc := p.cost_rel x y hx hy s
  change _ + finrank K (p.image S) ≤ s.ncard at hc
  intro r
  unfold r
  refine ⟨by omega,fun he => ?_⟩
  have hle := p.rest_small cap u hu S hsub (by omega)
  rwa [show S.ncard = s.ncard from Set.ncard_image_of_injective _ Subtype.val_injective] at hle

end Kernel21.D0.Pair