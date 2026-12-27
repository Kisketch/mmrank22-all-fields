import R21.D0Pencil

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

def Flexible (X Y P Q : Submodule K (J → K)) : Prop :=
  ∀ u ∈ X, ∃ S : Set K, S.Finite ∧ ∀ c ∉ S,
    (∃ w ∈ Q, (u - c • (1 : J → K)) * w = u) ∨
      (∀ v ∈ Y, (u - c • (1 : J → K)) * v ∈ P)

theorem vary_axis [Infinite K] (X Y P Q : Submodule K (J → K))
    (ha : Flexible X Y P Q) (hb : Flexible Y X Q P) (hY : Y ≤ P)
    (u : J → K) (hu : u ∈ X) (hn : u ∉ Q) (v : J → K) (hv : v ∈ Y) :
    u*v ∈ P ∧ v*v ∈ P := by
  classical
  constructor
  · obtain ⟨S,hs,hh⟩ := ha u hu
    obtain ⟨c,hc⟩ := (hs.union (finite_pencil u u Q hn)).exists_notMem
    have he := (hh c (fun h => hc (Or.inl h))).resolve_left (fun h => hc (Or.inr h))
    have h := P.add_mem (he v hv) (P.smul_mem c (hY hv))
    rwa [sub_mul, smul_mul_assoc,one_mul,sub_add_cancel] at h
  · by_contra h
    obtain ⟨S,hs,hh⟩ := hb v hv
    obtain ⟨c,hc⟩ := ((hs.union (finite_avoid P v (hY hv) h)).union (finite_affine v u Q hn)).exists_notMem
    rcases hh c (fun h => hc (Or.inl (Or.inl h))) with h0|h0
    · exact hc (Or.inl (Or.inr h0))
    · exact hc (Or.inr (h0 u hu))

namespace Pair
variable {I : Type*} [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem either_read [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    p.axisX x ≤ p.Qspace e y ∨ p.axisY y ≤ p.Pspace e x := by
  classical
  rcases p.delta_three_dimensions e len allY x y hx hy hd with ⟨h4,_⟩|⟨_,hc⟩
  · obtain ⟨C,hP,hQ,hA,hB,hR,_⟩ := p.realize_double e len allY cap hd hX hY x y hx hy
    have hr := p.true_relations_D4 e len allY x y hx hy h4 hd hY
    have ht := C.either_axis (by rw [hR];omega)
    rwa [hA,hB,hP,hQ] at ht
  · exact Or.inl ((p.common_axis e len allY hd x y hx hy hc).le.trans (p.axisY_le e y))

theorem flexible_X [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    Flexible (p.axisX x) (p.axisY y) (p.Pspace e x) (p.Qspace e y) := by
  classical
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  let bad := fun i : p.activeX => p.readU p.q u i.val / p.readU p.q x i.val
  refine ⟨Set.range bad, Set.finite_range bad, ?_⟩
  intro c hc
  let x' := u - c • x
  have he : p.readU p.q x' = p.readU p.q u - c • p.readU p.q x := by
    change p.readULin p.q (u-c • x) = _
    rw [map_sub,map_smul]
    rfl
  have h' : p.seesX x' := by
    intro i hi h0
    rw [he,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at h0
    exact hc ⟨⟨i,hi⟩,(div_eq_iff (hx _ hi)).mpr h0⟩
  let a := p.normX x (p.readU p.q u) - c • (1 : p.joint → K)
  have scale (w : p.J → K) : a * p.normX x' w = p.normX x w := by
    have hmul : a = p.normX x (p.readU p.q x') := by
      rw [he,map_sub,map_smul,p.normX_unit x hx]
    rw [hmul]
    funext i
    change p.readU p.q x' i.val / p.readU p.q x i.val * (w i.val / p.readU p.q x' i.val) =
      w i.val / p.readU p.q x i.val
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (h' _ i.property.1)]
  rcases p.either_read e len allY cap hd hX hY x' y h' hy with h|h
  · exact Or.inl ⟨p.normX x' (p.readU p.q u),h ⟨_,⟨u,rfl⟩,rfl⟩,scale _⟩
  · right
    intro v hv
    obtain ⟨w,hw,rfl⟩ := h hv
    exact ⟨_,hw,(scale w).symm⟩

theorem flexible_Y [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    Flexible (p.axisY y) (p.axisX x) (p.Qspace e y) (p.Pspace e x) := by
  classical
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  let bad := fun i : p.activeY => p.readV p.r u i.val / p.readV p.r y i.val
  refine ⟨Set.range bad, Set.finite_range bad, ?_⟩
  intro c hc
  let y' := u - c • y
  have he : p.readV p.r y' = p.readV p.r u - c • p.readV p.r y := by
    change p.readVLin p.r (u-c • y) = _
    rw [map_sub,map_smul]
    rfl
  have h' : p.sees y' := by
    intro i hi h0
    rw [he,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at h0
    exact hc ⟨⟨i,hi⟩,(div_eq_iff (hy _ hi)).mpr h0⟩
  let a := p.normY y (p.readV p.r u) - c • (1 : p.joint → K)
  have scale (w : p.J → K) : a * p.normY y' w = p.normY y w := by
    have hmul : a = p.normY y (p.readV p.r y') := by
      rw [he,map_sub,map_smul,p.normY_unit y hy]
    rw [hmul]
    funext i
    change p.readV p.r y' i.val / p.readV p.r y i.val * (w i.val / p.readV p.r y' i.val) =
      w i.val / p.readV p.r y i.val
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (h' _ i.property.2)]
  rcases p.either_read e len allY cap hd hX hY x y' hx h' with h|h
  · right
    intro v hv
    obtain ⟨w,hw,rfl⟩ := h hv
    exact ⟨_,hw,(scale w).symm⟩
  · exact Or.inl ⟨p.normY y' (p.readV p.r u),h ⟨_,⟨u,rfl⟩,rfl⟩,scale _⟩

end Pair
end Kernel21.D0

#print axioms Kernel21.D0.vary_axis
#print axioms Kernel21.D0.Pair.flexible_X
#print axioms Kernel21.D0.Pair.flexible_Y
