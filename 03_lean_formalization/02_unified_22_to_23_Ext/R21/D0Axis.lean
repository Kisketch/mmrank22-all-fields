import R21.D0Little

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem single_nonzero (hn : (p.singleN e).range = p.block p.singleX)
    {i : p.J} (hi : i ∈ p.singleX) : ∃ v, p.readV e.τ v i ≠ 0 := by
  classical
  have hmem : Pi.single i 1 ∈ (p.singleN e).range := by
    rw [hn]
    apply mem_coordinateSection.mpr
    refine ⟨Submodule.mem_top, fun j hj => ?_⟩
    exact Pi.single_eq_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hi)) _
  obtain ⟨v, hv⟩ := hmem
  have h := congrFun hv i
  change coordinateProjection K p.singleX (p.readV e.τ v) i = _ at h
  rw [coordinateProjection_apply, Set.indicator_of_mem hi, Pi.single_eq_same] at h
  exact ⟨v, by rw [h]; exact one_ne_zero⟩

theorem little_axis (e : p.Frame) (hn : (p.singleN e).range = p.block p.singleX)
    {s : Set p.J} (hr : p.rel sᶜ = p.rel (p.activeY \ s))
    (u : Vec K) (hu : ∀ i ∈ s, p.readU p.q u i = 0) :
    ∀ i ∈ p.singleX, p.readU p.q u i = 0 := by
  intro i hi
  obtain ⟨v, hv⟩ := p.single_nonzero e hn hi
  have h : p.readU p.q u * p.readV e.τ v ∈ p.rel sᶜ := by
    refine mem_coordinateSection.mpr ⟨(p.four e u v).2.1, ?_⟩
    intro j hj
    rw [Pi.mul_apply, hu j (by simpa using hj), zero_mul]
  rw [hr] at h
  have hz := (mem_coordinateSection.mp h).2 i (fun h => hi.2 h.1)
  exact (mul_eq_zero.mp hz).resolve_right hv

theorem one_axis (e : p.Frame) (len : Fintype.card I = 21)
    (allY : EveryY K I) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 2) (hr : finrank K p.relationsY = 4)
    (hn : (p.singleN e).range = p.block p.singleX)
    {s : Set p.J} (hs : p.piece s) (hl : finrank K (p.rel s) = 1) (h3 : 3 ≤ s.ncard)
    {i : p.J} (hi : i ∈ p.singleX) (u : Vec K) (hu : p.readU p.q u i = 0) :
    ∀ j ∈ s, p.readU p.q u j = 0 := by
  classical
  have he := (p.little_equal e len allY x y hx hy hd hr hs hl h3).2.2
  obtain ⟨k, hk, hxk⟩ := p.Xpoint len allY hd hs.1 h3 x hx
  obtain ⟨a, ha⟩ := p.one_restrict e y hy hs hl hk x hxk
    (show p.readU p.q u ∈ p.spaceE e from Submodule.mem_sup_left ⟨u, rfl⟩)
  have hzero (j : p.J) : p.readU p.q (u - a • x) j = p.readU p.q u j - a * p.readU p.q x j := by
    change p.readULin p.q (u - a • x) j = _
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
    rfl
  have h := p.little_axis e hn he (u - a • x)
    (fun j hj => by rw [hzero, ha j hj, sub_self]) i hi
  rw [hzero, hu, zero_sub, neg_eq_zero] at h
  have h0 := (mul_eq_zero.mp h).resolve_right (hx i hi.1)
  exact fun j hj => by rw [ha j hj, h0, zero_mul]

theorem direction_away (i : p.J) : ∃ u : Vec K, u ∉ K ∙ p.a ∧ p.readU p.q u i = 0 := by
  classical
  let f : Vec K →ₗ[K] K := (LinearMap.proj i).comp (p.readULin p.q)
  have ht := f.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le f.range
  rw [Module.finrank_self] at hl
  rw [Module.finrank_pi, Fintype.card_fin] at ht
  by_contra! hn
  have hsub : f.ker ≤ K ∙ p.a := by
    intro u hu
    by_contra h
    exact hn u h hu
  have hb := Submodule.finrank_mono hsub
  rw [finrank_span_singleton p.ha] at hb
  omega

end Kernel21.D0.Pair