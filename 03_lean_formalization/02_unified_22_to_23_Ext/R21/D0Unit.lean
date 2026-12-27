import R21.D0Axes

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem second_unit [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (x : Vec K) (hx : p.seesX x) :
    ∃ x' : Vec K, p.seesX x' ∧ p.normX x (p.readU p.q x') ∉ K ∙ (1 : p.joint → K) := by
  classical
  let L := K ∙ (1 : p.joint → K)
  have hn : ¬p.axisX x ≤ L := by
    intro h
    have hh := Submodule.finrank_mono h
    rw [p.axisX_rank len allY hd x hx] at hh
    have hb : finrank K L ≤ 1 := by
      by_cases hz : (1 : p.joint → K) = 0
      · unfold L
        rw [hz, Submodule.span_zero_singleton, finrank_bot]
        omega
      · exact (finrank_span_singleton hz).le
    omega
  obtain ⟨_, ⟨_, ⟨b,rfl⟩, rfl⟩, hb⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  let bad := fun i : p.activeX => -(p.readU p.q b i.val) / p.readU p.q x i.val
  obtain ⟨t, ht⟩ := (Set.finite_range bad).exists_notMem
  have he : p.readU p.q (b + t • x) = p.readU p.q b + t • p.readU p.q x := by
    change p.readULin p.q (b + t • x) = _
    rw [map_add, map_smul]
    rfl
  refine ⟨b + t • x, ?_, ?_⟩
  · intro i hi h0
    rw [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact ht ⟨⟨i,hi⟩, (div_eq_iff (hx i hi)).mpr (eq_neg_of_add_eq_zero_right h0).symm⟩
  · rw [he, map_add, map_smul, p.normX_unit x hx]
    intro h
    apply hb
    exact (L.add_mem_iff_left (L.smul_mem t (Submodule.mem_span_singleton_self _))).mp h

theorem ratio_axis_mult (x x' : Vec K) (hx : p.seesX x) (hx' : p.seesX x')
    (eq : p.axisX x = p.axisX x') :
    ∀ w ∈ p.axisX x, p.normX x (p.readU p.q x') * w ∈ p.axisX x := by
  intro w hw
  rw [eq] at hw
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hw
  refine ⟨_, ⟨u,rfl⟩, ?_⟩
  funext i
  let a := p.readU p.q x i.val
  let b := p.readU p.q x' i.val
  let c := p.readU p.q u i.val
  change c / a = b / a * (c / b)
  have hb : b ≠ 0 := hx' i.val i.property.1
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hb]

theorem shared_indicator [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hc : ∀ x' : Vec K, p.seesX x' → finrank K (p.projection e x' y).ker = 2) :
    ∃ s : Set p.joint, s.Nonempty ∧ sᶜ.Nonempty ∧
      coordinateProjection K s 1 ∈ p.axisX x ∧ coordinateProjection K sᶜ 1 ∈ p.axisX x ∧
      p.axisX x = p.axisY y := by
  classical
  obtain ⟨x', hx', hn⟩ := p.second_unit len allY hd x hx
  have h := p.common_axis e len allY hd x y hx hy (hc x hx)
  have h' := p.common_axis e len allY hd x' y hx' hy (hc x' hx')
  let f := p.normX x (p.readU p.q x')
  have hne : ∃ i j, f i ≠ f j := by
    by_contra! h0
    apply hn
    by_cases ht : Nonempty p.joint
    · obtain ⟨i⟩ := ht
      exact Submodule.mem_span_singleton.mpr ⟨f i, by funext j; simpa [f] using h0 i j⟩
    · change f ∈ K ∙ (1 : p.joint → K)
      have he : f = 0 := by funext i; exact (ht ⟨i⟩).elim
      exact he.symm ▸ Submodule.zero_mem _
  obtain ⟨i,j,hij⟩ := hne
  have hst := fiber_stable (p.axisX x) f (p.ratio_axis_mult x x' hx hx' (h.trans h'.symm)) (f i)
  have h1 : (1 : p.joint → K) ∈ p.axisX x := ⟨_,⟨x,rfl⟩,p.normX_unit x hx⟩
  exact ⟨{k | f k = f i}, ⟨i,rfl⟩, ⟨j,Ne.symm hij⟩, hst _ h1, coordinateProjection_compl_stable _ _ hst _ h1,h⟩

end Kernel21.D0.Pair