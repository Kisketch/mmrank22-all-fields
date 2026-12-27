import R21.D0Pieces

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem one_restrict (y : Vec K) (hy : p.sees y)
    {s : Set p.J} (hs : p.piece s) (hl : finrank K (p.rel s) = 1)
    {i : p.J} (hi : i ∈ s) (x : Vec K) (hx : p.readU p.q x i ≠ 0)
    {w : p.J → K} (hw : w ∈ p.spaceE e) :
    ∃ a : K, ∀ j ∈ s, w j = a * p.readU p.q x j := by
  classical
  let k := coordinateProjection K s (p.readV p.r y * p.readU p.q x)
  have hk : k ∈ p.rel s := p.E_cut e hs y _ (Submodule.mem_sup_left ⟨x, rfl⟩)
  have hk0 : k ≠ 0 := by
    intro h
    have hh := congrFun h i
    rw [show k = coordinateProjection K s (p.readV p.r y * p.readU p.q x) from rfl,
      coordinateProjection_apply, Set.indicator_of_mem hi, Pi.mul_apply] at hh
    exact mul_ne_zero (hy i (hs.1 hi)) hx hh
  have hle := (Submodule.span_singleton_le_iff_mem _ _).mpr hk
  have he := Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_singleton hk0).trans hl.symm)
  have hm := p.E_cut e hs y w hw
  rw [← he] at hm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨a, fun j hj => ?_⟩
  have h := congrFun ha j
  simp only [Pi.smul_apply, k, coordinateProjection_apply, Set.indicator_of_mem hj,
    Pi.mul_apply, smul_eq_mul] at h
  exact mul_left_cancel₀ (hy j (hs.1 hj)) (h.symm.trans (mul_left_comm _ _ _))

theorem Xpoint (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 2) {s : Set p.J} (hs : s ⊆ p.activeY) (hn : 3 ≤ s.ncard)
    (x : Vec K) (hx : p.seesX x) :
    ∃ i ∈ s, p.readU p.q x i ≠ 0 := by
  classical
  by_contra! h
  have hsub : s ⊆ p.onlyY s := by
    intro i hi
    exact ⟨hi, hs hi, fun hX => hx i hX (h i hi)⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hl := (p.single_limits len allY s).2
  omega

theorem little_compl (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 2) {s : Set p.J} (hs : p.piece s)
    (hl : finrank K (p.rel s) = 1) (hn : 3 ≤ s.ncard) :
    p.image sᶜ = ⊤ := by
  classical
  obtain ⟨i, hi, hxi⟩ := p.Xpoint len allY hd hs.1 hn x hx
  have hgen (u v : Vec K) : vecMulVec v u ∈ p.image sᶜ := by
    obtain ⟨a, ha⟩ := p.one_restrict e y hy hs hl hi x hxi
      (show p.readU e.t u ∈ p.spaceE e from Submodule.mem_sup_right ⟨u, rfl⟩)
    refine ⟨p.readU e.t u * p.readV e.τ v - a • (p.readU p.q x * p.readV e.τ v), ?_, ?_⟩
    · apply mem_coordinateSection.mpr
      refine ⟨Submodule.mem_top, ?_⟩
      intro j hj
      rw [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.mul_apply, ha j (by simpa using hj),
        smul_eq_mul, mul_assoc, sub_self]
    · rw [map_sub, map_smul, (p.four e u v).2.2.2, LinearMap.mem_ker.mp (p.four e x v).2.1,
        smul_zero, sub_zero]
  apply top_unique
  intro M _
  have h : M = ∑ i, vecMulVec (Pi.single i 1) (M i) := by
    ext i j
    simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ (fun i _ => hgen _ _)

theorem little_equal (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 2) (hr : finrank K p.relationsY = 4) {s : Set p.J}
    (hs : p.piece s) (hl : finrank K (p.rel s) = 1) (hn : 3 ≤ s.ncard) :
    s.ncard = 3 ∧ finrank K (p.image s) = 2 ∧ p.rel sᶜ = p.rel (p.activeY \ s) := by
  classical
  have h1 := (p.remove_rank hs (Set.Subset.refl p.activeY) hs.1).2
  change finrank K (p.rel p.activeY) = 4 at hr
  have h2 : finrank K (p.image sᶜ) + finrank K (p.rel sᶜ) = sᶜ.ncard := p.card_rel _
  have h3 : finrank K (p.image s) + finrank K (p.rel s) = s.ncard := p.card_rel _
  rw [p.little_compl e len allY x y hx hy hd hs hl hn, finrank_top,
    show finrank K (Mat K) = 9 by simp [Mat, Module.finrank_matrix]] at h2
  have h4 := s.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at h4
  have hle : p.rel (p.activeY \ s) ≤ p.rel sᶜ := by
    intro w hw
    obtain ⟨h, hz⟩ := mem_coordinateSection.mp hw
    exact mem_coordinateSection.mpr ⟨h, fun i hi => hz i (fun hi' => hi hi'.2)⟩
  have hlt := Submodule.finrank_mono hle
  exact ⟨by omega, by omega, (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm⟩

end Kernel21.D0.Pair