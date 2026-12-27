import R21.D0SpaceG

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem full_column (S : Set I) (hq : fixedColumnSpace (Q := Fin 3) p.q ≤
    Submodule.span K (d.V '' S)) (w : p.onSet e S) (hn : p.parameter e w.val ≠ 0) :
    fixedColumnSpace (Q := Fin 3) e.t ≤ Submodule.span K (d.V '' S) := by
  classical
  let u := p.parameter e w.val
  obtain ⟨c, hc⟩ := exists_dotProduct_eq_one u hn
  rw [dotProduct_comm] at hc
  obtain ⟨hm, hz⟩ := mem_coordinateSection.mp w.property
  obtain ⟨x, hx⟩ := p.expandE e hm
  let A := vecMulVec p.q x + vecMulVec e.t u
  rintro _ ⟨y, rfl⟩
  have hq' (v : Vec K) : vecMulVec p.q v ∈ Submodule.span K (d.V '' S) := hq ⟨v, rfl⟩
  have h : A * vecMulVec c y ∈ Submodule.span K (d.V '' S) := by
    rw [d.rotate.rotate.exact_formula, Coefficients.evaluate]
    apply Submodule.sum_mem
    intro i _
    change (trace (d.W i * vecMulVec c y) * trace (d.U i * A)) • d.V i ∈ _
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    by_cases hf : i ∈ p.F
    · apply Submodule.smul_mem
      apply hq
      rw [← p.pureF]
      exact Submodule.subset_span ⟨i, hf, rfl⟩
    have he : trace (d.U i * A) = 0 := by
      unfold A
      rw [Matrix.mul_add, Matrix.trace_add]
      by_cases hh : i ∈ p.H
      · rw [p.vanishH hh _ _ p.orth, p.vanishH hh _ _ e.rt, add_zero]
      let j : p.J := ⟨i, fun h' => h'.elim hf hh⟩
      have hzero := hz j hi
      rw [hx] at hzero
      exact hzero
    rw [he, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  unfold A at h
  rw [Matrix.add_mul, outer_mul, outer_mul, hc, one_smul] at h
  have h' := Submodule.sub_mem (Submodule.span K (d.V '' S)) h
    (Submodule.smul_mem _ (x ⬝ᵥ c) (hq' y))
  rw [add_sub_cancel_left] at h'
  exact h'

theorem exclusive (S : Set I) (hs : S.ncard ≤ 5) (w : p.onSet e S)
    (hn : p.parameter e w.val ≠ 0) (x : Vec K) (hx : p.DX x ⊆ S) : x ∈ K ∙ p.a := by
  classical
  by_contra hu
  have hq := (p.column_DX x hu).trans (Submodule.span_mono (Set.image_mono (f := d.V) hx))
  have ht := p.full_column e S hq w hn
  have hd : Disjoint (fixedColumnSpace (Q := Fin 3) e.t) (fixedColumnSpace (Q := Fin 3) p.q) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ ⟨y, he⟩
    change vecMulVec p.q y = vecMulVec e.t v at he
    have hh := congrArg (fun B : Mat K => e.τ ᵥ* B) he
    change e.τ ᵥ* vecMulVec p.q y = e.τ ᵥ* vecMulVec e.t v at hh
    rw [vecMul_vecMulVec, vecMul_vecMulVec, e.τq, zero_smul, e.τt, one_smul] at hh
    change vecMulVec e.t v = 0
    rw [← hh]
    simp
  have ht0 : e.t ≠ 0 := by
    intro he
    have h := e.τt
    rw [he, dotProduct_zero] at h
    exact zero_ne_one h
  have hb := (Submodule.finrank_mono (sup_le ht hq)).trans
    ((d.rotate.finrank_span_coefficients_le_ncard S).trans hs)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (fixedColumnSpace (Q := Fin 3) e.t)
    (fixedColumnSpace (Q := Fin 3) p.q)
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_fixedColumnSpace ht0, finrank_fixedColumnSpace p.hq,
    Fintype.card_fin] at hr
  exact (by decide : ¬ (3 : ℕ) + 3 ≤ 5) (hr.ge.trans hb)

theorem deletion (allY : EveryY K I) (len : Fintype.card I = 21) (S : Set I) (hs : S.ncard ≤ 5) :
    finrank K (p.onSet e S) ≤ 1 := by
  classical
  by_cases h : ∃ w : p.onSet e S, p.parameter e w.val ≠ 0
  · obtain ⟨w, hn⟩ := h
    have hi : Function.Injective ((p.parameter e).domRestrict (p.onSet e S)) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      change p.parameter e y.val = 0 at hy
      obtain ⟨hm, hz⟩ := mem_coordinateSection.mp y.property
      obtain ⟨x, hx⟩ := p.expandE e hm
      have z : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
      rw [hy, z, add_zero] at hx
      have hsub : p.DX x ⊆ S := by
        intro i hi
        by_contra hh
        have he := hz ⟨i, hi.1⟩ hh
        rw [hx] at he
        exact hi.2 he
      have hu := p.exclusive e S hs w hn x hsub
      rw [← p.kerX len] at hu
      exact Subtype.ext (hx.trans (LinearMap.mem_ker.mp hu))
    have hb := p.massE e S
    rw [LinearMap.finrank_range_of_inj hi] at hb
    omega
  · push Not at h
    have hl : p.onSet e S ≤ (p.readULin p.q).range := by
      intro w hw
      obtain ⟨x, hx⟩ := p.expandE e (mem_coordinateSection.mp hw).1
      have z : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
      have hy : p.parameter e w = 0 := h ⟨w, hw⟩
      rw [hy, z, add_zero] at hx
      exact ⟨x, hx.symm⟩
    by_contra hn
    have hi := Submodule.finrank_mono hl
    have he := Submodule.eq_of_le_of_finrank_eq hl (by rw [p.rankX len] at hi ⊢; omega)
    have hsub : Subtype.val '' p.activeX ⊆ S := by
      rintro _ ⟨i, ⟨x, hx⟩, rfl⟩
      have hm : p.readULin p.q x ∈ p.onSet e S := by rw [he]; exact ⟨x, rfl⟩
      by_contra hh
      exact hx ((mem_coordinateSection.mp hm).2 i hh)
    have hb := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hs
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hb
    have hu := p.activeX_lower len allY
    omega

end Kernel21.D0.Pair