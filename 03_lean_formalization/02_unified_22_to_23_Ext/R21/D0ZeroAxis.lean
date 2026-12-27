import R21.D0Small

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

noncomputable def pureRight (x y : Vec K) :=
  (p.rightRead e x y).domRestrict (p.projection e x y).ker

theorem zero_witness (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 0) :
    ∃ u : Vec K, u ∉ K ∙ p.a ∧ p.DX u = p.ZY ∧ p.ZY.ncard = 4 := by
  classical
  letI : AddCommGroup ↥(p.matching e x y) := inferInstance
  have hl : (p.pureRight e x y).range ≤ (p.readVLin p.r).range := by
    rintro _ ⟨w, rfl⟩
    have hz : p.parameterV e w.val.val.2.val = 0 :=
      congrArg Prod.snd (LinearMap.mem_ker.mp w.property)
    obtain ⟨u, hu⟩ := p.expandG e w.val.val.2.property
    have h0 : p.readV e.τ 0 = 0 := map_zero (p.readVLin e.τ)
    rw [hz, h0, add_zero] at hu
    exact ⟨u, hu.symm⟩
  have hr := (p.small_dark e len allY x y hx hy (by omega)).2.2.1
  have hb := (Submodule.finrank_mono hl).trans (p.rankY len).le
  have hh := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := ↥(p.projection e x y).ker) (V₂ := p.J → K) (p.pureRight e x y)
  have hk : (p.pureRight e x y).ker ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hh
    omega
  obtain ⟨w, hw, hw0⟩ := (p.pureRight e x y).ker.ne_bot_iff.mp hk
  have hzero : w.val.val.2.val = 0 := hw
  have hz : p.parameter e w.val.val.1.val = 0 :=
    congrArg Prod.fst (LinearMap.mem_ker.mp w.property)
  obtain ⟨u, hu⟩ := p.expandE e w.val.val.1.property
  have h0 : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
  rw [hz, h0, add_zero] at hu
  have hn : u ∉ K ∙ p.a := by
    rw [← p.kerX len]
    intro hm
    exact hw0 (Subtype.ext (Subtype.ext (Prod.ext
      (Subtype.ext (hu.trans (LinearMap.mem_ker.mp hm))) (Subtype.ext hzero))))
  have hs : p.DX u ⊆ p.ZY := by
    intro i hi
    let j : p.J := ⟨i, hi.1⟩
    refine ⟨hi.1, ?_⟩
    intro v
    by_contra hm
    have he := p.matched e x y w.val j
    rw [hzero, Pi.zero_apply, mul_zero, hu] at he
    exact hi.2 ((mul_eq_zero.mp he).resolve_right (hy j ⟨v, hm⟩))
  have hc := p.count_DX len u hn
  have ht : p.ZY.ncard ≤ 4 := by rw [p.count_Y]; exact p.holes_le_four allY
  have he : p.DX u = p.ZY := by
    by_contra h
    have := Set.ncard_lt_ncard (lt_of_le_of_ne hs h) (Set.toFinite _)
    omega
  exact ⟨u, hn, he, by rw [he] at hc; omega⟩

def rowMap (b : Vec K) : Mat K →ₗ[K] Vec K where
  toFun A := b ᵥ* A
  map_add' A B := by rw [vecMul_add]
  map_smul' c A := by simp [vecMul_smul]

theorem zero_axis (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 0) :
    ∃ s : Vec K, s ≠ 0 ∧ ∀ i ∈ p.ZY, e.τ ᵥ* d.V i ∈ K ∙ s := by
  classical
  obtain ⟨u, hu, he, hc⟩ := p.zero_witness e len allY x y hx hy hd
  have hs := p.column_DX u hu
  rw [he] at hs
  let A := Submodule.span K (d.V '' p.ZY)
  let f := rowMap e.τ
  have hf : fixedColumnSpace (Q := Fin 3) p.q ≤ f.ker := by
    rintro _ ⟨v, rfl⟩
    change e.τ ᵥ* vecMulVec p.q v = 0
    rw [vecMul_vecMulVec, e.τq, zero_smul]
  have hh := finrank_map_add_le_of_le_ker f A _ hs hf
  rw [finrank_fixedColumnSpace p.hq, Fintype.card_fin] at hh
  have hA : finrank K A ≤ 4 := (d.rotate.finrank_span_coefficients_le_ncard _).trans hc.le
  have hline : ∃ s : Vec K, s ≠ 0 ∧ A.map f ≤ K ∙ s := by
    by_cases h : A.map f = ⊥
    · exact ⟨p.z, p.hz, h.le.trans bot_le⟩
    obtain ⟨s, hm, hn⟩ := (A.map f).ne_bot_iff.mp h
    have hl := (Submodule.span_singleton_le_iff_mem _ _).mpr hm
    have hdim : finrank K (A.map f) ≤ 1 := Nat.le_of_add_le_add_right (hh.trans hA)
    exact ⟨s, hn, (Submodule.eq_of_le_of_finrank_eq hl (Nat.le_antisymm
      (Submodule.finrank_mono hl) (by rw [finrank_span_singleton hn]; exact hdim))).ge⟩
  obtain ⟨s, hn, hm⟩ := hline
  exact ⟨s, hn, fun i hi => hm ⟨d.V i, Submodule.subset_span ⟨i, hi, rfl⟩, rfl⟩⟩

end Kernel21.D0.Pair