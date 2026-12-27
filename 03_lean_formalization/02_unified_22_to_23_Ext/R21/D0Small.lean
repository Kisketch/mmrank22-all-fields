import R21.D0Mixed

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

noncomputable def pureRead (x y : Vec K) :=
  (p.leftRead e x y).domRestrict (p.projection e x y).ker

theorem pure_read_bound (len : Fintype.card I = 21) (x y : Vec K) :
    finrank K (p.pureRead e x y).range ≤ 2 := by
  classical
  letI : AddCommGroup ↥(p.matching e x y) := inferInstance
  have hl : (p.pureRead e x y).range ≤ (p.readULin p.q).range := by
    rintro _ ⟨w, rfl⟩
    have hz : p.parameter e w.val.val.1.val = 0 :=
      congrArg Prod.fst (LinearMap.mem_ker.mp w.property)
    obtain ⟨u, hu⟩ := p.expandE e w.val.val.1.property
    have h0 : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
    rw [hz, h0, add_zero] at hu
    exact ⟨u, hu.symm⟩
  exact (Submodule.finrank_mono hl).trans (p.rankX len).le

theorem pure_three (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) :
    finrank K (p.projection e x y).ker ≤ 3 := by
  classical
  letI : AddCommGroup ↥(p.matching e x y) := inferInstance
  have hh := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.projection e x y).ker)
    (V₂ := p.J → K) (p.pureRead e x y)
  have hl := p.left_loss e len allY x y hx
  have hm := p.pure_read_bound e len x y
  have hker : finrank K (p.pureRead e x y).ker ≤ 1 := by
    unfold pureRead
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq (p.projection e x y).ker,
      Submodule.map_comap_subtype]
    exact (Submodule.finrank_mono inf_le_right).trans hl
  omega

theorem pure_two (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hd : 1 ≤ p.dark.ncard) :
    finrank K (p.projection e x y).ker ≤ 2 := by
  classical
  letI : AddCommGroup ↥(p.matching e x y) := inferInstance
  have hi : Function.Injective (p.pureRead e x y) := by
    suffices hzero : ∀ w, p.pureRead e x y w = 0 → w = 0 by
      intro u v he
      exact sub_eq_zero.mp (hzero (u-v) (by rw [map_sub, he, sub_self]))
    intro w hw
    have hw0 : w.val.val.1.val = 0 := hw
    have hz : p.parameterV e w.val.val.2.val = 0 :=
      congrArg Prod.snd (LinearMap.mem_ker.mp w.property)
    obtain ⟨u, hu⟩ := p.expandG e w.val.val.2.property
    have h0 : p.readV e.τ 0 = 0 := map_zero (p.readVLin e.τ)
    rw [hz, h0, add_zero] at hu
    have hs : p.DY u ⊆ p.ZX := by
      intro i hi
      let j : p.J := ⟨i, hi.1⟩
      refine ⟨hi.1, ?_⟩
      intro v
      by_contra hn
      have hm := p.matched e x y w.val j
      rw [hw0, Pi.zero_apply, zero_mul, hu] at hm
      exact hi.2 ((mul_eq_zero.mp hm.symm).resolve_left (hx j ⟨v, hn⟩))
    have hZ : p.ZX.ncard ≤ 4 := by
      rw [← p.swap_Y, p.swap.count_Y]
      exact p.swap.holes_le_four allY
    obtain ⟨k, hk⟩ := Set.nonempty_of_ncard_ne_zero (show p.dark.ncard ≠ 0 by omega)
    have hlt : p.DY u ⊂ p.ZX := by
      refine ⟨hs, ?_⟩
      intro h
      exact hk.2 ⟨u, (h (show k.val ∈ p.ZX from ⟨k.property, hk.1⟩)).2⟩
    have hcard := Set.ncard_lt_ncard hlt (Set.toFinite _)
    have hu' : u ∈ K ∙ p.z := by
      by_contra hn
      have := p.count_DY len u hn
      omega
    rw [← p.kerY len] at hu'
    exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext hw0)
      (Subtype.ext (hu.trans (LinearMap.mem_ker.mp hu')))))
  have hl := p.pure_read_bound e len x y
  rwa [LinearMap.finrank_range_of_inj hi] at hl

theorem small_dark (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard ≤ 1) :
    finrank K (p.matching e x y) = 4 ∧
    finrank K (p.projection e x y).range = p.dark.ncard + 1 ∧
    finrank K (p.projection e x y).ker + p.dark.ncard = 3 ∧
    (p.difference e x y).range = p.synth.ker := by
  classical
  letI : AddCommGroup ↥(p.matching e x y) := inferInstance
  have h1 := p.pure_three e len allY x y hx
  have h2 := p.pure_two e len allY x y hx
  have h3 := p.proj_bound e len allY x y hx hy
  have h4 := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := Vec K × Vec K) (p.projection e x y)
  obtain ⟨h5, h6⟩ := p.match_rank e len x y
  have h7 : finrank K (p.matching e x y) = 4 := by omega
  exact ⟨h7, by omega, by omega, h6 h7⟩

end Kernel21.D0.Pair