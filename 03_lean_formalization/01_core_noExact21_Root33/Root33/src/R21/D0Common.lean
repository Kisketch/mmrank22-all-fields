import R21.D0Small

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem second_pure (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hd : 1 ≤ p.dark.ncard)
    (hc : finrank K (p.projection e x y).ker = 2) :
    ∃ u v : Vec K, p.readU p.q u ∉ K ∙ p.readU p.q x ∧
      p.readU p.q u * p.readV p.r y = p.readU p.q x * p.readV p.r v := by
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
  have hnot : ¬ (p.pureRead e x y).range ≤ K ∙ p.readU p.q x := by
    intro hsub
    have hf := Submodule.finrank_mono hsub
    rw [LinearMap.finrank_range_of_inj hi, hc] at hf
    by_cases hz : p.readU p.q x = 0
    · rw [hz, Submodule.span_zero_singleton, finrank_bot] at hf
      omega
    · rw [finrank_span_singleton hz] at hf
      omega
  obtain ⟨_, ⟨w, rfl⟩, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hz1 : p.parameter e w.val.val.1.val = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp w.property)
  have hz2 : p.parameterV e w.val.val.2.val = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp w.property)
  obtain ⟨u, hu⟩ := p.expandE e w.val.val.1.property
  obtain ⟨v, hv⟩ := p.expandG e w.val.val.2.property
  have h0 : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
  have h1 : p.readV e.τ 0 = 0 := map_zero (p.readVLin e.τ)
  rw [hz1, h0, add_zero] at hu
  rw [hz2, h1, add_zero] at hv
  refine ⟨u, v, ?_, ?_⟩
  · rw [← hu]
    exact hn
  · rw [← hu, ← hv]
    exact sub_eq_zero.mp w.val.property

theorem shared_ratio (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (u v : Vec K) (h : p.readU p.q u * p.readV p.r y = p.readU p.q x * p.readV p.r v) :
    ∃ f : p.J → K, f * p.readU p.q x = p.readU p.q u ∧ f * p.readV p.r y = p.readV p.r v := by
  classical
  let f := fun i : p.J => if i ∈ p.activeX then p.readU p.q u i / p.readU p.q x i
    else p.readV p.r v i / p.readV p.r y i
  refine ⟨f, ?_, ?_⟩
  · funext i
    by_cases h' : i ∈ p.activeX
    · simp only [Pi.mul_apply, f, if_pos h', div_mul_cancel₀ _ (hx i h')]
    · have hz (a : Vec K) : p.readU p.q a i = 0 :=
        Classical.byContradiction fun hn => h' ⟨a, hn⟩
      rw [Pi.mul_apply, hz, hz, mul_zero]
  · funext i
    rw [Pi.mul_apply]
    by_cases h' : i ∈ p.activeX
    · have he := congrFun h i
      rw [Pi.mul_apply, Pi.mul_apply] at he
      simp only [f, if_pos h']
      rw [div_mul_eq_mul_div, he, mul_comm (p.readU p.q x i), mul_div_cancel_right₀ _ (hx i h')]
    · by_cases h'' : i ∈ p.activeY
      · simp only [f, if_neg h', div_mul_cancel₀ _ (hy i h'')]
      · have hz (a : Vec K) : p.readV p.r a i = 0 :=
          Classical.byContradiction fun hn => h'' ⟨a, hn⟩
        rw [hz, hz, mul_zero]

theorem match_stable (x y u v : Vec K) (f : p.J → K)
    (hf : f * p.readU p.q x = p.readU p.q u) (hg : f * p.readV p.r y = p.readV p.r v)
    (he : (p.difference e x y).range = p.synth.ker) :
    ∀ z ∈ p.synth.ker, f * z ∈ p.synth.ker := by
  intro z hz
  rw [← he] at hz
  obtain ⟨w, rfl⟩ := hz
  change f * (w.1.val * p.readV p.r y - p.readU p.q x * w.2.val) ∈ p.synth.ker
  rw [mul_sub, mul_left_comm f w.1.val, hg, ← mul_assoc f, hf]
  exact Submodule.sub_mem _ (p.vanish_product e v w.1.property)
    (p.vanish_product_G e u w.2.property)

theorem common_spectrum (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : 1 ≤ p.dark.ncard)
    (hc : finrank K (p.projection e x y).ker = 2)
    (hm : finrank K (p.matching e x y) = 4) :
    ∃ (u v : Vec K) (f : p.J → K), p.readU p.q u ∉ K ∙ p.readU p.q x ∧
      f * p.readU p.q x = p.readU p.q u ∧ f * p.readV p.r y = p.readV p.r v ∧
      (∀ z ∈ p.synth.ker, f * z ∈ p.synth.ker) ∧
      (∀ c : K, ∀ z ∈ p.synth.ker, coordinateProjection K {i | f i = c} z ∈ p.synth.ker) := by
  classical
  obtain ⟨u, v, hu, hv⟩ := p.second_pure e len allY x y hx hd hc
  obtain ⟨f, hf, hg⟩ := p.shared_ratio x y hx hy u v hv
  have h := p.match_stable e x y u v f hf hg ((p.match_rank e len x y).2 hm)
  exact ⟨u, v, f, hu, hf, hg, h, fiber_stable p.synth.ker f h⟩

end Kernel21.D0.Pair