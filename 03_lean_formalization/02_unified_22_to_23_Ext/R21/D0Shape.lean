import R21.D0Single
import R21.D0Square

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K I : Type*} [Field K] [Fintype I]

theorem vanishing_line (L : Submodule K (I → K)) (i : I) {x z : I → K}
    (hx : x ∈ L) (hi : x i ≠ 0) (hz : z ∈ L) (hz0 : z i = 0)
    (hl : finrank K L ≤ 2) (hc : finrank K L ≤ 1 ∨ z ≠ 0) :
    ∀ w ∈ L, w i = 0 → w ∈ K ∙ z := by
  let A := L ⊓ (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have hlt : A < L := lt_of_le_of_ne inf_le_left (fun h => hi ((h.symm ▸ hx : x ∈ A).2))
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  have he : A ≤ K ∙ z := by
    rcases hc with hl' | hn
    · rw [Submodule.finrank_eq_zero.mp (show finrank K A = 0 by omega)]
      exact bot_le
    · have hsub : K ∙ z ≤ A := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hz, hz0⟩
      exact (Submodule.eq_of_le_of_finrank_eq hsub (by
        rw [finrank_span_singleton hn]
        have hb := Submodule.finrank_mono hsub
        rw [finrank_span_singleton hn] at hb
        omega)).ge
  exact fun w hw hi' => he ⟨hw, hi'⟩

namespace Pair
variable {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem shapeX (s : Set p.J) (hs : p.stable s) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    (hi : (p.onlyX s).Nonempty) (hl : finrank K (p.rel s) ≤ 2)
    (hc : finrank K (p.rel s) ≤ 1 ∨ (p.both s).Nonempty) :
    1 ≤ finrank K (p.rel s) ∧ p.onlyY s = ∅ ∧
    (p.both s).ncard ≤ finrank K (p.rel s) ∧
    (finrank K (p.rel s) ≤ 1 → p.both s = ∅) := by
  classical
  obtain ⟨i, hi⟩ := hi
  obtain ⟨v, hv⟩ := p.hitX e s x y hx he hi
  have hm := p.cutR_mem e s hs x v
  let z := p.baseWord x y s
  have hz : z ∈ p.rel s := p.stable_cut s hs _ (p.four e x y).1
  have hz0 : z i = 0 := Classical.byContradiction fun hn =>
    hi.2.2 ((p.base_support x y hx hy s i).mp hn).2.2
  have hc' : finrank K (p.rel s) ≤ 1 ∨ z ≠ 0 := by
    rcases hc with h | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr (fun heq => (p.base_support x y hx hy s j).mpr hj (congrFun heq j))
  have hL (u : Vec K) : p.leftCut e s y u ∈ K ∙ z :=
    vanishing_line (p.rel s) i hm hv hz hz0 hl hc' _ (p.cutL_mem e s hs y u)
      (p.cutL_zero e s y u hi)
  refine ⟨?_, ?_, p.corner e s hs x y hx hy (Or.inl hL), ?_⟩
  · by_contra hn
    rw [Submodule.finrank_eq_zero.mp (show finrank K (p.rel s) = 0 by omega)] at hm
    exact hv (congrFun (show p.rightCut e s x v = 0 from hm) i)
  · apply Set.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨u, hu⟩ := p.hitY e s x y hy he hj
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hL u)
    have hzj : z j = 0 := Classical.byContradiction fun hn =>
      hj.2.2 ((p.base_support x y hx hy s j).mp hn).2.1
    exact hu (by rw [← hk, Pi.smul_apply, hzj, smul_zero])
  · intro h1
    have h0 := vanishing_line (p.rel s) i hm hv (p.rel s).zero_mem rfl hl (Or.inl h1) z hz hz0
    rw [Submodule.span_zero_singleton] at h0
    apply Set.eq_empty_of_forall_notMem
    intro j hj
    exact (p.base_support x y hx hy s j).mpr hj (congrFun (show z = 0 from h0) j)

theorem shapeY (s : Set p.J) (hs : p.stable s) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    (hi : (p.onlyY s).Nonempty) (hl : finrank K (p.rel s) ≤ 2)
    (hc : finrank K (p.rel s) ≤ 1 ∨ (p.both s).Nonempty) :
    1 ≤ finrank K (p.rel s) ∧ p.onlyX s = ∅ ∧
    (p.both s).ncard ≤ finrank K (p.rel s) ∧
    (finrank K (p.rel s) ≤ 1 → p.both s = ∅) := by
  classical
  obtain ⟨i, hi⟩ := hi
  obtain ⟨v, hv⟩ := p.hitY e s x y hy he hi
  have hm := p.cutL_mem e s hs y v
  let z := p.baseWord x y s
  have hz : z ∈ p.rel s := p.stable_cut s hs _ (p.four e x y).1
  have hz0 : z i = 0 := Classical.byContradiction fun hn =>
    hi.2.2 ((p.base_support x y hx hy s i).mp hn).2.1
  have hc' : finrank K (p.rel s) ≤ 1 ∨ z ≠ 0 := by
    rcases hc with h | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr (fun heq => (p.base_support x y hx hy s j).mpr hj (congrFun heq j))
  have hL (u : Vec K) : p.rightCut e s x u ∈ K ∙ z :=
    vanishing_line (p.rel s) i hm hv hz hz0 hl hc' _ (p.cutR_mem e s hs x u)
      (p.cutR_zero e s x u hi)
  refine ⟨?_, ?_, p.corner e s hs x y hx hy (Or.inr hL), ?_⟩
  · by_contra hn
    rw [Submodule.finrank_eq_zero.mp (show finrank K (p.rel s) = 0 by omega)] at hm
    exact hv (congrFun (show p.leftCut e s y v = 0 from hm) i)
  · apply Set.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨u, hu⟩ := p.hitX e s x y hx he hj
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hL u)
    have hzj : z j = 0 := Classical.byContradiction fun hn =>
      hj.2.2 ((p.base_support x y hx hy s j).mp hn).2.2
    exact hu (by rw [← hk, Pi.smul_apply, hzj, smul_zero])
  · intro h1
    have h0 := vanishing_line (p.rel s) i hm hv (p.rel s).zero_mem rfl hl (Or.inl h1) z hz hz0
    rw [Submodule.span_zero_singleton] at h0
    apply Set.eq_empty_of_forall_notMem
    intro j hj
    exact (p.base_support x y hx hy s j).mpr hj (congrFun (show z = 0 from h0) j)

end Pair
end Kernel21.D0