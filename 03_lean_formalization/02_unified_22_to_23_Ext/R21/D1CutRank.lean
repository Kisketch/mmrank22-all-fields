import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

private theorem vanishing_on_second_coordinate {K J : Type*} [Field K] [Fintype J]
    (L : Submodule K (J → K)) (i k : J) {x z t : J → K}
    (hx : x ∈ L) (hxi : x i ≠ 0)
    (hz : z ∈ L) (hzi : z i = 0) (hzk : z k = 0) (hzn : z ≠ 0)
    (ht : t ∈ L) (hti : t i = 0) (htk : t k = 0) (htn : t ∉ K ∙ z)
    (hd : finrank K L = 3) (w : J → K) (hw : w ∈ L) (hwi : w i = 0) :
    w k = 0 := by
  let A := L ⊓ (LinearMap.proj i : (J → K) →ₗ[K] K).ker
  let B := A ⊓ (LinearMap.proj k : (J → K) →ₗ[K] K).ker
  have hA : A < L :=
    lt_of_le_of_ne inf_le_left (fun h => hxi ((h.symm ▸ hx : x ∈ A).2))
  have hAr := Submodule.finrank_lt_finrank_of_lt hA
  have hspan : K ∙ z ≤ B :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨hz, hzi⟩, hzk⟩
  have hBA : B = A := by
    by_contra hne
    have hB : B < A := lt_of_le_of_ne inf_le_left hne
    have hBr := Submodule.finrank_lt_finrank_of_lt hB
    have hminimal := Submodule.finrank_mono hspan
    rw [finrank_span_singleton hzn] at hminimal
    have hdim : finrank K (K ∙ z : Submodule K (J → K)) = finrank K B := by
      rw [finrank_span_singleton hzn]
      omega
    have heq := Submodule.eq_of_le_of_finrank_eq hspan hdim
    exact htn (heq.symm ▸ (show t ∈ B from ⟨⟨ht, hti⟩, htk⟩))
  have hwA : w ∈ A := ⟨hw, hwi⟩
  exact (show w ∈ B from hBA.symm ▸ hwA).2

namespace Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem onlyX_vanishes (s : Set p.J) (hs : p.stable s) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    {i j : p.J} (hi : i ∈ p.onlyX s) (hj : j ∈ p.both s)
    (hd : finrank K (p.rel s) = 3) (hc : 4 ≤ (p.both s).ncard)
    (w : p.J → K) (hw : w ∈ p.rel s) (hwi : w i = 0) :
    ∀ k ∈ p.onlyX s, w k = 0 := by
  classical
  obtain ⟨v, hv⟩ := p.hitX e s x y hx he hi
  let z := p.baseWord x y s
  have hz : z ∈ p.rel s := p.stable_cut s hs _ (p.four e x y).1
  have hzn : z ≠ 0 := fun h =>
    (p.base_support x y hx hy s j).mpr hj (congrFun h j)
  have hz0 (k : p.J) (hk : k ∈ p.onlyX s) : z k = 0 :=
    Classical.byContradiction fun hn => hk.2.2 ((p.base_support x y hx hy s k).mp hn).2.2
  have hcut : ¬ ∀ u, p.leftCut e s y u ∈ K ∙ z := by
    intro h
    have hcard := p.corner e s hs x y hx hy (Or.inl h)
    omega
  rcases not_forall.mp hcut with ⟨u, hu⟩
  intro k hk
  exact vanishing_on_second_coordinate (p.rel s) i k (p.cutR_mem e s hs x v) hv
    hz (hz0 i hi) (hz0 k hk) hzn (p.cutL_mem e s hs y u)
    (p.cutL_zero e s y u hi) (p.cutL_zero e s y u hk) hu hd w hw hwi

theorem onlyY_vanishes (s : Set p.J) (hs : p.stable s) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    {i j : p.J} (hi : i ∈ p.onlyY s) (hj : j ∈ p.both s)
    (hd : finrank K (p.rel s) = 3) (hc : 4 ≤ (p.both s).ncard)
    (w : p.J → K) (hw : w ∈ p.rel s) (hwi : w i = 0) :
    ∀ k ∈ p.onlyY s, w k = 0 := by
  classical
  obtain ⟨u, hu⟩ := p.hitY e s x y hy he hi
  let z := p.baseWord x y s
  have hz : z ∈ p.rel s := p.stable_cut s hs _ (p.four e x y).1
  have hzn : z ≠ 0 := fun h =>
    (p.base_support x y hx hy s j).mpr hj (congrFun h j)
  have hz0 (k : p.J) (hk : k ∈ p.onlyY s) : z k = 0 :=
    Classical.byContradiction fun hn => hk.2.2 ((p.base_support x y hx hy s k).mp hn).2.1
  have hcut : ¬ ∀ v, p.rightCut e s x v ∈ K ∙ z := by
    intro h
    have hcard := p.corner e s hs x y hx hy (Or.inr h)
    omega
  rcases not_forall.mp hcut with ⟨v, hv⟩
  intro k hk
  exact vanishing_on_second_coordinate (p.rel s) i k (p.cutL_mem e s hs y u) hu
    hz (hz0 i hi) (hz0 k hk) hzn (p.cutR_mem e s hs x v)
    (p.cutR_zero e s x v hi) (p.cutR_zero e s x v hk) hv hd w hw hwi

#print axioms onlyX_vanishes
#print axioms onlyY_vanishes

end Pair
end Kernel21.D0
