import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

theorem common_scalar {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (a b : E →ₗ[K] (Fin 3 → K)) (ha : 2 ≤ finrank K a.range)
    (H : ∀ (u v : E) (t : Fin 3 → K),
      (t ⬝ᵥ b u) * (t ⬝ᵥ a v) = (t ⬝ᵥ b v) * (t ⬝ᵥ a u)) :
    ∃ c : K, ∀ u : E, b u = c • a u := by
  classical
  have hdot (u v : E) (t : Fin 3 → K) :
      (b u ⬝ᵥ t) * (a v ⬝ᵥ t) = (b v ⬝ᵥ t) * (a u ⬝ᵥ t) := by
    simpa only [dotProduct_comm t (b u), dotProduct_comm t (a v),
      dotProduct_comm t (b v), dotProduct_comm t (a u)] using H u v t
  have houtside (x : Fin 3 → K) : ∃ v : E, a v ∉ K ∙ x := by
    have hnot : ¬ a.range ≤ K ∙ x := by
      intro hsub
      have hdim := Submodule.finrank_mono hsub
      by_cases hx : x = 0
      · rw [hx, Submodule.span_zero_singleton, finrank_bot] at hdim
        omega
      · rw [finrank_span_singleton hx] at hdim
        omega
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := SetLike.not_le_iff_exists.mp hnot
    exact ⟨v, hv⟩
  obtain ⟨u, hu⟩ := houtside 0
  have hu0 : a u ≠ 0 := fun h => hu (by rw [h]; exact Submodule.zero_mem _)
  obtain ⟨v, hv⟩ := houtside (a u)
  obtain ⟨s, hs, hvs⟩ := separate hu0 hv
  have hvanish (t : Fin 3 → K) (ht : a u ⬝ᵥ t = 0) : b u ⬝ᵥ t = 0 := by
    by_cases hn : a v ⬝ᵥ t = 0
    · have hsum := hdot u v (t + s)
      have hbase := hdot u v s
      simp only [dotProduct_add, ht, hs, hn, hvs, zero_add, mul_one, mul_zero] at hsum hbase
      simpa only [hbase, add_zero] using hsum
    · have hz : (b u ⬝ᵥ t) * (a v ⬝ᵥ t) = 0 := by
        simpa only [ht, mul_zero] using hdot u v t
      exact (mul_eq_zero.mp hz).resolve_right hn
  have hline : b u ∈ K ∙ a u := by
    by_contra h
    obtain ⟨t, ht, hbt⟩ := separate hu0 h
    exact one_ne_zero (hbt.symm.trans (hvanish t ht))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hline
  obtain ⟨r, hr'⟩ := exists_dotProduct_eq_one (a u) hu0
  have hr : a u ⬝ᵥ r = 1 := (dotProduct_comm _ _).trans hr'
  refine ⟨c, fun w => ?_⟩
  let e := b w - c • a w
  have hprod (t : Fin 3 → K) : (e ⬝ᵥ t) * (a u ⬝ᵥ t) = 0 := by
    have he := hdot u w t
    rw [← hc, smul_dotProduct, smul_eq_mul, mul_assoc, mul_comm (a u ⬝ᵥ t),
      ← mul_assoc] at he
    unfold e
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_mul, he, sub_self]
  have heval (t : Fin 3 → K) : e ⬝ᵥ t = 0 := by
    by_cases ht : a u ⬝ᵥ t = 0
    · have hevalr : e ⬝ᵥ r = 0 := by simpa only [hr, mul_one] using hprod r
      simpa only [dotProduct_add, ht, hr, hevalr, zero_add, add_zero, mul_one] using
        hprod (t + r)
    · exact (mul_eq_zero.mp (hprod t)).resolve_right ht
  have he0 : e = 0 := by
    by_contra h
    obtain ⟨t, ht⟩ := exists_dotProduct_eq_one e h
    exact one_ne_zero (ht.symm.trans ((dotProduct_comm _ _).trans (heval t)))
  exact sub_eq_zero.mp he0

end Kernel21.D0

#print axioms Kernel21.D0.common_scalar
