import R21.D0Chart

set_option autoImplicit false

open Module

namespace Kernel21.D0

/-- Six generators of the quotient determine dual coordinates that vanish on the subspace. -/
theorem six_dual05 {K J : Type*} [Field K] [Fintype J]
    (R : Submodule K (J → K)) (b : Fin 6 → J → K)
    (hcard : Fintype.card J = 12) (hr : finrank K R = 6)
    (hspan : R ⊔ Submodule.span K (Set.range b) = ⊤) :
    ∃ L : Fin 6 → (J → K) →ₗ[K] K,
      (∀ i, ∀ w ∈ R, L i w = 0) ∧
        ∀ i j, L i (b j) = if i = j then 1 else 0 := by
  classical
  let raw := Fintype.linearCombination K b
  let f : (Fin 6 → K) →ₗ[K] ((J → K) ⧸ R) := R.mkQ.comp raw
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨w, rfl⟩ := R.mkQ_surjective q
    have hw : w ∈ R ⊔ Submodule.span K (Set.range b) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hw
    have hvr : v ∈ LinearMap.range raw := by
      simpa only [raw, Fintype.range_linearCombination] using hv
    obtain ⟨c, hc⟩ := hvr
    have hz : R.mkQ u = 0 := by
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨c, ?_⟩
    change R.mkQ (raw c) = R.mkQ w
    rw [hc, ← huv, map_add, hz, zero_add]
  have hd : finrank K (Fin 6 → K) = finrank K ((J → K) ⧸ R) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Submodule.finrank_quotient,
      Module.finrank_fintype_fun_eq_card, hcard, hr]
  let e : (Fin 6 → K) ≃ₗ[K] ((J → K) ⧸ R) :=
    LinearEquiv.ofBijective f
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := f)).mpr hf, hf⟩
  refine ⟨fun i => (LinearMap.proj i).comp (e.symm.toLinearMap.comp R.mkQ), ?_, ?_⟩
  · intro i w hw
    have hz : R.mkQ w = 0 := by
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change e.symm (R.mkQ w) i = 0
    rw [hz, map_zero]
    rfl
  · intro i j
    have hj : e (Pi.single j 1) = R.mkQ (b j) := by
      change R.mkQ (raw (Pi.single j 1)) = R.mkQ (b j)
      have hraw : raw (Pi.single j 1) = b j := by
        simp [raw, Fintype.linearCombination_apply, Pi.single_apply]
      rw [hraw]
    change e.symm (R.mkQ (b j)) i = _
    rw [← hj, e.symm_apply_apply]
    simp [Pi.single_apply, eq_comm]

end Kernel21.D0

#print axioms Kernel21.D0.six_dual05
