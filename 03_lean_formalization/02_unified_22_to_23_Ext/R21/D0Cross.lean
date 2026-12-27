import R21.D0Extension

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

theorem cross_five (A : Submodule K (Mat K)) {u v : Vec K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hrow : ∀ y, vecMulVec y u ∈ A) (hcol : ∀ x, vecMulVec v x ∈ A) :
    5 ≤ finrank K A := by
  let f : Vec K →ₗ[K] Mat K := (vecMulVecBilin K K).flip u
  let g : Vec K →ₗ[K] Mat K := vecMulVecBilin K K v
  have hi : Function.Injective f := by
    intro x y he
    change vecMulVec x u = vecMulVec y u at he
    have ht := congrArg Matrix.transpose he
    rw [transpose_vecMulVec, transpose_vecMulVec] at ht
    exact fixedColumnMap_injective hu ht
  have hi' : Function.Injective g := fixedColumnMap_injective hv
  have hp : f.range ⊔ g.range ≤ A := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact hrow x
    · rintro _ ⟨x, rfl⟩
      exact hcol x
  have hm : f.range ⊓ g.range ≤ K ∙ vecMulVec v u := by
    rintro M ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    change vecMulVec y u = M at hy
    change vecMulVec v x = M at hx
    obtain ⟨i, h⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at h
    have hxi : x = ((v i)⁻¹ * y i) • u := by
      funext j
      have h' : v i * x j = y i * u j := congrFun (congrFun (hx.trans hy.symm) i) j
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← h', ← mul_assoc, inv_mul_cancel₀ h, one_mul]
    rw [← hx, hxi, vecMulVec_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hl := Submodule.finrank_mono hp
  have hb := Submodule.finrank_mono hm
  rw [finrank_span_singleton (outer_ne hv hu)] at hb
  have ht := Submodule.finrank_sup_add_finrank_inf_eq f.range g.range
  rw [LinearMap.finrank_range_of_inj hi, LinearMap.finrank_range_of_inj hi',
    Module.finrank_pi, Fintype.card_fin] at ht
  omega

namespace Pair
variable {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem row_witness (len : Fintype.card I = 21) (S : Set I) (hs : S.ncard ≤ 4)
    (hole : ∃ j ∈ S, ∀ x, j ∉ p.DX x)
    (h : p.onSet e S ≠ ⊥) :
    ∃ u : Vec K, u ≠ 0 ∧ ∀ v, vecMulVec v u ∈ Submodule.span K (d.W '' S) := by
  classical
  obtain ⟨w, hw, hn⟩ := (p.onSet e S).ne_bot_iff.mp h
  refine ⟨p.parameter e w, ?_, ?_⟩
  · intro hz
    exact hn (congrArg Subtype.val (p.pure_supported e len S hs hole ⟨w, hw⟩ hz))
  intro v
  obtain ⟨hm, hz⟩ := mem_coordinateSection.mp hw
  rw [← p.outputE e hm v]
  change (∑ i : p.J, (w i * p.readV e.τ v i) • d.W i.val) ∈ _
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.val ∈ S
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, hi, rfl⟩)
  · rw [hz i hi, zero_mul, zero_smul]
    exact Submodule.zero_mem _

theorem both_witnesses (len : Fintype.card I = 21) (S : Set I) (hs : S.ncard ≤ 4)
    (holeX : ∃ j ∈ S, ∀ x, j ∉ p.DX x)
    (holeY : ∃ j ∈ S, ∀ y, j ∉ p.DY y)
    (e' : p.swap.Frame) (he : p.onSet e S ≠ ⊥) (hg : p.swap.onSet e' S ≠ ⊥) :
    False := by
  obtain ⟨u, hu, hrow⟩ := p.row_witness e len S hs holeX he
  have hY : ∃ j ∈ S, ∀ y, j ∉ p.swap.DX y := by
    simpa only [p.swap_DX] using holeY
  obtain ⟨v, hv, hcol⟩ := p.swap.row_witness e' len S hs hY hg
  let A := Submodule.span K (d.W '' S)
  have hT : Submodule.span K (d.rotate.reflect.W '' S) ≤
      A.comap (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change ((d.W i)ᵀ)ᵀ ∈ A
    rw [transpose_transpose]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hb := cross_five A hu hv hrow (by
    intro x
    have hh : (vecMulVec x v)ᵀ ∈ A := hT (hcol x)
    rwa [transpose_vecMulVec] at hh)
  exact (by decide : ¬ (5 : ℕ) ≤ 4)
    (hb.trans ((d.rotate.rotate.finrank_span_coefficients_le_ncard S).trans hs))

end Pair
end Kernel21.D0