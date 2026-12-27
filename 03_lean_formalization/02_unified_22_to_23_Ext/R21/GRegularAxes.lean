import Cap.EightPlaneLeaf2RankOneBasis
import Cap.EightPlaneFoundationAux
import Cap.LowVisibleFullSplit
set_option autoImplicit false
namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

private lemma rank_one_factor_seven (M : Matrix (Fin 3) (Fin 3) K) (hr : M.rank = 1) :
    ∃ x f : Fin 3 → K, x ≠ 0 ∧ f ≠ 0 ∧ M = vecMulVec x f := by
  have hr_col : finrank K M.mulVecLin.range = 1 := by
    rwa [Matrix.finrank_range_mulVecLin]
  exact rank_one_matrix_eq_vecMulVec_epaux M hr_col

theorem seven_regular_axes
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hvis : (alg.visibleTestLabels G).ncard ≤ 8)
    (hT : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hcol : matrixColumnSpan (alg.toCoefficients.supportedTests G) = F)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hrow2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2) :
    ∃ (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star : Fin 3 → K),
      x₀ ∈ F ∧ x₁ ∈ F ∧
      LinearIndependent K ![x₀, x₁] ∧
      F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) ∧
      x'₀ ⬝ᵥ x₀ = 1 ∧ x'₀ ⬝ᵥ x₁ = 0 ∧ x'₁ ⬝ᵥ x₀ = 0 ∧ x'₁ ⬝ᵥ x₁ = 1 ∧
      LinearIndependent K ![f₀, f₁] ∧
      alg.toCoefficients.supportedTestImage G = Submodule.span K ({f₀, f₁} : Set (Fin 3 → K)) ∧
      f₀ ⬝ᵥ z₀ = 1 ∧ f₀ ⬝ᵥ z₁ = 0 ∧ f₁ ⬝ᵥ z₀ = 0 ∧ f₁ ⬝ᵥ z₁ = 1 ∧
      z_star ≠ 0 ∧ f₀ ⬝ᵥ z_star = 0 ∧ f₁ ⬝ᵥ z_star = 0 ∧
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) ∧
      vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G ∧
      vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G ∧
      alg.toCoefficients.supportedTests G =
        Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) := by
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  obtain ⟨A, hA_T, B, hB_T, hrA, hrB, hli_AB, hT_span⟩ :=
    alg.low_visible_two_supported_tests_equal_rank_one_span G hT hvis
  obtain ⟨x₀, f₀, hx₀_ne, hf₀_ne, rfl⟩ := rank_one_factor_seven A hrA
  obtain ⟨x₁, f₁, hx₁_ne, hf₁_ne, rfl⟩ := rank_one_factor_seven B hrB
  have hcol_le_F : matrixColumnSpan T ≤ F := by
    refine iSup_le fun C => ?_
    rw [range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have hCF : C.1.transpose ∈ matricesInto (S := Fin 3) F :=
      alg.supportedTests_columns F G hGF C
    exact (mem_matricesInto F C.1.transpose).mp hCF ⟨Pi.single s 1, by
      ext j; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]⟩
  have hx_in_col : ∀ (x f : Fin 3 → K), f ≠ 0 → vecMulVec x f ∈ T → x ∈ matrixColumnSpan T := by
    intro x f hf hmem
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hf
    have hcol : (vecMulVec x f).transpose s = f s • x := by
      ext j; simp [vecMulVec, Matrix.transpose_apply, mul_comm]
    have hm := mem_matrixColumnSpan T ⟨vecMulVec x f, hmem⟩ s
    rw [hcol] at hm
    have hm' := Submodule.smul_mem (matrixColumnSpan T) (f s)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at hm'
  have hx₀F : x₀ ∈ F := hcol_le_F (hx_in_col x₀ f₀ hf₀_ne hA_T)
  have hx₁F : x₁ ∈ F := hcol_le_F (hx_in_col x₁ f₁ hf₁_ne hB_T)
  have hcol_le_x : matrixColumnSpan T ≤ Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := by
    refine iSup_le fun C => ?_
    rw [range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have hC_sp : C.1 ∈ Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) :=
      hT_span ▸ C.2
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hC_sp
    have hcs : C.1.transpose s = (a * f₀ s) • x₀ + (b * f₁ s) • x₁ := by
      ext j
      have hj := congrFun (congrFun hab j) s
      simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
        Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [← hj]; ring
    change C.1.transpose s ∈ _
    rw [hcs]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hH_le_f : H ≤ Submodule.span K ({f₀, f₁} : Set (Fin 3 → K)) := by
    refine iSup_le fun C => ?_
    rw [range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have hC_sp : C.1 ∈ Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) :=
      hT_span ▸ C.2
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hC_sp
    have hcr : C.1 r = (a * x₀ r) • f₀ + (b * x₁ r) • f₁ := by
      ext j
      have hj := congrFun (congrFun hab r) j
      simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [← hj]; ring
    change C.1 r ∈ _
    rw [hcr]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hcol2 : finrank K (matrixColumnSpan T) = 2 := by
    change finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2
    rw [hcol, hF]
  have hli_x : LinearIndependent K ![x₀, x₁] := by
    have hr : Set.range (![x₀, x₁] : Fin 2 → Fin 3 → K) = {x₀, x₁} := by
      ext v; simp [eq_comm, or_comm]
    have h2 : 2 ≤ finrank K (Submodule.span K (Set.range ![x₀, x₁])) := by
      rw [hr]; exact hcol2 ▸ Submodule.finrank_mono hcol_le_x
    have hub : finrank K (Submodule.span K (Set.range ![x₀, x₁])) ≤ 2 :=
      (finrank_range_le_card (R := K) ![x₀, x₁]).trans (by simp)
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_fin]
    change 2 = finrank K (Submodule.span K (Set.range ![x₀, x₁]))
    omega
  have hli_f : LinearIndependent K ![f₀, f₁] := by
    have hr : Set.range (![f₀, f₁] : Fin 2 → Fin 3 → K) = {f₀, f₁} := by
      ext v; simp [eq_comm, or_comm]
    have h2 : 2 ≤ finrank K (Submodule.span K (Set.range ![f₀, f₁])) := by
      rw [hr]; exact hrow2 ▸ Submodule.finrank_mono hH_le_f
    have hub : finrank K (Submodule.span K (Set.range ![f₀, f₁])) ≤ 2 :=
      (finrank_range_le_card (R := K) ![f₀, f₁]).trans (by simp)
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_fin]
    change 2 = finrank K (Submodule.span K (Set.range ![f₀, f₁]))
    omega
  have hF_eq : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := by
    apply (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hx₀F, Set.singleton_subset_iff.mpr hx₁F⟩))
      ?_).symm
    have hr : Set.range (![x₀, x₁] : Fin 2 → Fin 3 → K) = {x₀, x₁} := by ext v; simp [eq_comm, or_comm]
    rw [← hr, finrank_span_eq_card hli_x, Fintype.card_fin, hF]
  have hH_eq : H = Submodule.span K ({f₀, f₁} : Set (Fin 3 → K)) := by
    apply Submodule.eq_of_le_of_finrank_eq hH_le_f
    have hr : Set.range (![f₀, f₁] : Fin 2 → Fin 3 → K) = {f₀, f₁} := by ext v; simp [eq_comm, or_comm]
    rw [hrow2, ← hr, finrank_span_eq_card hli_f, Fintype.card_fin]
  obtain ⟨x'₀, x'₁, hx00, hx01, hx10, hx11⟩ := exists_dual_pair_fin3 x₀ x₁ hli_x
  obtain ⟨z₀, z₁, hzf00, hzf01, hzf10, hzf11⟩ := exists_dual_pair_fin3 f₀ f₁ hli_f
  have horthH : finrank K (coordinateOrthogonal H) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hrow2]
  obtain ⟨z_star, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal H ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horthH; omega)
  have hf0_H : f₀ ∈ H := by rw [hH_eq]; exact Submodule.subset_span (by simp)
  have hf1_H : f₁ ∈ H := by rw [hH_eq]; exact Submodule.subset_span (by simp)
  have hf0z : f₀ ⬝ᵥ z_star = 0 := hz_mem f₀ hf0_H
  have hf1z : f₁ ⬝ᵥ z_star = 0 := hz_mem f₁ hf1_H
  have hCz : ∀ C ∈ T, C *ᵥ z_star = 0 := fun C hC => by
    ext r
    have hrow : C r ∈ H := by
      have hr' : C r ∈ C.vecMulLinear.range := by
        rw [range_vecMulLinear]; exact Submodule.subset_span ⟨r, rfl⟩
      exact (le_iSup (fun D : T => D.1.vecMulLinear.range) ⟨C, hC⟩) hr'
    simpa [Matrix.mulVec] using hz_mem (C r) hrow
  exact ⟨x₀, x₁, x'₀, x'₁, f₀, f₁, z₀, z₁, z_star, hx₀F, hx₁F, hli_x, hF_eq,
    hx00, hx01, hx10, hx11, hli_f, hH_eq,
    by rw [dotProduct_comm, hzf00], by rw [dotProduct_comm, hzf10],
    by rw [dotProduct_comm, hzf01], by rw [dotProduct_comm, hzf11],
    hz_ne, hf0z, hf1z, hCz, hA_T, hB_T, hT_span⟩

#print axioms seven_regular_axes
end MMRank.ExactAlgorithm

