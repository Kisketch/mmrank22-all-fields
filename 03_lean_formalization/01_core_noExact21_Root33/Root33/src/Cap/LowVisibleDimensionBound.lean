import Cap.LowVisibleThreeTests
import MMRank.SupportedPartialProduct

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- A supported-test space with two-dimensional intrinsic joint supports
    satisfies the true partial multiplication length budget. -/
theorem intrinsic_supported_tests_dimension_lower
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2)
    (hrow : finrank K (alg.toCoefficients.supportedTestImage G) = 2)
    (hT : 3 ≤ finrank K (alg.toCoefficients.supportedTests G)) :
    9 + finrank K (alg.toCoefficients.supportedTests G) ≤ G.ncard + 3 := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let F := matrixColumnSpan T
  let H := alg.toCoefficients.supportedTestImage G
  obtain ⟨E, L, R, hE, hTE, _, htrace, hrank⟩ :=
    exists_rectangular_test_chart_rank T F H 2 2 hcol hrow
      (by
        intro C hC
        apply (mem_matricesInto F _).mpr
        change C.transpose.vecMulLinear.range ≤ matrixColumnSpan T
        exact le_iSup (fun D : T ↦ D.val.transpose.vecMulLinear.range) ⟨C, hC⟩)
      (by
        intro C hC
        apply (mem_matricesInto H C).mpr
        exact le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C, hC⟩)
  let a : G → Matrix (Fin 2) (Fin 3) K →ₗ[K] K := fun i ↦
    (LinearMap.proj i.val).comp (alg.toCoefficients.beta.comp (mulLeftLinearMap (Fin 3) K R))
  let b : G → Matrix (Fin 3) (Fin 2) K →ₗ[K] K := fun i ↦
    (LinearMap.proj i.val).comp (alg.toCoefficients.alpha.comp (mulRightLinearMap (Fin 3) K L))
  let c : G → Matrix (Fin 2) (Fin 2) K →ₗ[K] K := fun i ↦
    (LinearMap.proj i.val).comp (alg.toCoefficients.gamma.comp E)
  let T0 := T.comap E
  have hdim : finrank K T0 = finrank K T :=
    finrank_comap_of_injective_of_le_range E hE T hTE
  have hformula : ∀ C ∈ T0, ∀ A B,
      trace (C * (A * B)) = ∑ i : G, (a i A * b i B) * c i C := by
    intro C hC A B
    have hz := (Coefficients.mem_supportedTests _ _ _).mp hC
    have hh := alg.trace_identity (B * L) (R * A) (E C)
    have ht := htrace C (A * B).transpose
    rw [transpose_transpose] at ht
    have hleft : trace (E C * (R * A) * (B * L)) = trace (C * (A * B)) := by
      simpa only [Matrix.mul_assoc] using ht
    rw [hleft] at hh
    rw [hh]
    apply Finset.sum_congr_set G _ _
    · intro i hi
      change (alg.toCoefficients.alpha (B * L) i * alg.toCoefficients.beta (R * A) i) *
        alg.toCoefficients.gamma (E C) i = _
      change _ = (alg.toCoefficients.beta (R * A) i * alg.toCoefficients.alpha (B * L) i) *
        alg.toCoefficients.gamma (E C) i
      ring
    · intro i hi
      change (alg.toCoefficients.alpha (B * L) i * alg.toCoefficients.beta (R * A) i) *
        alg.toCoefficients.gamma (E C) i = 0
      rw [hz i hi, mul_zero]
  have hT0 : 3 ≤ finrank K T0 := by
    rw [hdim]
    exact hT
  have hb := partial_twoByTwo_dimension_lower T0 hT0 a b c hformula
  simpa only [hdim, Fintype.card_fin, Set.fintypeCard_eq_ncard] using hb

/-- At most eight actually visible labels force the full supported-test
    space to have dimension at most two, for any field and any length. -/
theorem low_visible_supported_tests_dimension_le_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hvis : (alg.visibleTestLabels G).ncard ≤ 8) :
    finrank K (alg.toCoefficients.supportedTests G) ≤ 2 := by
  classical
  by_contra hn
  have hT : 3 ≤ finrank K (alg.toCoefficients.supportedTests G) := by omega
  obtain ⟨hrow, hcol, _, _⟩ := alg.low_visible_three_tests_joint_dimensions G hT hvis
  let R := alg.visibleTestLabels G
  have hRT : alg.toCoefficients.supportedTests R = alg.toCoefficients.supportedTests G :=
    alg.supportedTests_visibleTestLabels G
  have hHR : alg.toCoefficients.supportedTestImage R = alg.toCoefficients.supportedTestImage G := by
    change (⨆ C : alg.toCoefficients.supportedTests R, C.val.vecMulLinear.range) =
      (⨆ C : alg.toCoefficients.supportedTests G, C.val.vecMulLinear.range)
    rw [hRT]
  have hRcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) = 2 := by
    rw [hRT]
    exact hcol
  have hRrow : finrank K (alg.toCoefficients.supportedTestImage R) = 2 := by
    rw [hHR]
    exact hrow
  have hRTdim : 3 ≤ finrank K (alg.toCoefficients.supportedTests R) := by rw [hRT]; exact hT
  have hb := alg.intrinsic_supported_tests_dimension_lower R hRcol hRrow hRTdim
  rw [hRT] at hb
  change R.ncard ≤ 8 at hvis
  omega

/-- Any actual test subspace whose own visible union has at most eight
    labels has dimension at most two; G need not be specified in advance. -/
theorem any_low_visible_test_space_dimension_le_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (T : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hvis : {i | ∃ C ∈ T, alg.toCoefficients.gamma C i ≠ 0}.ncard ≤ 8) :
    finrank K T ≤ 2 := by
  classical
  let R : Set I := {i | ∃ C ∈ T, alg.toCoefficients.gamma C i ≠ 0}
  have hle : T ≤ alg.toCoefficients.supportedTests R := by
    intro C hC
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    by_contra hn
    exact hi ⟨C, hC, hn⟩
  have hr : (alg.visibleTestLabels R).ncard ≤ 8 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset R)).trans hvis
  exact (Submodule.finrank_mono hle).trans
    (alg.low_visible_supported_tests_dimension_le_two R hr)

/-- Eight actual labels in a physical first-leg plane force exactly two
    supported tests, with no separate visibility hypothesis. -/
theorem eight_plane_supported_tests_dimension_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    finrank K (alg.toCoefficients.supportedTests G) = 2 := by
  have hlow : 2 ≤ finrank K (alg.toCoefficients.supportedTests G) := by
    have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
    simp only [Fintype.card_fin, hcard, hl, hF] at he
    omega
  have hvisible : (alg.visibleTestLabels G).ncard ≤ 8 := by
    exact (Set.ncard_le_ncard (alg.visibleTestLabels_subset G)).trans (by omega)
  have hhigh := alg.low_visible_supported_tests_dimension_le_two G hvisible
  omega

end MMRank.ExactAlgorithm
