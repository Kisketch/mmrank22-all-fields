import MMRank.SupportedTestSpace
import MMRank.TraceDuality

set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators

namespace D4R21

/-- A trace-dual input isolates the chosen summand for every supported test. -/
theorem exists_supportedTest_mul_eq_gamma_smul
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (i : I) (hi : i ∈ G)
    (hV : alg.V i ∉ Submodule.span K (alg.V '' (G \ {i}))) :
    ∃ B : Matrix (Fin 3) (Fin 3) K,
      ∀ C ∈ alg.toCoefficients.supportedTests G,
        C * B = alg.toCoefficients.gamma C i • alg.U i := by
  classical
  let T := Submodule.span K (alg.V '' (G \ {i}))
  obtain ⟨φ, hφ, hmap⟩ := T.exists_dual_map_eq_bot_of_notMem hV inferInstance
  let f : Dual K (Matrix (Fin 3) (Fin 3) K) := (φ (alg.V i))⁻¹ • φ
  have hfi : f (alg.V i) = 1 := by
    simpa only [f, LinearMap.smul_apply, smul_eq_mul] using inv_mul_cancel₀ hφ
  have hfj (j : I) (hj : j ∈ G) (hji : j ≠ i) : f (alg.V j) = 0 := by
    have hmem : alg.V j ∈ T :=
      Submodule.subset_span ⟨j, ⟨hj, fun h ↦ hji (Set.mem_singleton_iff.mp h)⟩, rfl⟩
    have hval : φ (alg.V j) ∈ T.map φ := Submodule.mem_map_of_mem hmem
    have hz : φ (alg.V j) = 0 := by simpa [hmap] using hval
    simp [f, hz]
  obtain ⟨B, hB, _⟩ := exists_unique_trace_representation f
  have hb (j : I) : alg.toCoefficients.beta B j = f (alg.V j) := by
    change Matrix.trace (alg.V j * B) = f (alg.V j)
    exact (hB (alg.V j)).symm
  refine ⟨B, ?_⟩
  intro C hC
  have hs := (Coefficients.mem_supportedTests _ _ _).mp hC
  have hprod := alg.rotate.exact_formula B C
  change C * B = ∑ j, (alg.toCoefficients.beta B j *
    alg.toCoefficients.gamma C j) • alg.U j at hprod
  rw [hprod, Finset.sum_eq_single i]
  · rw [hb i, hfi, one_mul]
  · intro j _ hji
    by_cases hj : j ∈ G
    · rw [hb j, hfj j hj hji, zero_mul, zero_smul]
    · rw [hs j hj, mul_zero, zero_smul]
  · simp

/-- A nonzero output column can be chosen independently of the supported test. -/
theorem exists_supportedTest_mulVec_eq_gamma_smul
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (i : I) (hi : i ∈ G)
    (hV : alg.V i ∉ Submodule.span K (alg.V '' (G \ {i}))) (hU : alg.U i ≠ 0) :
    ∃ v p : Fin 3 → K, p ≠ 0 ∧
      ∀ C ∈ alg.toCoefficients.supportedTests G,
        C *ᵥ v = alg.toCoefficients.gamma C i • p := by
  classical
  obtain ⟨B, hB⟩ := exists_supportedTest_mul_eq_gamma_smul alg G i hi hV
  have hcol : ∃ j : Fin 3, (fun a : Fin 3 ↦ alg.U i a j) ≠ 0 := by
    by_contra! hz
    apply hU
    apply Matrix.ext
    intro a j
    exact congrFun (hz j) a
  obtain ⟨j, hj⟩ := hcol
  refine ⟨fun a ↦ B a j, fun a ↦ alg.U i a j, hj, ?_⟩
  intro C hC
  funext a
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M a j) (hB C hC)

end D4R21
