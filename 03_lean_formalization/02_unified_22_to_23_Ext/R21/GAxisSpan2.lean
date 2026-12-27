import MMRank.CrossTestRelations
import MMRank.SupportedTestSpan

set_option autoImplicit false

namespace D4R21
open Matrix MMRank

variable {K P Q S I : Type*} [Field K]
  [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem axis_span (alg : ExactAlgorithm K P Q S I) (G : Set I)
    (x u : P → K) (r : S → K)
    (hC : vecMulVec x r ∈ alg.toCoefficients.supportedTests G)
    (hu : u ⬝ᵥ x = 1) (hr : r ≠ 0) :
    Submodule.span K
      ((fun i : G => u ᵥ* alg.U i.val) ''
        {i : G | alg.toCoefficients.gamma (vecMulVec x r) i.val ≠ 0}) = ⊤ := by
  let H : Set I := {i | i ∈ G ∧ alg.toCoefficients.gamma (vecMulVec x r) i ≠ 0}
  have hH : ∀ i ∉ H, alg.toCoefficients.gamma (vecMulVec x r) i = 0 := by
    intro i hi
    by_cases hiG : i ∈ G
    · by_contra hne
      exact hi ⟨hiG, hne⟩
    · exact (Coefficients.mem_supportedTests _ _ _).mp hC i hiG
  have hspan := alg.fixedColumnSpace_le_span_of_gamma_supported H x r hr hH
  have hrows := row_projection_span_eq_top alg.U H x u hu hspan
  have himage :
      ((fun i => u ᵥ* alg.U i) '' H) =
        ((fun i : G => u ᵥ* alg.U i.val) ''
          {i : G | alg.toCoefficients.gamma (vecMulVec x r) i.val ≠ 0}) := by
    ext row
    constructor
    · rintro ⟨i, hi, heq⟩
      have hi' : i ∈ G ∧ alg.toCoefficients.gamma (vecMulVec x r) i ≠ 0 := hi
      exact ⟨⟨i, hi'.1⟩, hi'.2, heq⟩
    · rintro ⟨i, hi, heq⟩
      exact ⟨i.val, ⟨i.property, hi⟩, heq⟩
  rw [← himage]
  exact hrows

#print axioms D4R21.axis_span

end D4R21
