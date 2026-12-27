import MMRank.SupportedTestSpace

set_option autoImplicit false

namespace D4R21

open MMRank

theorem seven_dependence_finrank_le_six {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hG : G.ncard = 7)
    (hdep : ∃ i ∈ G, alg.V i ∈ Submodule.span K (alg.V '' (G \ {i}))) :
    Module.finrank K (Submodule.span K (alg.V '' G)) ≤ 6 := by
  classical
  obtain ⟨i, hi, hvi⟩ := hdep
  have hspan : Submodule.span K (alg.V '' G) ≤
      Submodule.span K (alg.V '' (G \ {i})) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    by_cases hji : j = i
    · subst j
      exact hvi
    · apply Submodule.subset_span
      exact ⟨j, ⟨hj, by simpa using hji⟩, rfl⟩
  have hdim := Submodule.finrank_mono hspan
  have hcard := alg.rotate.finrank_span_coefficients_le_ncard (G \ {i})
  change Module.finrank K (Submodule.span K (alg.V '' (G \ {i}))) ≤
    (G \ {i}).ncard at hcard
  rw [Set.ncard_diff_singleton_of_mem hi, hG] at hcard
  exact hdim.trans hcard

#print axioms seven_dependence_finrank_le_six

end D4R21