import Cap.PlaneVisibleAxisBudget

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K P I : Type*} [Field K] [Fintype P] [Fintype I]

/-- At most eight labels force a nonzero common right-kernel vector for all
    actual supported tests. This uses no plane-capacity hypothesis. -/
theorem exists_common_test_axis_of_card_le_eight
    (alg : ExactAlgorithm K P (Fin 3) (Fin 3) I) (G : Set I)
    (hcard : G.ncard ≤ 8) :
    ∃ z : Fin 3 → K, z ≠ 0 ∧
      ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0 := by
  classical
  let H := alg.toCoefficients.supportedTestImage G
  have hmass := alg.supportedTestImage_mass G
  have hspan := alg.rotate.finrank_span_coefficients_le_ncard G
  change 3 * finrank K H ≤ finrank K (Submodule.span K (alg.V '' G)) at hmass
  change finrank K (Submodule.span K (alg.V '' G)) ≤ G.ncard at hspan
  have hH : finrank K H ≤ 2 := by omega
  have horth := MMRank.finrank_coordinateOrthogonal H
  have hpositive : 0 < finrank K (MMRank.coordinateOrthogonal H) := by
    rw [horth]
    simp only [Fintype.card_fin]
    omega
  have hne : MMRank.coordinateOrthogonal H ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot] at hpositive
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨z, hz0, ?_⟩
  intro C hC
  ext p
  have hrow : C p ∈ H := by
    have hrow' : C p ∈ C.vecMulLinear.range := by
      rw [range_vecMulLinear]
      exact Submodule.subset_span ⟨p, rfl⟩
    exact (le_iSup (fun D : alg.toCoefficients.supportedTests G => D.val.vecMulLinear.range)
      ⟨C, hC⟩) hrow'
  have hor := hz (C p) hrow
  change C p ⬝ᵥ z = 0 at hor
  simpa [Matrix.mulVec] using hor

/-- For seven labels and a two-dimensional joint test column space, the
    genuine common axis gives six or seven visible labels. -/
theorem seven_labels_common_axis_visibility [Infinite K]
    (alg : ExactAlgorithm K P (Fin 3) (Fin 3) I) (G : Set I)
    (hcard : G.ncard = 7)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2) :
    ∃ z : Fin 3 → K, z ≠ 0 ∧
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0) ∧
      ((alg.visibleTestLabels G).ncard = 6 ∨ (alg.visibleTestLabels G).ncard = 7) ∧
      ((alg.visibleTestLabels G).ncard = 6 →
        ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z = 0) := by
  obtain ⟨z, hz0, hz⟩ := alg.exists_common_test_axis_of_card_le_eight G (by omega)
  have hbudget := alg.common_axis_visible_budget G z hz
  have hupper := Set.ncard_le_ncard (alg.visibleTestLabels_subset G)
  have hq : Fintype.card (Fin 3) = 3 := by decide
  rw [hq, hcol] at hbudget
  refine ⟨z, hz0, hz, ?_, ?_⟩
  · omega
  · intro hvis
    exact alg.six_visible_kill_common_axis G z hq hcol hvis hz

/-- Six visible labels plus a genuinely nonzero axis read among the seven
    force the isolated label and the single-axis conclusion. -/
theorem single_axis_of_six_visible_and_axis_activity [Infinite K]
    (alg : ExactAlgorithm K P (Fin 3) (Fin 3) I) (G : Set I)
    (hcard : G.ncard = 7)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2)
    (hvisible : (alg.visibleTestLabels G).ncard = 6)
    (hactivity : ∀ z : Fin 3 → K, z ≠ 0 →
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0) →
      ∃ i ∈ G, alg.V i *ᵥ z ≠ 0) :
    ∃ j ∈ G, ∃ z : Fin 3 → K, alg.V j *ᵥ z ≠ 0 ∧
      ∀ i ∈ G, i ≠ j → alg.V i *ᵥ z = 0 := by
  classical
  obtain ⟨z, hz0, hz⟩ := alg.exists_common_test_axis_of_card_le_eight G (by omega)
  obtain ⟨j, hj, hjz⟩ := hactivity z hz0 hz
  have hviskill := alg.six_visible_kill_common_axis G z (by decide) hcol hvisible hz
  have hjnot : j ∉ alg.visibleTestLabels G := by
    intro hjvis
    exact hjz (hviskill j hjvis)
  have hsub : alg.visibleTestLabels G ⊆ G \ {j} := by
    intro i hi
    refine ⟨alg.visibleTestLabels_subset G hi, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hij
    exact hjnot (hij ▸ hi)
  have hsize : (G \ {j}).ncard = 6 := by
    rw [Set.ncard_diff_singleton_of_mem hj, hcard]
  have heq : alg.visibleTestLabels G = G \ {j} :=
    Set.eq_of_subset_of_ncard_le hsub (by omega)
  refine ⟨j, hj, z, hjz, ?_⟩
  intro i hi hij
  apply hviskill i
  rw [heq]
  exact ⟨hi, by simpa only [Set.mem_singleton_iff] using hij⟩

end MMRank.ExactAlgorithm
