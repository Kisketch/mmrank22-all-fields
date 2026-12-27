import MMRank.ProjectedTestPairs
import MMRank.ConductorSupportInjection

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K P Q S I : Type*} [Field K]
  [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-- The second-factor axis values seen by an actual test that kills the axis
    spend the unused part of the joint supported-slice budget. -/
theorem visible_axis_budget (alg : ExactAlgorithm K P Q S I) (G : Set I)
    (C : alg.toCoefficients.supportedTests G) (z : S → K) (hz : C.val *ᵥ z = 0) :
    finrank K (Submodule.span K ((fun i ↦ alg.V i *ᵥ z) ''
      {i ∈ G | alg.toCoefficients.gamma C.val i ≠ 0})) +
      Fintype.card Q * finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤
      G.ncard := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let E := Submodule.span K (alg.toCoefficients.testPair G '' G)
  let readAxis : (T →ₗ[K] Matrix Q S K) →ₗ[K] (Q → K) := {
    toFun := fun f ↦ f C *ᵥ z
    map_add' := fun f g ↦ Matrix.add_mulVec (f C) (g C) z
    map_smul' := fun a f ↦ Matrix.smul_mulVec a (f C) z }
  have hzero : (leftTestSlices (Q := Q) T).range ≤ readAxis.ker := by
    rintro _ ⟨A, rfl⟩
    change (A * C.val) *ᵥ z = 0
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  have hspan : Submodule.span K ((fun i ↦ alg.V i *ᵥ z) ''
      {i ∈ G | alg.toCoefficients.gamma C.val i ≠ 0}) ≤ E.map readAxis := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, ⟨hi, hγ⟩, rfl⟩
    refine ⟨(alg.toCoefficients.gamma C.val i)⁻¹ • alg.toCoefficients.testPair G i,
      E.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩), ?_⟩
    change (((alg.toCoefficients.gamma C.val i)⁻¹ •
      (alg.toCoefficients.gamma C.val i • alg.V i)) : Matrix Q S K) *ᵥ z = alg.V i *ᵥ z
    rw [smul_smul, inv_mul_cancel₀ hγ, one_smul]
  have hbudget := finrank_map_add_le_of_le_ker readAxis E (leftTestSlices (Q := Q) T).range
    (alg.leftTestSlices_le_testPair_span G) hzero
  have hdim : finrank K E ≤ G.ncard := by
    have hspanCard : finrank K E ≤ (alg.toCoefficients.testPair G '' G).ncard := by
      simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
        (finrank_span_le_card (R := K) (alg.toCoefficients.testPair G '' G))
    exact hspanCard.trans Set.ncard_image_le
  rw [finrank_leftTestSlices] at hbudget
  exact (Nat.add_le_add_right (Submodule.finrank_mono hspan) _).trans (hbudget.trans hdim)

/-- Visibility is the union of the actual supports of all tests on `G`. -/
def visibleTestLabels (alg : ExactAlgorithm K P Q S I) (G : Set I) : Set I :=
  {i | ∃ C ∈ alg.toCoefficients.supportedTests G, alg.toCoefficients.gamma C i ≠ 0}

theorem visibleTestLabels_subset (alg : ExactAlgorithm K P Q S I) (G : Set I) :
    alg.visibleTestLabels G ⊆ G := by
  rintro i ⟨C, hC, hi⟩
  by_contra hnot
  exact hi ((Coefficients.mem_supportedTests _ _ _).mp hC i hnot)

theorem supportedTests_visibleTestLabels (alg : ExactAlgorithm K P Q S I) (G : Set I) :
    alg.toCoefficients.supportedTests (alg.visibleTestLabels G) =
      alg.toCoefficients.supportedTests G := by
  classical
  apply le_antisymm
  · intro C hC
    rw [Coefficients.mem_supportedTests] at hC ⊢
    exact fun i hi ↦ hC i (fun hv ↦ hi (alg.visibleTestLabels_subset G hv))
  · intro C hC
    rw [Coefficients.mem_supportedTests]
    intro i hi
    by_contra hn
    exact hi ⟨C, hC, hn⟩

/-- Only the visible terms enter the budget when every supported test kills
    the same axis. The single full-visibility test is chosen over an infinite field. -/
theorem common_axis_visible_budget [Infinite K] (alg : ExactAlgorithm K P Q S I) (G : Set I)
    (z : S → K) (hz : ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0) :
    finrank K (Submodule.span K ((fun i ↦ alg.V i *ᵥ z) '' alg.visibleTestLabels G)) +
      Fintype.card Q * finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤
      (alg.visibleTestLabels G).ncard := by
  classical
  let R := alg.visibleTestLabels G
  let T := alg.toCoefficients.supportedTests G
  let f (i : R) : Matrix P S K →ₗ[K] K := (LinearMap.proj i.val).comp alg.toCoefficients.gamma
  have hw (i : R) : ∃ C ∈ T, f i C ≠ 0 := i.property
  obtain ⟨C, hC, hfull⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T f hw
  have hT : alg.toCoefficients.supportedTests R = T := alg.supportedTests_visibleTestLabels G
  let C' : alg.toCoefficients.supportedTests R := ⟨C, hT.symm ▸ hC⟩
  have hR : {i ∈ R | alg.toCoefficients.gamma C'.val i ≠ 0} = R := by
    ext i
    exact ⟨fun hi ↦ hi.1, fun hi ↦ ⟨hi, hfull ⟨i, hi⟩⟩⟩
  have hbudget := alg.visible_axis_budget R C' z (hz C hC)
  rwa [hR, hT] at hbudget

/-- At six visible labels and joint column dimension two, every visible second
    factor kills the common axis. The seventh label has no role in this bound. -/
theorem six_visible_kill_common_axis [Infinite K] (alg : ExactAlgorithm K P Q S I)
    (G : Set I) (z : S → K) (hq : Fintype.card Q = 3)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2)
    (hvisible : (alg.visibleTestLabels G).ncard = 6)
    (hz : ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0) :
    ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z = 0 := by
  classical
  let W := Submodule.span K ((fun i ↦ alg.V i *ᵥ z) '' alg.visibleTestLabels G)
  have hbudget := alg.common_axis_visible_budget G z hz
  change finrank K W + _ ≤ _ at hbudget
  rw [hq, hcol, hvisible] at hbudget
  have hW : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro i hi
  have hm : alg.V i *ᵥ z ∈ W := Submodule.subset_span ⟨i, hi, rfl⟩
  rwa [hW, Submodule.mem_bot] at hm

end MMRank.ExactAlgorithm
