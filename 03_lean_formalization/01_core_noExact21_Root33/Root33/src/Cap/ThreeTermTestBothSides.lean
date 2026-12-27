import Cap.PlaneSixCompleteSplit

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- Three labels supporting an actual nonzero outer test form bases on both
    neighboring physical sides. No length or plane hypothesis is needed. -/
theorem three_term_outer_test_both_sides
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (p s : Fin 3 → K) (hp : p ≠ 0) (hs : s ≠ 0) (G : Set I)
    (hG : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec p s) i = 0)
    (hcard : G.ncard = 3) :
    Submodule.span K (alg.U '' G) = fixedColumnSpace (Q := Fin 3) p ∧
      Submodule.span K ((fun i ↦ (alg.V i).transpose) '' G) = fixedColumnSpace (Q := Fin 3) s ∧
      LinearIndependent K (fun i : G ↦ alg.U i) ∧
      LinearIndependent K (fun i : G ↦ (alg.V i).transpose) := by
  classical
  have hfirst := alg.span_eq_fixedColumnSpace_of_minimal_gamma_support G p hp s hs hG (by simpa using hcard)
  have hrev : ∀ i ∉ G, alg.reverseNeighbors.toCoefficients.gamma (vecMulVec s p) i = 0 := by
    intro i hi
    rw [alg.reverse_gamma, transpose_vecMulVec]
    exact hG i hi
  have hsecond := alg.reverseNeighbors.span_eq_fixedColumnSpace_of_minimal_gamma_support
    G s hs p hp hrev (by simpa using hcard)
  change Submodule.span K ((fun i ↦ (alg.V i).transpose) '' G) =
    fixedColumnSpace (Q := Fin 3) s at hsecond
  refine ⟨hfirst, hsecond, ?_, ?_⟩
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [← Set.image_eq_range, Set.fintypeCard_eq_ncard]
    change G.ncard = finrank K (Submodule.span K (alg.U '' G))
    rw [hfirst, finrank_fixedColumnSpace hp]
    simpa using hcard
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    have he : Set.range (fun i : G ↦ (alg.V i).transpose) =
        (fun i ↦ (alg.V i).transpose) '' G := by ext M; simp
    rw [he, Set.fintypeCard_eq_ncard]
    change G.ncard = finrank K (Submodule.span K ((fun i ↦ (alg.V i).transpose) '' G))
    rw [hsecond, finrank_fixedColumnSpace hs]
    simpa using hcard

/-- An actual supported three-term rank-one test supplies two physical
    rank-one directions and two independent neighboring triples. -/
def ThreeTermPhysicalAtom
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (C : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∃ p s : Fin 3 → K, p ≠ 0 ∧ s ≠ 0 ∧ vecMulVec p s = C ∧
    let S : Set I := {i | alg.toCoefficients.gamma C i ≠ 0}
    Submodule.span K (alg.U '' S) = fixedColumnSpace (Q := Fin 3) p ∧
    Submodule.span K ((fun i ↦ (alg.V i).transpose) '' S) = fixedColumnSpace (Q := Fin 3) s ∧
    LinearIndependent K (fun i : S ↦ alg.U i) ∧
    LinearIndependent K (fun i : S ↦ (alg.V i).transpose)

theorem three_term_rank_one_is_physical_atom
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (C : Matrix (Fin 3) (Fin 3) K) (hr : C.rank = 1)
    (hc : {i | alg.toCoefficients.gamma C i ≠ 0}.ncard = 3) :
    alg.ThreeTermPhysicalAtom C := by
  classical
  have hn : C ≠ 0 := by
    intro hz
    have hh := (matrix_rank_eq_zero_iff C).mpr hz
    omega
  obtain ⟨p, s, hps⟩ := exists_vecMulVec_of_rank_le_one C (by omega)
  have hp : p ≠ 0 := by
    intro hz
    apply hn
    rw [← hps, hz]
    ext i j
    simp [vecMulVec]
  have hs : s ≠ 0 := by
    intro hz
    apply hn
    rw [← hps, hz]
    ext i j
    simp [vecMulVec]
  let S : Set I := {i | alg.toCoefficients.gamma C i ≠ 0}
  have hG : ∀ i ∉ S, alg.toCoefficients.gamma (vecMulVec p s) i = 0 := by
    intro i hi
    rw [hps]
    simpa [S] using hi
  exact ⟨p, s, hp, hs, hps, alg.three_term_outer_test_both_sides p s hp hs S hG hc⟩

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

/-- Eight actual first-leg plane labels with at most six visible labels have
    two genuine three-term atoms, and exactly two hidden labels. -/
theorem eight_plane_six_visible_two_physical_atoms
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    ∃ A B : Matrix (Fin 3) (Fin 3) K,
      A ∈ alg.toCoefficients.supportedTests G ∧ B ∈ alg.toCoefficients.supportedTests G ∧
      A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] ∧
      alg.toCoefficients.supportedTests G = Submodule.span K {A, B} ∧
      alg.ThreeTermPhysicalAtom A ∧ alg.ThreeTermPhysicalAtom B ∧
      {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 ∧
      {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 ∧
      Disjoint {i | alg.toCoefficients.gamma A i ≠ 0}
        {i | alg.toCoefficients.gamma B i ≠ 0} ∧
      {i | alg.toCoefficients.gamma A i ≠ 0} ∪
        {i | alg.toCoefficients.gamma B i ≠ 0} = alg.visibleTestLabels G ∧
      (G \ alg.visibleTestLabels G).ncard = 2 ∧
      ∀ i ∈ G \ alg.visibleTestLabels G,
        ∀ C ∈ alg.toCoefficients.supportedTests G, alg.toCoefficients.gamma C i = 0 := by
  classical
  have hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G) := by
    have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
    simp only [Fintype.card_fin, hcard, hl, hF] at he
    omega
  obtain ⟨hd, A, hA, B, hB, hrA, hrB, hcA, hcB, hdis, hli, hspan, hcomb⟩ :=
    alg.six_visible_supported_tests_equal_three_plus_three_span hl G hT hvis
  have hVA : alg.ThreeTermPhysicalAtom A := alg.three_term_rank_one_is_physical_atom A hrA hcA
  have hVB : alg.ThreeTermPhysicalAtom B := alg.three_term_rank_one_is_physical_atom B hrB hcB
  have hunion : {i | alg.toCoefficients.gamma A i ≠ 0} ∪
      {i | alg.toCoefficients.gamma B i ≠ 0} = alg.visibleTestLabels G := by
    ext i
    constructor
    · intro hi
      rcases hi with hi | hi
      · exact ⟨A, hA, hi⟩
      · exact ⟨B, hB, hi⟩
    · rintro ⟨C, hC, hn⟩
      obtain ⟨r, s, hCeq⟩ := hcomb C hC
      by_contra hnot
      have ha : alg.toCoefficients.gamma A i = 0 := by
        by_contra h
        exact hnot (Or.inl h)
      have hb : alg.toCoefficients.gamma B i = 0 := by
        by_contra h
        exact hnot (Or.inr h)
      apply hn
      rw [hCeq, map_add, map_smul, map_smul]
      simp [ha, hb]
  have hvisible : (alg.visibleTestLabels G).ncard = 6 :=
    (alg.six_visible_two_tests_saturation hl G hT hvis).1
  have hhidden : (G \ alg.visibleTestLabels G).ncard = 2 := by
    rw [Set.ncard_sdiff (alg.visibleTestLabels_subset G), hcard, hvisible]
  refine ⟨A, B, hA, hB, hrA, hrB, hli, hspan, hVA, hVB, hcA, hcB, hdis,
    hunion, hhidden, ?_⟩
  intro i hi C hC
  by_contra hn
  exact hi.2 ⟨C, hC, hn⟩

end MMRank.ExactAlgorithm
