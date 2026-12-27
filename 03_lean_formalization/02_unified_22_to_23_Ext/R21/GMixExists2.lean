import R21.SectionG
import MMRank.SupportedTestSpace

set_option autoImplicit false

open MMRank Matrix

namespace D4R21

/-- A minimal stable section spanned by two nonzero tests has a mixed read. -/
theorem mixed_read_exists_of_minimal_section
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (E : Submodule K (I → K)) (G : Set I)
    (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A ∈ alg.toCoefficients.supportedTests G)
    (hB : B ∈ alg.toCoefficients.supportedTests G)
    (hAne : A ≠ 0) (hBne : B ≠ 0)
    (hspan : alg.toCoefficients.supportedTests G = Submodule.span K {A, B})
    (hvisible : ∀ i ∈ G, ∃ C ∈ Submodule.span K {A, B},
      alg.toCoefficients.gamma C i ≠ 0)
    (hsection : coordinateSection K E G =
      coordinateSection K alg.toCoefficients.gamma.range G)
    (hstable : ∀ v ∈ E, coordinateProjection K G v ∈ E)
    (hmin : ∀ H : Set I, (∀ v ∈ E, coordinateProjection K H v ∈ E) →
      H ⊆ G → H.Nonempty → H = G) :
    (∃ i ∈ G, alg.toCoefficients.gamma A i ≠ 0 ∧ alg.toCoefficients.gamma B i ≠ 0) ∧
    (∀ i ∈ G, alg.toCoefficients.gamma A i ≠ 0 ∨ alg.toCoefficients.gamma B i ≠ 0) := by
  classical
  let read := alg.toCoefficients.gamma
  have read_combo (a b : K) (i : I) :
      read (a • A + b • B) i = a * read A i + b * read B i := by
    rw [map_add, map_smul, map_smul] <;> rfl
  have supported_nonzero (C : Matrix (Fin 3) (Fin 3) K)
      (hC : C ∈ alg.toCoefficients.supportedTests G) (hne : C ≠ 0) :
      ∃ i ∈ G, read C i ≠ 0 := by
    by_contra hnone
    apply hne
    apply alg.gamma_injective
    rw [map_zero]
    funext i
    change read C i = 0
    by_cases hi : i ∈ G
    · by_contra hz
      exact hnone ⟨i, hi, hz⟩
    · exact (Coefficients.mem_supportedTests _ _ _).mp hC i hi
  constructor
  · by_contra hnone
    let H : Set I := {i ∈ G | read A i ≠ 0}
    have hHG : H ⊆ G := fun _ hi => hi.1
    obtain ⟨i, hi, hAi⟩ := supported_nonzero A hA hAne
    have hHne : H.Nonempty := ⟨i, hi, hAi⟩
    have hHstable : ∀ v ∈ E, coordinateProjection K H v ∈ E := by
      intro v hv
      have hvG : coordinateProjection K G v ∈ coordinateSection K E G :=
        mem_coordinateSection.mpr ⟨hstable v hv, fun j hj => by simp [hj]⟩
      rw [hsection] at hvG
      obtain ⟨C, hCv⟩ := (mem_coordinateSection.mp hvG).1
      have hC : C ∈ alg.toCoefficients.supportedTests G := by
        change read C ∈ coordinateSection K alg.toCoefficients.gamma.range G
        rw [hCv]
        exact hvG
      rw [hspan] at hC
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hC
      have haA : a • A ∈ alg.toCoefficients.supportedTests G :=
        (alg.toCoefficients.supportedTests G).smul_mem a hA
      have haE : read (a • A) ∈ E := by
        change read (a • A) ∈ coordinateSection K alg.toCoefficients.gamma.range G at haA
        rw [← hsection] at haA
        exact (mem_coordinateSection.mp haA).1
      have hproj : coordinateProjection K H v = read (a • A) := by
        funext j
        have hread : read (a • A) j = a * read A j := by
          rw [map_smul] <;> rfl
        rw [hread]
        by_cases hj : j ∈ H
        · have hBj : read B j = 0 := by
            by_contra hz
            exact hnone ⟨j, hj.1, hj.2, hz⟩
          have heval : read C j = coordinateProjection K G v j := congrFun hCv j
          rw [← hab, read_combo, hBj, mul_zero, add_zero,
            coordinateProjection_apply, Set.indicator_of_mem hj.1] at heval
          rw [coordinateProjection_apply, Set.indicator_of_mem hj]
          exact heval.symm
        · have hAj : read A j = 0 := by
            by_cases hjG : j ∈ G
            · by_contra hz
              exact hj ⟨hjG, hz⟩
            · exact (Coefficients.mem_supportedTests _ _ _).mp hA j hjG
          simp [hj, hAj]
      rw [hproj]
      exact haE
    have hHeq : H = G := hmin H hHstable hHG hHne
    obtain ⟨j, hj, hBj⟩ := supported_nonzero B hB hBne
    have hjH : j ∈ H := hHeq.symm ▸ hj
    exact hnone ⟨j, hj, hjH.2, hBj⟩
  · intro i hi
    obtain ⟨C, hC, hread⟩ := hvisible i hi
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hC
    by_cases hAi : read A i = 0
    · right
      intro hBi
      change read B i = 0 at hBi
      apply hread
      change read C i = 0
      simp only [← hab, read_combo, hAi, hBi, mul_zero, add_zero]
    · exact Or.inl hAi

#print axioms mixed_read_exists_of_minimal_section

end D4R21
