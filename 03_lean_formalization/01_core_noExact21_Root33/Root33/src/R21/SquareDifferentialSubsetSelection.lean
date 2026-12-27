import R21.SquareDifferentialMaxMinorNormalized
set_option autoImplicit false


namespace SquareDifferentialSubsetSelection

variable {K Q S I : Type*} [Field K] [Infinite K]
  [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]
  [Nonempty Q] [Nonempty S]

/-- Keep the common label type and zero every row outside a selected subset. -/
noncomputable def maskedRows (E : Matrix I (Fin 6) (MvPolynomial Q K)) (J : Finset I) :
    Matrix I (Fin 6) (MvPolynomial Q K) :=
  fun i j => if i ∈ J then E i j else 0

/-- All finite label subsets get maximal polynomial minors at one actual
    supported generic observation, followed by normalization at that point.
    Every selected pivot row lies in its subset, including vacuous order zero. -/
theorem normalized_selection_for_all_subsets
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (hn : alg.toCoefficients.NonzeroTerms) (hq : 2 ≤ Fintype.card Q)
    (E : Matrix I (Fin 6) (MvPolynomial Q K)) :
    ∃ r : Finset I → Fin 7, ∃ rows : (J : Finset I) → Fin (r J).val → I,
      ∃ cols : (J : Finset I) → Fin (r J).val → Fin 6,
      (∀ J, Function.Injective (rows J) ∧ Function.Injective (cols J)) ∧
      (∀ J a, rows J a ∈ J) ∧
      (∃ η : Q → K, η ≠ 0 ∧
        (∀ J, MvPolynomial.eval η ((maskedRows E J).submatrix (rows J) (cols J)).det ≠ 0) ∧
        ∃ u : I → Kˣ, ∃ h : (alg.rescale u).NormalizedHyperplaneCore,
          h.F = MMRank.coordinateHyperplane η) ∧
      ∀ J (s : Fin 7), r J < s → ∀ (rr : Fin s.val → I) (cc : Fin s.val → Fin 6),
        Function.Injective rr → Function.Injective cc → ((maskedRows E J).submatrix rr cc).det = 0 := by
  classical
  obtain ⟨r, rows, cols, hinj, ⟨η, hη, hminor, u, h, hF⟩, hmax⟩ :=
    SquareDifferentialMaxMinorNormalized.normalized_algorithm_with_simultaneous_maximal_minors
      alg hn hq (maskedRows E)
  refine ⟨r, rows, cols, hinj, ?_, ?_, hmax⟩
  · intro J a
    by_contra hnot
    have hz : ((maskedRows E J).submatrix (rows J) (cols J)).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero a
      intro b
      simp [maskedRows, hnot]
    have hv := hminor J
    rw [hz, map_zero] at hv
    exact hv rfl
  · exact ⟨η, hη, hminor, u, h, hF⟩

end SquareDifferentialSubsetSelection
