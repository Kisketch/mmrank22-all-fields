import R21.SquareDifferentialSubsetSelection
import R21.SquareDifferentialLineSubstitution
set_option autoImplicit false


namespace SquareDifferentialActualSubsetSelection

variable {K Q S I : Type*} [Field K] [Infinite K]
  [Fintype Q] [Fintype S] [Fintype I] [DecidableEq Q] [DecidableEq I]
  [Nonempty Q] [Nonempty S]

/-- The actual unscaled square evaluation, with rows outside J zeroed. -/
noncomputable def actualSubsetPolynomial
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (J : Finset I) :
    Matrix I (Fin 6) (MvPolynomial Q K) :=
  SquareDifferentialSubsetSelection.maskedRows
    (SquareDifferentialLineSubstitution.actualPolynomial alg id) J

/-- Before choosing any conductor word, select actual maximum-order minors
    for every label subset at one supported observation and normalize there. -/
theorem normalized_actual_square_selection
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (hn : alg.toCoefficients.NonzeroTerms) (hq : 2 ≤ Fintype.card Q) :
    ∃ r : Finset I → Fin 7, ∃ rows : (J : Finset I) → Fin (r J).val → I,
      ∃ cols : (J : Finset I) → Fin (r J).val → Fin 6,
      (∀ J, Function.Injective (rows J) ∧ Function.Injective (cols J)) ∧
      (∀ J a, rows J a ∈ J) ∧
      (∃ η : Q → K, η ≠ 0 ∧
        (∀ J, MvPolynomial.eval η ((actualSubsetPolynomial alg J).submatrix (rows J) (cols J)).det ≠ 0) ∧
        ∃ u : I → Kˣ, ∃ h : (alg.rescale u).NormalizedHyperplaneCore,
          h.F = MMRank.coordinateHyperplane η) ∧
      ∀ J (s : Fin 7), r J < s → ∀ (rr : Fin s.val → I) (cc : Fin s.val → Fin 6),
        Function.Injective rr → Function.Injective cc → ((actualSubsetPolynomial alg J).submatrix rr cc).det = 0 := by
  exact SquareDifferentialSubsetSelection.normalized_selection_for_all_subsets
    alg hn hq (SquareDifferentialLineSubstitution.actualPolynomial alg id)

end SquareDifferentialActualSubsetSelection
