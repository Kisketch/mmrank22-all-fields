import R21.SquareDifferentialActualSubsetSelection
set_option autoImplicit false


namespace SquareDifferentialSelectionAvoid

variable {K Q S I : Type*} [Field K] [Infinite K]
  [Fintype Q] [Fintype S] [Fintype I] [DecidableEq Q] [DecidableEq I]
  [Nonempty Q] [Nonempty S]

/-- The actual all-subset square-minor selection can simultaneously avoid
    one further prescribed nonzero polynomial before normalization. -/
theorem normalized_actual_selection_with_extra_avoidance
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (hn : alg.toCoefficients.NonzeroTerms) (hq : 2 ≤ Fintype.card Q)
    (p : MvPolynomial Q K) (hp : p ≠ 0) :
    ∃ r : Finset I → Fin 7, ∃ rows : (J : Finset I) → Fin (r J).val → I,
      ∃ cols : (J : Finset I) → Fin (r J).val → Fin 6,
      (∀ J, Function.Injective (rows J) ∧ Function.Injective (cols J)) ∧
      (∀ J a, rows J a ∈ J) ∧
      (∃ η : Q → K, η ≠ 0 ∧ MvPolynomial.eval η p ≠ 0 ∧
        (∀ J, MvPolynomial.eval η
          ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix (rows J) (cols J)).det ≠ 0) ∧
        ∃ u : I → Kˣ, ∃ h : (alg.rescale u).NormalizedHyperplaneCore,
          h.F = MMRank.coordinateHyperplane η) ∧
      ∀ J (s : Fin 7), r J < s → ∀ (rr : Fin s.val → I) (cc : Fin s.val → Fin 6),
        Function.Injective rr → Function.Injective cc →
          ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix rr cc).det = 0 := by
  classical
  let A := SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg
  choose r hr hmax using fun J => SquareDifferentialMaxMinor.exists_maximal_nonzero_minor (A J)
  choose rows cols hrows hcols hdet using hr
  let tests : Finset I ⊕ Unit → MvPolynomial Q K :=
    Sum.elim (fun J => ((A J).submatrix (rows J) (cols J)).det) (fun _ => p)
  have htests : ∀ x, tests x ≠ 0 := by
    intro x
    cases x with
    | inl J => exact hdet J
    | inr _ => exact hp
  obtain ⟨g, hg, hgood⟩ := alg.polynomial_open_supported_columns_with hn hq tests htests
  obtain ⟨η, hηg⟩ := MMRank.exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨hη, hcol, ha, hb, hnz, hall⟩ := hgood η (hηg ())
  obtain ⟨u, h, hF⟩ := alg.exists_rescale_normalized_hyperplane_of_supported hn η hη hcol ha hb hnz
  refine ⟨r, rows, cols, ?_, ?_, ?_, ?_⟩
  · intro J
    exact ⟨hrows J, hcols J⟩
  · intro J a
    by_contra hnot
    have hz : ((A J).submatrix (rows J) (cols J)).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero a
      intro b
      simp [A, SquareDifferentialActualSubsetSelection.actualSubsetPolynomial,
        SquareDifferentialSubsetSelection.maskedRows, hnot]
    have hv := hall (Sum.inl J)
    change MvPolynomial.eval η ((A J).submatrix (rows J) (cols J)).det ≠ 0 at hv
    rw [hz, map_zero] at hv
    exact hv rfl
  · refine ⟨η, hη, hall (Sum.inr ()), ?_, u, h, hF⟩
    intro J
    exact hall (Sum.inl J)
  · intro J s hlt rr cc hrr hcc
    by_contra hne
    exact hmax J s hlt ⟨rr, cc, hrr, hcc, hne⟩

end SquareDifferentialSelectionAvoid
