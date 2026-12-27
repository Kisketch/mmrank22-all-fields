import R21.SquareDifferentialMaxMinor
import MMRank.NormalizedHyperplane
set_option autoImplicit false


namespace SquareDifferentialMaxMinorNormalized

variable {K Q S I G T : Type*} [Field K] [Infinite K]
  [Fintype Q] [Fintype S] [Fintype I] [Fintype G]
  [Nonempty Q] [Nonempty S]

/-- Pick maximal polynomial minors for a finite matrix family at the same
    actual supported generic observation, then normalize the algorithm at
    that fixed observation. -/
theorem normalized_algorithm_with_simultaneous_maximal_minors
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (hn : alg.toCoefficients.NonzeroTerms) (hq : 2 ≤ Fintype.card Q)
    (A : G → Matrix T (Fin 6) (MvPolynomial Q K)) :
    ∃ r : G → Fin 7, ∃ rows : (g : G) → Fin (r g).val → T,
      ∃ cols : (g : G) → Fin (r g).val → Fin 6,
      (∀ g, Function.Injective (rows g) ∧ Function.Injective (cols g)) ∧
      (∃ η : Q → K, η ≠ 0 ∧
        (∀ g, MvPolynomial.eval η ((A g).submatrix (rows g) (cols g)).det ≠ 0) ∧
        ∃ u : I → Kˣ, ∃ h : (alg.rescale u).NormalizedHyperplaneCore,
          h.F = MMRank.coordinateHyperplane η) ∧
      ∀ g (s : Fin 7), r g < s → ∀ (rr : Fin s.val → T) (cc : Fin s.val → Fin 6),
        Function.Injective rr → Function.Injective cc → ((A g).submatrix rr cc).det = 0 := by
  classical
  choose r hr hmax using fun g => SquareDifferentialMaxMinor.exists_maximal_nonzero_minor (A g)
  choose rows cols hrows hcols hdet using hr
  let minor : G → MvPolynomial Q K := fun g => ((A g).submatrix (rows g) (cols g)).det
  obtain ⟨p, hp, hgood⟩ := alg.polynomial_open_supported_columns_with hn hq minor hdet
  obtain ⟨η, hηp⟩ := MMRank.exists_eval_all_ne_zero (fun _ : Unit => p) (fun _ => hp)
  obtain ⟨hη, hcol, ha, hb, hnz, hminors⟩ := hgood η (hηp ())
  obtain ⟨u, h, hF⟩ := alg.exists_rescale_normalized_hyperplane_of_supported hn η hη hcol ha hb hnz
  refine ⟨r, rows, cols, ?_, ?_, ?_⟩
  · intro g
    exact ⟨hrows g, hcols g⟩
  · exact ⟨η, hη, hminors, u, h, hF⟩
  · intro g s hlt rr cc hrr hcc
    by_contra hne
    exact hmax g s hlt ⟨rr, cc, hrr, hcc, hne⟩

end SquareDifferentialMaxMinorNormalized
