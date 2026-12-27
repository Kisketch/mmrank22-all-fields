import R21.SquareDifferentialMinorAggregation
set_option autoImplicit false


open Matrix

namespace SquareDifferentialMaxMinor

variable {D T : Type*} [CommRing D] [Nontrivial D]

/-- A nonzero square minor with injectively selected rows and columns. -/
def NonzeroMinor (A : Matrix T (Fin 6) D) (r : Fin 7) : Prop :=
  ∃ rows : Fin r.val → T, ∃ cols : Fin r.val → Fin 6,
    Function.Injective rows ∧ Function.Injective cols ∧ (A.submatrix rows cols).det ≠ 0

/-- The maximal order can be selected directly, including the empty minor;
    this does not invoke an echelon form or a rank-equality theorem. -/
theorem exists_maximal_nonzero_minor (A : Matrix T (Fin 6) D) :
    ∃ r : Fin 7, NonzeroMinor A r ∧
      ∀ s : Fin 7, r < s → ¬ NonzeroMinor A s := by
  classical
  let candidates : Finset (Fin 7) := Finset.univ.filter (NonzeroMinor A)
  have h0 : NonzeroMinor A 0 := by
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
    · intro a; exact Fin.elim0 a
    · intro a; exact Fin.elim0 a
    · simp
  have hne : candidates.Nonempty := ⟨0, by simp [candidates, h0]⟩
  let r := candidates.max' hne
  have hr : NonzeroMinor A r := (Finset.mem_filter.mp (Finset.max'_mem candidates hne)).2
  refine ⟨r, hr, ?_⟩
  intro s hrs hs
  have hs' : s ∈ candidates := by simp [candidates, hs]
  have hle : s ≤ r := Finset.le_max' candidates s hs'
  exact (not_le_of_gt hrs) hle

/-- For a finite family of polynomial evaluation matrices, choose each
    maximum-order nonzero minor and one point where all chosen minors are
    simultaneously nonzero.  Every larger injectively indexed minor is the
    zero polynomial. -/
theorem finite_family_simultaneous_maximal_minors
    {K Q G : Type*} [Field K] [Infinite K] [Fintype G]
    (A : G → Matrix T (Fin 6) (MvPolynomial Q K)) :
    ∃ r : G → Fin 7, ∃ rows : (g : G) → Fin (r g).val → T,
      ∃ cols : (g : G) → Fin (r g).val → Fin 6,
      (∀ g, Function.Injective (rows g) ∧ Function.Injective (cols g)) ∧
      (∃ η : Q → K, ∀ g, MvPolynomial.eval η ((A g).submatrix (rows g) (cols g)).det ≠ 0) ∧
      ∀ g (s : Fin 7), r g < s → ∀ (rr : Fin s.val → T) (cc : Fin s.val → Fin 6),
        Function.Injective rr → Function.Injective cc → ((A g).submatrix rr cc).det = 0 := by
  classical
  choose r hr hmax using fun g => exists_maximal_nonzero_minor (A g)
  choose rows cols hrows hcols hdet using hr
  have heval := MMRank.exists_eval_all_ne_zero
    (fun g => ((A g).submatrix (rows g) (cols g)).det) hdet
  refine ⟨r, rows, cols, ?_, heval, ?_⟩
  · intro g
    exact ⟨hrows g, hcols g⟩
  · intro g s hlt rr cc hrr hcc
    by_contra hne
    exact hmax g s hlt ⟨rr, cc, hrr, hcc, hne⟩

/-- Simultaneously avoid a separate finite family of prescribed nonzero
    polynomials while choosing all maximal-order minors. -/
theorem finite_family_maximal_minors_with_avoidance
    {K Q G H : Type*} [Field K] [Infinite K] [Fintype G] [Fintype H]
    (A : G → Matrix T (Fin 6) (MvPolynomial Q K))
    (avoid : H → MvPolynomial Q K) (havoid : ∀ h, avoid h ≠ 0) :
    ∃ r : G → Fin 7, ∃ rows : (g : G) → Fin (r g).val → T,
      ∃ cols : (g : G) → Fin (r g).val → Fin 6,
      (∀ g, Function.Injective (rows g) ∧ Function.Injective (cols g)) ∧
      (∃ η : Q → K,
        (∀ g, MvPolynomial.eval η ((A g).submatrix (rows g) (cols g)).det ≠ 0) ∧
        (∀ h, MvPolynomial.eval η (avoid h) ≠ 0)) ∧
      ∀ g (s : Fin 7), r g < s → ∀ (rr : Fin s.val → T) (cc : Fin s.val → Fin 6),
        Function.Injective rr → Function.Injective cc → ((A g).submatrix rr cc).det = 0 := by
  classical
  choose r hr hmax using fun g => exists_maximal_nonzero_minor (A g)
  choose rows cols hrows hcols hdet using hr
  let polynomials : G ⊕ H → MvPolynomial Q K :=
    Sum.elim (fun g => ((A g).submatrix (rows g) (cols g)).det) avoid
  have hpoly : ∀ x, polynomials x ≠ 0 := by
    intro x
    cases x with
    | inl g => exact hdet g
    | inr h => exact havoid h
  obtain ⟨η, heval⟩ := MMRank.exists_eval_all_ne_zero polynomials hpoly
  refine ⟨r, rows, cols, ?_, ?_, ?_⟩
  · intro g
    exact ⟨hrows g, hcols g⟩
  · exact ⟨η, fun g => heval (Sum.inl g), fun h => heval (Sum.inr h)⟩
  · intro g s hlt rr cc hrr hcc
    by_contra hne
    exact hmax g s hlt ⟨rr, cc, hrr, hcc, hne⟩

end SquareDifferentialMaxMinor
