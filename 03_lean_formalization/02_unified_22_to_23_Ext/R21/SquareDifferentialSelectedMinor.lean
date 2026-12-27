import R21.SquareDifferentialLineSubstitution
import R21.SquareDifferentialMinorAggregation
import Mathlib.Logic.Equiv.Set
set_option autoImplicit false


open Matrix

namespace SquareDifferentialSelectedMinor

/-- Free columns are exactly the complement of the given pivot embedding. -/
abbrev FreeColumns {r : ℕ} (cols : Fin r → Fin 6) :=
  {j : Fin 6 // j ∉ Set.range cols}

/-- Preserve the numbering of pivot columns, and leave free columns as a subtype. -/
noncomputable def columnSplit {r : ℕ} (cols : Fin r → Fin 6) (hcols : Function.Injective cols) :
    Fin 6 ≃ Fin r ⊕ FreeColumns cols := by
  classical
  exact (Equiv.sumCompl fun j => j ∈ Set.range cols).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective cols hcols).symm (Equiv.refl _))

@[simp] theorem columnSplit_symm_inl {r : ℕ} (cols : Fin r → Fin 6)
    (hcols : Function.Injective cols) (i : Fin r) :
    (columnSplit cols hcols).symm (Sum.inl i) = cols i := by
  classical
  rfl

@[simp] theorem columnSplit_symm_inr {r : ℕ} (cols : Fin r → Fin 6)
    (hcols : Function.Injective cols) (j : FreeColumns cols) :
    (columnSplit cols hcols).symm (Sum.inr j) = j.val := by
  classical
  rfl

@[simp] theorem columnSplit_apply_pivot {r : ℕ} (cols : Fin r → Fin 6)
    (hcols : Function.Injective cols) (i : Fin r) :
    columnSplit cols hcols (cols i) = Sum.inl i := by
  apply (columnSplit cols hcols).symm.injective
  simp

@[simp] theorem columnSplit_apply_free {r : ℕ} (cols : Fin r → Fin 6)
    (hcols : Function.Injective cols) (j : FreeColumns cols) :
    columnSplit cols hcols j.val = Sum.inr j := by
  apply (columnSplit cols hcols).symm.injective
  simp

/-- Add one last row or column to a selection without changing the old indices. -/
def appendOne {R T : Type*} (selected : R → T) (next : T) : R ⊕ Unit → T :=
  Sum.elim selected (fun _ => next)

theorem appendOne_injective {R T : Type*} {selected : R → T} {next : T}
    (hselected : Function.Injective selected) (hnext : next ∉ Set.range selected) :
    Function.Injective (appendOne selected next) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hselected h)
    | inr j => exact (hnext ⟨i, h⟩).elim
  | inr i =>
    cases j with
    | inl j => exact (hnext ⟨j, h.symm⟩).elim
    | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)

section Matrices

variable {D T : Type*} [CommRing D]

/-- A maximal pivot can be bordered by an unused column. A repeated row
    makes the determinant zero directly; a new row yields a larger minor. -/
theorem selected_border_eq_zero
    (A : Matrix T (Fin 6) D) (r : Fin 7)
    (rows : Fin r.val → T) (cols : Fin r.val → Fin 6)
    (hrows : Function.Injective rows) (hcols : Function.Injective cols)
    (larger : ∀ s : Fin 7, r < s → ∀ (rr : Fin s.val → T) (cc : Fin s.val → Fin 6),
      Function.Injective rr → Function.Injective cc → (A.submatrix rr cc).det = 0)
    (t : T) (j : FreeColumns cols) :
    (A.submatrix (appendOne rows t) (appendOne cols j.val)).det = 0 := by
  classical
  by_cases ht : t ∈ Set.range rows
  · obtain ⟨i, hi⟩ := ht
    apply Matrix.det_zero_of_row_eq (show (Sum.inl i : Fin r.val ⊕ Unit) ≠ Sum.inr () from by simp)
    funext c
    simp [appendOne, hi]
  · have hir := appendOne_injective hrows ht
    have hic := appendOne_injective hcols j.property
    have cardBound : r.val + 1 ≤ 6 := by
      simpa using Fintype.card_le_of_injective (appendOne cols j.val) hic
    let s : Fin 7 := ⟨r.val + 1, Nat.lt_succ_of_le cardBound⟩
    have hs : r < s := by
      change r.val < r.val + 1
      exact Nat.lt_succ_self _
    let reindex : Fin s.val ≃ Fin r.val ⊕ Unit := Fintype.equivOfCardEq (by simp [s])
    have hz := larger s hs (appendOne rows t ∘ reindex) (appendOne cols j.val ∘ reindex)
      (hir.comp reindex.injective) (hic.comp reindex.injective)
    have hreindex := Matrix.det_submatrix_equiv_self reindex
      (A.submatrix (appendOne rows t) (appendOne cols j.val))
    exact hreindex.symm.trans hz

end Matrices

section Actual

open scoped Polynomial
open SquareDifferentialSixCoordinates SquareDifferentialLineSubstitution

variable {K Q S I T : Type*} [Field K] [Fintype Q] [Fintype S] [Fintype I]
  [DecidableEq Q] [Nonempty S]

/-- The actual normalized pivot has the same nonzero determinant at the base of
    each coordinate line, given by the original minor times the pivot row factors. -/
theorem actual_selected_minor_basepoint
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (η : Q → K)
    (label : T → I) (r : Fin 7) (rows : Fin r.val → T) (cols : Fin r.val → Fin 6)
    (hcols : Function.Injective cols) (ξ : Q) :
    Polynomial.eval 0 (Matrix.of fun i j =>
      actualEval (alg.rescale u) η label (columnSplit cols hcols) ξ (rows i) (Sum.inl j)).det =
      (∏ i, squareScale u (label (rows i))) *
      MvPolynomial.eval η ((actualPolynomial alg label).submatrix rows cols).det := by
  simpa using actualEval_rescaled_minor_basepoint alg u η label (columnSplit cols hcols) ξ rows cols

/-- Every single-free-column border of the actual pivot is zero along each
    coordinate line once all larger polynomial minors on these rows vanish. -/
theorem actual_single_border_of_maximal
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (η : Q → K)
    (label : T → I) (r : Fin 7) (rows : Fin r.val → T) (cols : Fin r.val → Fin 6)
    (hrows : Function.Injective rows) (hcols : Function.Injective cols)
    (larger : ∀ s : Fin 7, r < s → ∀ (rr : Fin s.val → T) (cc : Fin s.val → Fin 6),
      Function.Injective rr → Function.Injective cc →
        ((actualPolynomial alg label).submatrix rr cc).det = 0)
    (ξ : Q) (t : T) (j : FreeColumns cols) :
    (Matrix.fromBlocks
      (Matrix.of fun i l =>
        actualEval (alg.rescale u) η label (columnSplit cols hcols) ξ (rows i) (Sum.inl l))
      (show Matrix (Fin r.val) Unit K[X] from fun i _ =>
        actualEval (alg.rescale u) η label (columnSplit cols hcols) ξ (rows i) (Sum.inr j))
      (show Matrix Unit (Fin r.val) K[X] from fun _ l =>
        actualEval (alg.rescale u) η label (columnSplit cols hcols) ξ t (Sum.inl l))
      (show Matrix Unit Unit K[X] from fun _ _ =>
        actualEval (alg.rescale u) η label (columnSplit cols hcols) ξ t (Sum.inr j))).det = 0 := by
  classical
  have hzero := selected_border_eq_zero (actualPolynomial alg label) r rows cols hrows hcols larger t j
  have hz := actualEval_rescaled_minor_eq_zero alg u η label (columnSplit cols hcols) ξ
    (appendOne rows t) (appendOne cols j.val) hzero
  convert hz using 2
  apply Matrix.ext
  intro i l
  cases i <;> cases l <;> simp [appendOne, Matrix.fromBlocks]

end Actual

end SquareDifferentialSelectedMinor
