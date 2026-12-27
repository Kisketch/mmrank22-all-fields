import R21.SquareDifferentialActualSubsetSelection
import R21.SquareDifferentialSelectedMinor
set_option autoImplicit false


open Matrix
open scoped BigOperators

namespace SquareDifferentialGenericFull

variable {K Q S I : Type*} [Field K] [IsAlgClosed K] [Infinite K]
  [Fintype Q] [Fintype S] [Fintype I] [DecidableEq Q] [DecidableEq I]
  [Nonempty Q] [Nonempty S]

/-- The exact finite support of a conductor word. -/
noncomputable def conductorSupport (z : I → K) : Finset I := by
  classical
  exact Finset.univ.filter fun i => z i ≠ 0

theorem mem_conductorSupport (z : I → K) (i : I) :
    i ∈ conductorSupport z ↔ z i ≠ 0 := by
  classical
  simp [conductorSupport]

/-- One supported generic observation and one normalization work for every
    nonzero second-conductor word of that normalized actual algorithm. -/
theorem exists_normalized_square_full_on_each_conductor_support
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (hn : alg.toCoefficients.NonzeroTerms) (hq : 2 ≤ Fintype.card Q)
 :
    ∃ η : Q → K, η ≠ 0 ∧ ∃ u : I → Kˣ,
      ∃ h : (alg.rescale u).NormalizedHyperplaneCore,
        h.F = MMRank.coordinateHyperplane η ∧
        ∀ z : I → K,
          z ∈ MMRank.conductor ((alg.rescale u).toCoefficients.betaInto h.F)
            ((alg.rescale u).toCoefficients.alphaOn h.F) → z ≠ 0 →
          Module.finrank K
            ((SquareDifferentialRankBridge.actualRestrictedRead (alg.rescale u) η
                (Subtype.val : ↥(conductorSupport z) → I)).range *
             (SquareDifferentialRankBridge.actualRestrictedRead (alg.rescale u) η
                (Subtype.val : ↥(conductorSupport z) → I)).range) = 6 := by
  classical
  obtain ⟨r, rows, cols, hinj, hrow, ⟨η, hη, hminor, u, h, hF⟩, hmax⟩ :=
    SquareDifferentialActualSubsetSelection.normalized_actual_square_selection alg hn hq
  refine ⟨η, hη, u, h, hF, ?_⟩
  intro z hz z_nonzero
  let J := conductorSupport z
  let piv : Fin (r J).val → ↥J := fun a => ⟨rows J a, hrow J a⟩
  let label : ↥J → I := Subtype.val
  let split := SquareDifferentialSelectedMinor.columnSplit (cols J) (hinj J).2
  have hpiv : Function.Injective piv := by
    intro a b heq
    apply (hinj J).1
    exact congrArg Subtype.val heq
  have hselected : MvPolynomial.eval η
      ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix piv (cols J)).det ≠ 0 := by
    have heq : ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix piv (cols J)) =
        ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix (rows J) (cols J)) := by
      apply Matrix.ext
      intro a b
      simp [SquareDifferentialActualSubsetSelection.actualSubsetPolynomial,
        SquareDifferentialSubsetSelection.maskedRows,
        SquareDifferentialLineSubstitution.actualPolynomial, piv, label, hrow J a]
    rw [heq]
    exact hminor J
  have hlarger : ∀ s : Fin 7, r J < s → ∀ (rr : Fin s.val → ↥J) (cc : Fin s.val → Fin 6),
      Function.Injective rr → Function.Injective cc →
        ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix rr cc).det = 0 := by
    intro s hlt rr cc hrr hcc
    have hrr' : Function.Injective (fun a => (rr a).val) := Subtype.val_injective.comp hrr
    have hz' := hmax J s hlt (fun a => (rr a).val) cc hrr' hcc
    have heq : ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix rr cc) =
        ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix
          (fun a => (rr a).val) cc) := by
      apply Matrix.ext
      intro a b
      simp [SquareDifferentialActualSubsetSelection.actualSubsetPolynomial,
        SquareDifferentialSubsetSelection.maskedRows,
        SquareDifferentialLineSubstitution.actualPolynomial, label, (rr a).property]
    rwa [heq]
  let δ : K := (∏ a : Fin (r J).val, SquareDifferentialLineSubstitution.squareScale u (label (piv a))) *
      MvPolynomial.eval η ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix piv (cols J)).det
  have hδ : δ ≠ 0 := by
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun a _ => SquareDifferentialLineSubstitution.squareScale_ne_zero u _)
    · exact hselected
  have hdet : ∀ ξ,
      Polynomial.eval 0 (Matrix.of fun a b => SquareDifferentialSixCoordinates.actualEval
        (alg.rescale u) η label split ξ (piv a) (Sum.inl b)).det = δ := by
    intro ξ
    exact SquareDifferentialSelectedMinor.actual_selected_minor_basepoint alg u η label
      (r J) piv (cols J) (hinj J).2 ξ
  have hborder : ∀ ξ (t : ↥J) s,
      (Matrix.fromBlocks
        (Matrix.of fun a b => SquareDifferentialSixCoordinates.actualEval
          (alg.rescale u) η label split ξ (piv a) (Sum.inl b))
        (show Matrix (Fin (r J).val) Unit (Polynomial K) from fun a _ =>
          SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ (piv a) (Sum.inr s))
        (show Matrix Unit (Fin (r J).val) (Polynomial K) from fun _ a =>
          SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ t (Sum.inl a))
        (show Matrix Unit Unit (Polynomial K) from fun _ _ =>
          SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ t (Sum.inr s))).det = 0 := by
    intro ξ t s
    exact SquareDifferentialSelectedMinor.actual_single_border_of_maximal alg u η label
      (r J) piv (cols J) hpiv (hinj J).2 hlarger ξ t s
  apply SquareDifferentialMinorAggregation.actual_support_square_finrank_from_single_minors
    (alg.rescale u) h η hη hF z hz z_nonzero J
    (mem_conductorSupport z) split piv δ hδ hdet hborder

end SquareDifferentialGenericFull
