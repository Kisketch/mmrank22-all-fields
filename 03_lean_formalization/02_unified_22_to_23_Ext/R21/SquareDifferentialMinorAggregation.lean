import R21.SquareDifferentialRankBridge
set_option autoImplicit false


open Matrix Polynomial
open scoped BigOperators

namespace SquareDifferentialMinorAggregation

variable {K R F : Type*} [Field K] [Fintype R] [Fintype F]
  [DecidableEq R] [DecidableEq F]

/-- Determinant in a fixed updated column is linear in the replacement column. -/
theorem updated_column_sum_zero {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N K[X]) (j : N) (v : F → N → K[X]) (a : F → K[X])
    (h : ∀ s, (M.updateCol j (v s)).det = 0) :
    (M.updateCol j (∑ s, a s • v s)).det = 0 := by
  calc
    _ = M.cramer (∑ s, a s • v s) j := (Matrix.cramer_apply M _ j).symm
    _ = ∑ s, a s * M.cramer (v s) j := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = 0 := by simp only [Matrix.cramer_apply, h, mul_zero, Finset.sum_const_zero]

/-- Vanishing each single-free-column bordered determinant implies the
    aggregated bordered determinant used by the exact-support theorem. -/
theorem aggregated_border_from_single_columns
    (B : Matrix R R K[X]) (Cmat : Matrix R F K[X]) (e : R → K[X])
    (d : F → K[X]) (qfree : F → K)
    (h : ∀ s,
      (Matrix.fromBlocks B
        (show Matrix R Unit K[X] from fun r _ => Cmat r s)
        (show Matrix Unit R K[X] from fun _ r => e r)
        (show Matrix Unit Unit K[X] from fun _ _ => d s)).det = 0) :
    (Matrix.fromBlocks B
      (show Matrix R Unit K[X] from fun r _ =>
        SquareDifferentialBlockExtension.aggregate Cmat qfree r)
      (show Matrix Unit R K[X] from fun _ r => e r)
      (show Matrix Unit Unit K[X] from fun _ _ =>
        SquareDifferentialBlockExtension.aggregate (show Matrix Unit F K[X] from fun _ s => d s) qfree ())).det = 0 := by
  classical
  let M : Matrix (R ⊕ Unit) (R ⊕ Unit) K[X] :=
    Matrix.fromBlocks B (0 : Matrix R Unit K[X])
      (show Matrix Unit R K[X] from fun _ r => e r) (0 : Matrix Unit Unit K[X])
  let v : F → R ⊕ Unit → K[X] := fun s => Sum.elim (fun r => Cmat r s) (fun _ => d s)
  have hs : ∀ s, (M.updateCol (Sum.inr ()) (v s)).det = 0 := by
    intro s
    have heq : M.updateCol (Sum.inr ()) (v s) =
      Matrix.fromBlocks B (show Matrix R Unit K[X] from fun r _ => Cmat r s)
        (show Matrix Unit R K[X] from fun _ r => e r)
        (show Matrix Unit Unit K[X] from fun _ _ => d s) := by
      apply Matrix.ext
      intro i j
      cases i with
      | inl i =>
        cases j with
        | inl j => simp only [Matrix.updateCol_apply, Sum.inl_ne_inr, ↓reduceIte]; rfl
        | inr j => cases j; simp only [Matrix.updateCol_apply, ↓reduceIte]; rfl
      | inr i =>
        cases i
        cases j with
        | inl j => simp only [Matrix.updateCol_apply, Sum.inl_ne_inr, ↓reduceIte]; rfl
        | inr j => cases j; simp only [Matrix.updateCol_apply, ↓reduceIte]; rfl
    rw [heq]
    exact h s
  have hsum := updated_column_sum_zero M (Sum.inr ()) v (fun s => C (qfree s)) hs
  have heq : M.updateCol (Sum.inr ()) (∑ s, C (qfree s) • v s) =
    Matrix.fromBlocks B
      (show Matrix R Unit K[X] from fun r _ => SquareDifferentialBlockExtension.aggregate Cmat qfree r)
      (show Matrix Unit R K[X] from fun _ r => e r)
      (show Matrix Unit Unit K[X] from fun _ _ =>
        SquareDifferentialBlockExtension.aggregate (show Matrix Unit F K[X] from fun _ s => d s) qfree ()) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp only [Matrix.updateCol_apply, Sum.inl_ne_inr, ↓reduceIte]; rfl
      | inr j =>
        cases j
        simp only [Matrix.updateCol_apply, ↓reduceIte]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ s, C (qfree s) * Cmat i s) =
          ∑ s, Cmat i s * C (qfree s)
        simp [mul_comm]
    | inr i =>
      cases i
      cases j with
      | inl j => simp only [Matrix.updateCol_apply, Sum.inl_ne_inr, ↓reduceIte]; rfl
      | inr j =>
        cases j
        simp only [Matrix.updateCol_apply, ↓reduceIte]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ s, C (qfree s) * d s) = ∑ s, d s * C (qfree s)
        simp [mul_comm]
  rwa [heq] at hsum

section Actual

variable {Q S I T : Type*} [Fintype Q] [Fintype S] [Fintype I]
  [DecidableEq Q] [DecidableEq I] [Nonempty S]

/-- On the exact conductor support, single-free-column bordered minors
    suffice for the restricted actual square-word dimension to be six. -/
theorem actual_support_square_finrank_from_single_minors [IsAlgClosed K]
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (h : alg.NormalizedHyperplaneCore) (η : Q → K)
    (hη : η ≠ 0) (hF : h.F = MMRank.coordinateHyperplane η)
    (z : I → K) (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) (z_nonzero : z ≠ 0)
    (support : Finset I) (support_exact : ∀ i, i ∈ support ↔ z i ≠ 0)
    (split : Fin 6 ≃ R ⊕ F) (pivot : R → ↥support)
    (δ : K) (hδ : δ ≠ 0)
    (det_at_zero : ∀ ξ,
      eval 0 (Matrix.of fun r s => SquareDifferentialSixCoordinates.actualEval
        alg η (Subtype.val : ↥support → I) split ξ (pivot r) (Sum.inl s)).det = δ)
    (single_bordered : ∀ ξ (t : ↥support) s,
      (Matrix.fromBlocks
        (Matrix.of fun r r' => SquareDifferentialSixCoordinates.actualEval
          alg η (Subtype.val : ↥support → I) split ξ (pivot r) (Sum.inl r'))
        (show Matrix R Unit K[X] from fun r _ => SquareDifferentialSixCoordinates.actualEval
          alg η (Subtype.val : ↥support → I) split ξ (pivot r) (Sum.inr s))
        (show Matrix Unit R K[X] from fun _ r => SquareDifferentialSixCoordinates.actualEval
          alg η (Subtype.val : ↥support → I) split ξ t (Sum.inl r))
        (show Matrix Unit Unit K[X] from fun _ _ => SquareDifferentialSixCoordinates.actualEval
          alg η (Subtype.val : ↥support → I) split ξ t (Sum.inr s))).det = 0) :
    Module.finrank K
      ((SquareDifferentialRankBridge.actualRestrictedRead alg η (Subtype.val : ↥support → I)).range *
       (SquareDifferentialRankBridge.actualRestrictedRead alg η (Subtype.val : ↥support → I)).range) = 6 := by
  classical
  apply SquareDifferentialRankBridge.actual_support_square_finrank_six_from_minors
    alg h η hη hF z hz z_nonzero support support_exact split pivot δ hδ det_at_zero
  intro v _ ξ t
  exact aggregated_border_from_single_columns
    (Matrix.of fun r r' => SquareDifferentialSixCoordinates.actualEval
      alg η (Subtype.val : ↥support → I) split ξ (pivot r) (Sum.inl r'))
    (Matrix.of fun r s => SquareDifferentialSixCoordinates.actualEval
      alg η (Subtype.val : ↥support → I) split ξ (pivot r) (Sum.inr s))
    (fun r => SquareDifferentialSixCoordinates.actualEval
      alg η (Subtype.val : ↥support → I) split ξ t (Sum.inl r))
    (fun s => SquareDifferentialSixCoordinates.actualEval
      alg η (Subtype.val : ↥support → I) split ξ t (Sum.inr s))
    (fun s => v (split.symm (Sum.inr s))) (single_bordered ξ t)

end Actual

end SquareDifferentialMinorAggregation
