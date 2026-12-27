import R21.SquareDifferentialSixCoordinates
set_option autoImplicit false


open Matrix Polynomial SquareDifferentialSixCoordinates
open scoped BigOperators

namespace SquareDifferentialRankBridge

variable {K T : Type*} [Field K] [Fintype T]

/-- The three actual first-read words restricted to the selected labels. -/
def readWord (m : T → Fin 3 → K) (a : Fin 3) : T → K := fun t => m t a

def readSpace (m : T → Fin 3 → K) : Submodule K (T → K) :=
  Submodule.span K (Set.range (readWord m))

/-- The constant coefficient of the same six evaluation columns used in
    the actual minor-based theorem. -/
noncomputable def squareMatrix (m : T → Fin 3 → K) : Matrix T (Fin 6) K :=
  fun t j => (evaluationColumn pairIndex (fun a => C (m t a)) j).coeff 0

/-- The six coefficient tuple recovers every symmetric 3 by 3 matrix. -/
def symmetricCoordinates (q : Fin 3 → Fin 3 → K) : Fin 6 → K :=
  ![q 0 0, q 0 1, q 0 2, q 1 1, q 1 2, q 2 2]

theorem symmetric_reconstruction (q : Fin 3 → Fin 3 → K)
    (h : ∀ a b, q a b = q b a) (a b : Fin 3) :
    symmetricCoordinates q (pairIndex a b) = q a b := by
  fin_cases a <;> fin_cases b <;> simp [symmetricCoordinates, pairIndex, h 0 1, h 0 2, h 1 2]

/-- Each of the six columns belongs to the product of the actual read space. -/
theorem column_mem_square (m : T → Fin 3 → K) (j : Fin 6) :
    (squareMatrix m).col j ∈ readSpace m * readSpace m := by
  have hw (a b : Fin 3) : readWord m a * readWord m b ∈ readSpace m * readSpace m :=
    Submodule.mul_mem_mul (Submodule.subset_span ⟨a, rfl⟩)
      (Submodule.subset_span ⟨b, rfl⟩)
  fin_cases j
  · convert hw 0 0 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]
  · convert hw 0 1 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col] <;> ring
  · convert hw 0 2 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col] <;> ring
  · convert hw 1 1 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]
  · convert hw 1 2 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col] <;> ring
  · convert hw 2 2 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]

/-- In every characteristic, every quadratic product is in the six-column range. -/
theorem quadratic_product_mem_range (m : T → Fin 3 → K)
    (a b : Fin 3) : readWord m a * readWord m b ∈ (squareMatrix m).mulVecLin.range := by
  have hcol (j : Fin 6) : (squareMatrix m).col j ∈ (squareMatrix m).mulVecLin.range := by
    refine ⟨Pi.single j 1, ?_⟩
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]
  fin_cases a <;> fin_cases b
  · convert hcol 0 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]
  · convert hcol 1 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]  <;> ring
  · convert hcol 2 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]  <;> ring
  · convert hcol 1 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]  <;> ring
  · convert hcol 3 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]
  · convert hcol 4 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]  <;> ring
  · convert hcol 2 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]  <;> ring
  · convert hcol 4 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]  <;> ring
  · convert hcol 5 using 1 <;> ext t <;>
      simp [squareMatrix, evaluationColumn, pairIndex, Fin.sum_univ_succ, readWord, Matrix.col]

theorem range_eq_square (m : T → Fin 3 → K) :
    (squareMatrix m).mulVecLin.range = readSpace m * readSpace m := by
  apply le_antisymm
  · rw [Matrix.range_mulVecLin]
    exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact column_mem_square m j)
  · rw [readSpace, Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, rfl⟩
    exact quadratic_product_mem_range m a b

/-- A trivial six-coordinate kernel gives the exact dimension of the
    restricted square-word space, not merely of an auxiliary map. -/
theorem square_finrank_six_of_kernel_zero (m : T → Fin 3 → K)

    (hkernel : ∀ v : Fin 6 → K, (squareMatrix m).mulVec v = 0 → v = 0) :
    Module.finrank K (readSpace m * readSpace m) = 6 := by
  have hinj : Function.Injective (squareMatrix m).mulVecLin := by
    intro v w heq
    apply sub_eq_zero.mp
    apply hkernel
    have hh : (squareMatrix m).mulVecLin (v - w) = 0 := by
      rw [map_sub, heq, sub_self]
    simpa only [Matrix.mulVecLin_apply] using hh
  rw [← range_eq_square m ]
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_range_of_inj hinj

section Actual

variable {Q S I R F : Type*} [Fintype Q] [Fintype S] [Fintype I]
  [DecidableEq Q] [Nonempty S] [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F]

/-- Actual first coefficient words, restricted to the chosen labels. -/
def labelRestrict (label : T → I) : (I → K) →ₗ[K] (T → K) where
  toFun w t := w (label t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def actualRestrictedRead
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (η : Q → K) (label : T → I) :
    (Fin 3 → K) →ₗ[K] (T → K) :=
  (labelRestrict label).comp (SquareDifferentialFirstRead.firstRead alg η)

/-- The three basis reads span the full restricted actual first-read image. -/
theorem readSpace_eq_actual_range
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (η : Q → K) (label : T → I) :
    readSpace (fun t a => SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) (label t)) =
      (actualRestrictedRead alg η label).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨Pi.single a 1, rfl⟩
  · rintro w ⟨v, rfl⟩
    have heq : actualRestrictedRead alg η label v =
        ∑ a, v a • readWord
          (fun t a => SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) (label t)) a := by
      funext t
      change SquareDifferentialFirstRead.firstRead alg η v (label t) = _
      rw [SquareDifferentialFirstRead.firstRead_basis_formula]
      simp [readWord]
    rw [heq]
    apply Submodule.sum_mem
    intro a _
    exact (readSpace _).smul_mem (v a) (Submodule.subset_span ⟨a, rfl⟩)

/-- At t=0 the polynomial support-evaluation row is exactly the six-column
    restricted square-read matrix, with the same column permutation. -/
theorem actualEval_at_zero
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (η : Q → K)
    (label : T → I) (split : Fin 6 ≃ R ⊕ F) (ξ : Q) (t : T) (j : R ⊕ F) :
    eval 0 (actualEval alg η label split ξ t j) =
      squareMatrix (fun t a => SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) (label t))
        t (split.symm j) := by
  classical
  simp [actualEval, evalBlock, actualJet, squareMatrix, evaluationColumn,
    coeff_zero_eq_eval_zero, Equiv.apply_eq_iff_eq_symm_apply, eval_finsetSum,
    apply_ite, eval_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [coeff_zero_eq_eval_zero]

/-- A kernel vector of the actual support evaluation matrix supplies the
    pivot-row basepoint equation for any column split. -/
theorem pivot_base_eq_from_square_kernel
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (η : Q → K)
    (label : T → I) (split : Fin 6 ≃ R ⊕ F) (pivot : R → T)
    (v : Fin 6 → K)
    (hkernel : (squareMatrix (fun t a => SquareDifferentialFirstRead.firstRead alg η
      (Pi.single a 1) (label t))).mulVec v = 0) (ξ : Q) :
    ((Matrix.of fun r s => actualEval alg η label split ξ (pivot r) (Sum.inl s)).map (eval 0)).mulVec
        (fun r => v (split.symm (Sum.inl r))) +
      ((Matrix.of fun r s => actualEval alg η label split ξ (pivot r) (Sum.inr s)).map (eval 0)).mulVec
        (fun s => v (split.symm (Sum.inr s))) = 0 := by
  classical
  ext r
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
  simp_rw [actualEval_at_zero]
  let g : R ⊕ F → K := fun x => squareMatrix
    (fun t a => SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) (label t))
    (pivot r) (split.symm x) * v (split.symm x)
  change (∑ x, g (Sum.inl x)) + (∑ x, g (Sum.inr x)) = 0
  rw [← Fintype.sum_sum_type g]
  have hr := congrFun hkernel (pivot r)
  change (∑ j, squareMatrix (fun t a => SquareDifferentialFirstRead.firstRead alg η
      (Pi.single a 1) (label t)) (pivot r) j * v j) = 0 at hr
  simpa only [Equiv.symm_apply_apply] using (split.symm.sum_comp
    (fun j => squareMatrix (fun t a => SquareDifferentialFirstRead.firstRead alg η
      (Pi.single a 1) (label t)) (pivot r) j * v j)).trans hr

/-- On the exact support of a nonzero conductor word, the displayed fixed
    pivot and bordered-minor conditions force the actual square-word space
    to have dimension six.  Generic maximal-rank selection is not assumed
    proved here and remains the source of the minor hypotheses. -/
theorem actual_support_square_finrank_six_from_minors [DecidableEq I] [IsAlgClosed K]
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (h : alg.NormalizedHyperplaneCore) (η : Q → K)
    (hη : η ≠ 0) (hF : h.F = MMRank.coordinateHyperplane η)
    (z : I → K) (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) (z_nonzero : z ≠ 0)
    (support : Finset I) (support_exact : ∀ i, i ∈ support ↔ z i ≠ 0)
    (split : Fin 6 ≃ R ⊕ F) (pivot : R → ↥support)
    (δ : K) (hδ : δ ≠ 0)
    (det_at_zero : ∀ ξ,
      eval 0 (Matrix.of fun r s => actualEval alg η (Subtype.val : ↥support → I)
        split ξ (pivot r) (Sum.inl s)).det = δ)
    (bordered_for_kernel : ∀ v : Fin 6 → K,
      (squareMatrix (fun (t : ↥support) a => SquareDifferentialFirstRead.firstRead alg η
        (Pi.single a 1) t.val)).mulVec v = 0 → ∀ ξ t,
      (Matrix.fromBlocks
        (Matrix.of fun r s => actualEval alg η (Subtype.val : ↥support → I)
          split ξ (pivot r) (Sum.inl s))
        (show Matrix R Unit K[X] from fun r _ =>
          SquareDifferentialBlockExtension.aggregate
            (Matrix.of fun r s => actualEval alg η (Subtype.val : ↥support → I)
              split ξ (pivot r) (Sum.inr s))
            (fun s => v (split.symm (Sum.inr s))) r)
        (show Matrix Unit R K[X] from fun _ r => actualEval alg η
          (Subtype.val : ↥support → I) split ξ t (Sum.inl r))
        (show Matrix Unit Unit K[X] from fun _ _ =>
          SquareDifferentialBlockExtension.aggregate
            (Matrix.of fun t s => actualEval alg η (Subtype.val : ↥support → I)
              split ξ t (Sum.inr s))
            (fun s => v (split.symm (Sum.inr s))) t)).det = 0) :
    Module.finrank K
      ((actualRestrictedRead alg η (Subtype.val : ↥support → I)).range *
       (actualRestrictedRead alg η (Subtype.val : ↥support → I)).range) = 6 := by
  classical
  rw [← readSpace_eq_actual_range alg η (Subtype.val : ↥support → I)]
  apply square_finrank_six_of_kernel_zero _ 
  intro v hv
  have cover : ∀ i, z i ≠ 0 → ∃ t : ↥support, t.val = i := by
    intro i hi
    exact ⟨⟨i, (support_exact i).mpr hi⟩, rfl⟩
  have hbase := pivot_base_eq_from_square_kernel alg η (Subtype.val : ↥support → I)
    split pivot v hv
  have hzero := actual_square_kernel_zero_from_minors alg h η hη hF z hz z_nonzero 
    (Subtype.val : ↥support → I) cover split pivot
    (fun r => v (split.symm (Sum.inl r))) (fun s => v (split.symm (Sum.inr s)))
    δ hδ det_at_zero hbase (bordered_for_kernel v hv)
  funext j
  cases hj : split j with
  | inl r =>
    have hr := hzero.1 r
    have heq : split.symm (Sum.inl r) = j := by rw [← hj, Equiv.symm_apply_apply]
    simpa only [heq, Pi.zero_apply] using hr
  | inr s =>
    have hs := hzero.2 s
    have heq : split.symm (Sum.inr s) = j := by rw [← hj, Equiv.symm_apply_apply]
    simpa only [heq, Pi.zero_apply] using hs

end Actual

end SquareDifferentialRankBridge
