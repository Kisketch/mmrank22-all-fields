import MMRank.Algorithm
import MMRank.LinearRankSum
set_option autoImplicit false

namespace MMRank
open Matrix
open scoped BigOperators
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
def rankSumFlattenTerm (alg : ExactAlgorithm K P Q S I) (i : I) : Matrix (P × Q × S) (P × Q × S) K :=
  fun x y => alg.U i x.1 y.2.1 * alg.V i x.2.1 x.2.2 * alg.W i y.2.2 y.1
theorem rankSumFlattenTerm_rank_le (alg : ExactAlgorithm K P Q S I) (i : I) :
    (rankSumFlattenTerm alg i).rank ≤ (alg.U i).rank := by
  classical
  let L : Matrix (P × Q × S) P K := fun x p => if x.1 = p then alg.V i x.2.1 x.2.2 else 0
  let R : Matrix Q (P × Q × S) K := fun q y => if q = y.2.1 then alg.W i y.2.2 y.1 else 0
  have he : rankSumFlattenTerm alg i = (L * alg.U i) * R := by
    ext x y
    change alg.U i x.1 y.2.1 * alg.V i x.2.1 x.2.2 * alg.W i y.2.2 y.1 =
      ∑ q : Q, (∑ p : P, L x p * alg.U i p q) * R q y
    simp [L, R, mul_assoc, mul_comm, mul_left_comm]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
theorem actual_rank_sum_lower (alg : ExactAlgorithm K P Q S I) :
    Fintype.card P * Fintype.card Q * Fintype.card S ≤ ∑ i, (alg.U i).rank := by
  classical
  have hidentity : (∑ i, rankSumFlattenTerm alg i) = 1 := by
    ext x y
    have h := alg.trace_identity (Matrix.single y.2.1 x.1 1)
      (Matrix.single x.2.2 x.2.1 1) (Matrix.single y.1 y.2.2 1)
    simp only [Matrix.sum_apply]
    simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at h
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Matrix.one_apply,
      Prod.ext_iff, rankSumFlattenTerm, eq_comm] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  have h := matrix_rank_sum_le (rankSumFlattenTerm alg)
  rw [hidentity] at h
  have hterm : (∑ i, (rankSumFlattenTerm alg i).rank) ≤ ∑ i, (alg.U i).rank :=
    Finset.sum_le_sum (fun i _ => rankSumFlattenTerm_rank_le alg i)
  simpa [Matrix.rank_one, Fintype.card_prod, Nat.mul_assoc] using h.trans hterm

/-- Inactive labels may be omitted when any actual factor is zero. -/
theorem actual_retained_rank_sum_lower (alg : ExactAlgorithm K P Q S I)
    (T : Finset I)
    (hzero : ∀ i ∉ T, alg.U i = 0 ∨ alg.V i = 0 ∨ alg.W i = 0) :
    Fintype.card P * Fintype.card Q * Fintype.card S ≤ ∑ i ∈ T, (alg.U i).rank := by
  classical
  have hidentity : (∑ i, rankSumFlattenTerm alg i) = 1 := by
    ext x y
    have h := alg.trace_identity (Matrix.single y.2.1 x.1 1)
      (Matrix.single x.2.2 x.2.1 1) (Matrix.single y.1 y.2.2 1)
    simp only [Matrix.sum_apply]
    simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at h
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Matrix.one_apply,
      Prod.ext_iff, rankSumFlattenTerm, eq_comm] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  let F : I → Matrix (P × Q × S) (P × Q × S) K :=
    fun i => if i ∈ T then rankSumFlattenTerm alg i else 0
  have hF : (∑ i, F i) = 1 := by
    rw [← hidentity]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases ht : i ∈ T
    · simp [F, ht]
    · rcases hzero i ht with hu | hv | hw
      · ext x y; simp [F, ht, rankSumFlattenTerm, hu]
      · ext x y; simp [F, ht, rankSumFlattenTerm, hv]
      · ext x y; simp [F, ht, rankSumFlattenTerm, hw]
  have hh := matrix_rank_sum_le F
  rw [hF] at hh
  have hbound : (∑ i, (F i).rank) ≤ ∑ i ∈ T, (alg.U i).rank := by
    calc
      _ ≤ ∑ i, if i ∈ T then (alg.U i).rank else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases ht : i ∈ T
        · simpa [F, ht] using rankSumFlattenTerm_rank_le alg i
        · simp [F, ht]
      _ = ∑ i ∈ T, (alg.U i).rank := by simp
  simpa [Matrix.rank_one, Fintype.card_prod, Nat.mul_assoc] using hh.trans hbound

end MMRank
