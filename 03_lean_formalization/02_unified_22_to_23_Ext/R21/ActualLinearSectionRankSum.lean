import R21.ActualFirstRankSum
import MMRank.CoefficientMaps
import MMRank.TraceDuality
set_option autoImplicit false


namespace MMRank.ExactAlgorithm
open Matrix
open scoped BigOperators
variable {K P P' Q S S' I : Type*} [Field K]
  [Fintype P] [Fintype P'] [Fintype Q] [Fintype S] [Fintype S'] [Fintype I]

/-- An actual linear input section and output retraction produce an actual
    rectangular multiplication algorithm with the same physical labels. -/
theorem linear_section_exact_algorithm
    (alg : ExactAlgorithm K P Q S I) (R : Matrix P' P K) (D : Matrix S' S K)
    (lift : Matrix S' Q K →ₗ[K] Matrix S Q K)
    (proj : Matrix S' P K →ₗ[K] Matrix S' P' K)
    (hlift : ∀ B, D * lift B = B)
    (hproj : ∀ Y, proj (Y * R) = Y) :
    ∃ e : ExactAlgorithm K P' Q S' I,
      (∀ i, e.U i = R * alg.U i) ∧
      (∀ i B, trace (e.V i * B) = trace (alg.V i * lift B)) ∧
      (∀ i, e.W i = proj (D * alg.W i)) := by
  classical
  have hv (i : I) : ∃ V : Matrix Q S' K,
      ∀ B : Matrix S' Q K, trace (V * B) = trace (alg.V i * lift B) := by
    let f : Matrix S' Q K →ₗ[K] K := (LinearMap.proj i).comp ((traceCoordinates alg.V).comp lift)
    obtain ⟨V, hV, _⟩ := exists_unique_trace_representation f
    refine ⟨V, ?_⟩
    intro B
    have hh := hV B
    change trace (alg.V i * lift B) = trace (B * V) at hh
    exact (Matrix.trace_mul_comm V B).trans hh.symm
  choose V hV using hv
  let e : ExactAlgorithm K P' Q S' I := {
    U := fun i => R * alg.U i
    V := V
    W := fun i => proj (D * alg.W i)
    exact_formula := by
      intro A B
      have hh := congrArg (fun X : Matrix S P K => proj (D * X))
        (alg.exact_formula (A * R) (lift B))
      have hleft : proj (D * (lift B * (A * R))) = B * A := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hlift, hproj]
      rw [hleft] at hh
      change B * A = ∑ i, (trace ((R * alg.U i) * A) * trace (V i * B)) •
        proj (D * alg.W i)
      simp only [Coefficients.evaluate, Matrix.mul_sum, Matrix.mul_smul, map_sum, map_smul] at hh
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hV i B]
      congr 2
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm R (alg.U i * A), ← Matrix.mul_assoc]
  }
  exact ⟨e, fun _ => rfl, fun i B => hV i B, fun _ => rfl⟩

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix
open scoped BigOperators
variable {K P P' Q S S' I : Type*} [Field K]
  [Fintype P] [Fintype P'] [Fintype Q] [Fintype S] [Fintype S'] [Fintype I]

/-- Rank budget after an actual specified linear section and output retraction.
    Omitted labels vanish in one of the three transformed factors. -/
theorem linear_section_retained_rank_sum
    (alg : ExactAlgorithm K P Q S I) (R : Matrix P' P K) (D : Matrix S' S K)
    (lift : Matrix S' Q K →ₗ[K] Matrix S Q K)
    (proj : Matrix S' P K →ₗ[K] Matrix S' P' K)
    (hlift : ∀ B, D * lift B = B)
    (hproj : ∀ Y, proj (Y * R) = Y) (T : Finset I)
    (hzero : ∀ i ∉ T, R * alg.U i = 0 ∨
      (∀ B, trace (alg.V i * lift B) = 0) ∨ proj (D * alg.W i) = 0) :
    Fintype.card P' * Fintype.card Q * Fintype.card S' ≤
      ∑ i ∈ T, (R * alg.U i).rank := by
  classical
  obtain ⟨e, hu, hv, hw⟩ := alg.linear_section_exact_algorithm R D lift proj hlift hproj
  have hz : ∀ i ∉ T, e.U i = 0 ∨ e.V i = 0 ∨ e.W i = 0 := by
    intro i hi
    rcases hzero i hi with hU | hV | hW
    · exact Or.inl ((hu i).trans hU)
    · right; left
      apply Matrix.ext_iff_trace_mul_left.mpr
      intro B
      rw [Matrix.mul_zero, Matrix.trace_zero, Matrix.trace_mul_comm, hv i B, hV B]
    · exact Or.inr (Or.inr ((hw i).trans hW))
  have hh := MMRank.actual_retained_rank_sum_lower e T hz
  simpa only [hu] using hh

end MMRank.ExactAlgorithm
