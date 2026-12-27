import R21.ActualLinearSectionRankSum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
set_option autoImplicit false


namespace MMRank
open Matrix Module
open scoped BigOperators
variable {K Q : Type*} [Field K] [Fintype Q]

theorem w37_exists_dual_separating_pair {V : Type*} [AddCommGroup V] [Module K V]
    (x y : V) (h : LinearIndependent K ![x, y]) :
    ∃ φ : Dual K V, φ x ≠ 0 ∧ φ y = 0 := by
  have hx : x ∉ Submodule.span K {y} := by
    simpa using h.notMem_span_image (s := ({1} : Set (Fin 2))) (x := 0) (by decide)
  obtain ⟨φ, hφ, hzero⟩ := (Submodule.span K {y}).exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨φ, hφ, ?_⟩
  have hy : φ y ∈ (Submodule.span K {y}).map φ :=
    Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton y))
  simpa [hzero] using hy

theorem two_independent_dual_rows (x y : Q → K)
    (h : LinearIndependent K ![x, y]) :
    ∃ a b : Q → K, a ⬝ᵥ x = 1 ∧ a ⬝ᵥ y = 0 ∧
      b ⬝ᵥ x = 0 ∧ b ⬝ᵥ y = 1 := by
  classical
  have hswap : LinearIndependent K ![y, x] := by
    simpa using h.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective
  obtain ⟨φ, hφx, hφy⟩ := w37_exists_dual_separating_pair x y h
  obtain ⟨ψ, hψy, hψx⟩ := w37_exists_dual_separating_pair y x hswap
  let a : Q → K := fun q => (φ x)⁻¹ * φ (Pi.single q 1)
  let b : Q → K := fun q => (ψ y)⁻¹ * ψ (Pi.single q 1)
  have hrepr (f : Module.Dual K (Q → K)) (z : Q → K) :
      (∑ q, f (Pi.single q 1) * z q) = f z := by
    have hz : (∑ q, z q • Pi.single q (1 : K)) = z := by
      ext q
      simp [Pi.single_apply]
    conv_rhs => rw [← hz, map_sum]
    apply Finset.sum_congr rfl
    intro q hq
    simp [mul_comm]
  refine ⟨a,b,?_,?_,?_,?_⟩
  all_goals simp only [dotProduct, a, b, ← Finset.mul_sum, mul_assoc, hrepr, hφy, hψx, mul_zero, inv_mul_cancel₀ hφx, inv_mul_cancel₀ hψy]

end MMRank

namespace MMRank
open Matrix Module
variable {K Q S S' : Type*} [Field K] [Fintype Q] [Fintype S] [Fintype S'] [DecidableEq S']

/-- Independent actual read vectors allow one linear section to erase both
    actual second-leg readings while preserving the quotient input. -/
theorem exists_two_label_cancelling_section
    (D : Matrix S' S K) (E : Matrix S S' K) (b : S → K)
    (Vj Vk : Matrix Q S K) (hDE : D * E = 1) (hDb : D *ᵥ b = 0)
    (hli : LinearIndependent K ![Vj *ᵥ b, Vk *ᵥ b]) :
    ∃ lift : Matrix S' Q K →ₗ[K] Matrix S Q K,
      (∀ B, D * lift B = B) ∧
      (∀ B, trace (Vj * lift B) = 0) ∧
      (∀ B, trace (Vk * lift B) = 0) := by
  classical
  obtain ⟨a,c,hja,hka,hjc,hkc⟩ := two_independent_dual_rows (Vj *ᵥ b) (Vk *ᵥ b) hli
  let Wj : Matrix S Q K := vecMulVec b a
  let Wk : Matrix S Q K := vecMulVec b c
  have hjj : trace (Vj * Wj) = 1 := by
    rw [show Vj * Wj = vecMulVec (Vj *ᵥ b) a by simp [Wj, Matrix.mul_vecMulVec],
      trace_vecMulVec, dotProduct_comm]
    exact hja
  have hkj : trace (Vk * Wj) = 0 := by
    rw [show Vk * Wj = vecMulVec (Vk *ᵥ b) a by simp [Wj, Matrix.mul_vecMulVec],
      trace_vecMulVec, dotProduct_comm]
    exact hka
  have hjk : trace (Vj * Wk) = 0 := by
    rw [show Vj * Wk = vecMulVec (Vj *ᵥ b) c by simp [Wk, Matrix.mul_vecMulVec],
      trace_vecMulVec, dotProduct_comm]
    exact hjc
  have hkk : trace (Vk * Wk) = 1 := by
    rw [show Vk * Wk = vecMulVec (Vk *ᵥ b) c by simp [Wk, Matrix.mul_vecMulVec],
      trace_vecMulVec, dotProduct_comm]
    exact hkc
  have hDWj : D * Wj = 0 := by simp [Wj, Matrix.mul_vecMulVec, hDb]
  have hDWk : D * Wk = 0 := by simp [Wk, Matrix.mul_vecMulVec, hDb]
  let f : Matrix S' Q K →ₗ[K] Matrix S Q K := mulLeftLinearMap Q K E
  let tj : Matrix S' Q K →ₗ[K] K :=
    (LinearMap.proj (0 : Fin 2)).comp ((traceCoordinates ![Vj,Vk]).comp f)
  let tk : Matrix S' Q K →ₗ[K] K :=
    (LinearMap.proj (1 : Fin 2)).comp ((traceCoordinates ![Vj,Vk]).comp f)
  let lift := f - tj.smulRight Wj - tk.smulRight Wk
  refine ⟨lift, ?_, ?_, ?_⟩
  · intro B
    simp [lift, f, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hDE, hDWj, hDWk]
  · intro B
    simp [lift, f, tj, tk, traceCoordinates, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, hjj, hjk]
  · intro B
    simp [lift, f, tj, tk, traceCoordinates, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, hkj, hkk]

end MMRank

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators
variable {K P P' Q S S' I : Type*} [Field K]
  [Fintype P] [Fintype P'] [Fintype Q] [Fintype S] [Fintype S'] [Fintype I]
  [DecidableEq P'] [DecidableEq S']

/-- The same actual section cancels two independent labels and yields the
    rectangular retained first-factor rank budget. -/
theorem two_label_section_retained_rank_sum
    (alg : ExactAlgorithm K P Q S I) (R : Matrix P' P K) (F : Matrix P P' K)
    (D : Matrix S' S K) (E : Matrix S S' K) (b : S → K) (j k : I)
    (hRF : R * F = 1) (hDE : D * E = 1) (hDb : D *ᵥ b = 0)
    (hli : LinearIndependent K ![alg.V j *ᵥ b, alg.V k *ᵥ b]) (T : Finset I)
    (hzero : ∀ i ∉ T, R * alg.U i = 0 ∨ i = j ∨ i = k ∨ (D * alg.W i) * F = 0) :
    Fintype.card P' * Fintype.card Q * Fintype.card S' ≤
      ∑ i ∈ T, (R * alg.U i).rank := by
  classical
  obtain ⟨lift, hlift, hj, hk⟩ := exists_two_label_cancelling_section D E b
    (alg.V j) (alg.V k) hDE hDb hli
  let proj : Matrix S' P K →ₗ[K] Matrix S' P' K := mulRightLinearMap S' K F
  have hproj : ∀ Y, proj (Y * R) = Y := by
    intro Y
    change (Y * R) * F = Y
    rw [Matrix.mul_assoc, hRF, Matrix.mul_one]
  apply alg.linear_section_retained_rank_sum R D lift proj hlift hproj T
  intro i hi
  rcases hzero i hi with hu | rfl | rfl | hw
  · exact Or.inl hu
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr hw)

end MMRank.ExactAlgorithm

namespace MMRank
open Matrix Module
variable {K P P' S' : Type*} [Field K] [Fintype P] [Fintype P'] [Fintype S'] [DecidableEq P']

/-- An actual output outside the retained subspace can be killed by a
    retraction that is the identity on all retained outputs. -/
theorem exists_skew_output_retraction
    (R : Matrix P' P K) (F : Matrix P P' K) (W : Matrix S' P K)
    (hRF : R * F = 1) (hout : (W * F) * R ≠ W) :
    ∃ proj : Matrix S' P K →ₗ[K] Matrix S' P' K,
      (∀ Y, proj (Y * R) = Y) ∧ proj W = 0 := by
  classical
  let t : Matrix S' P' K →ₗ[K] Matrix S' P K := mulRightLinearMap S' K R
  have hnot : W ∉ t.range := by
    rintro ⟨Y, hY⟩
    change Y * R = W at hY
    apply hout
    rw [← hY]
    calc
      (Y * R * F) * R = (Y * (R * F)) * R := by rw [Matrix.mul_assoc Y R F]
      _ = Y * R := by rw [hRF, Matrix.mul_one]
  obtain ⟨φ, hφ, hφrange⟩ := t.range.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let α : Dual K (Matrix S' P K) := (φ W)⁻¹ • φ
  have hα : α W = 1 := by simp [α, hφ]
  have hzero (Y : Matrix S' P' K) : α (Y * R) = 0 := by
    have hh : φ (Y * R) ∈ t.range.map φ := Submodule.mem_map_of_mem ⟨Y, rfl⟩
    have hz : φ (Y * R) = 0 := by simpa [hφrange] using hh
    simp [α, hz]
  let proj := (mulRightLinearMap S' K F) - α.smulRight (W * F)
  refine ⟨proj, ?_, ?_⟩
  · intro Y
    simp [proj, hzero, Matrix.mul_assoc, hRF]
  · simp [proj, hα]

end MMRank

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators
variable {K P P' Q S S' I : Type*} [Field K]
  [Fintype P] [Fintype P'] [Fintype Q] [Fintype S] [Fintype S'] [Fintype I]
  [DecidableEq P'] [DecidableEq S']

/-- Two actual read cancellations and one external output deletion are
    constructed simultaneously before the retained rank budget is applied. -/
theorem two_labels_external_output_retained_rank_sum
    (alg : ExactAlgorithm K P Q S I) (R : Matrix P' P K) (F : Matrix P P' K)
    (D : Matrix S' S K) (E : Matrix S S' K) (b : S → K) (j k t : I)
    (hRF : R * F = 1) (hDE : D * E = 1) (hDb : D *ᵥ b = 0)
    (hli : LinearIndependent K ![alg.V j *ᵥ b, alg.V k *ᵥ b])
    (hout : ((D * alg.W t) * F) * R ≠ D * alg.W t) (T : Finset I)
    (hzero : ∀ i ∉ T, R * alg.U i = 0 ∨ i = j ∨ i = k ∨ i = t ∨ D * alg.W i = 0) :
    Fintype.card P' * Fintype.card Q * Fintype.card S' ≤
      ∑ i ∈ T, (R * alg.U i).rank := by
  classical
  obtain ⟨lift, hlift, hj, hk⟩ := exists_two_label_cancelling_section D E b
    (alg.V j) (alg.V k) hDE hDb hli
  obtain ⟨proj, hproj, ht⟩ := exists_skew_output_retraction R F (D * alg.W t) hRF hout
  apply alg.linear_section_retained_rank_sum R D lift proj hlift hproj T
  intro i hi
  rcases hzero i hi with hu | rfl | rfl | rfl | hw
  · exact Or.inl hu
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr ht)
  · exact Or.inr (Or.inr (by rw [hw, map_zero]))

end MMRank.ExactAlgorithm
