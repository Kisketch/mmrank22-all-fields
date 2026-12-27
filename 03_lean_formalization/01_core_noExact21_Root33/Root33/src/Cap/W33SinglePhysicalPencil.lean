import Cap.LowVisibleRankOne
import Cap.W32SinglePencilAux

set_option autoImplicit false


namespace MMRank

open Matrix Module

variable {K P S : Type*} [Field K] [Fintype P] [Fintype S]

/-- A scalar shift in the common two-sided chart is the corresponding physical test. -/
theorem w33_physical_shift_via_chart
    (L : Matrix (Fin 2) P K) (R : Matrix S (Fin 2) K)
    (j : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix P S K)
    (C D : Matrix P S K) (H : Matrix (Fin 2) (Fin 2) K)
    (hcoord : ∀ X, L * j X * R = X)
    (hC : C ∈ j.range) (hD : D ∈ j.range)
    (hLD : L * D = H * (L * C)) (a : K) :
    a • C - D = j ((a • 1 - H) * (L * C * R)) := by
  obtain ⟨X, rfl⟩ := hC
  obtain ⟨Y, rfl⟩ := hD
  have hY : Y = H * X := by
    calc
      Y = L * j Y * R := (hcoord Y).symm
      _ = H * (L * j X * R) := by rw [hLD, Matrix.mul_assoc]
      _ = H * X := by rw [hcoord]
  rw [hcoord, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul, hY]

/-- Rank and distinct shift lines are preserved when lifted to actual tests. -/
theorem w33_physical_shift_rank_and_distinct
    (L : Matrix (Fin 2) P K) (R : Matrix S (Fin 2) K)
    (j : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix P S K)
    (C D : Matrix P S K) (H : Matrix (Fin 2) (Fin 2) K)
    (hj : Function.Injective j)
    (hcoord : ∀ X, L * j X * R = X)
    (hrank : ∀ X, (j X).rank = X.rank)
    (hC : C ∈ j.range) (hD : D ∈ j.range)
    (hreg : IsUnit (L * C * R))
    (hLD : L * D = H * (L * C))
    (hH : ∀ a : K, H ≠ a • 1) :
    (∀ a : K, (a • C - D).rank = (a • 1 - H).rank) ∧
    (∀ a b : K, a ≠ b → ∀ c : K, a • C - D ≠ c • (b • C - D)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hreg
  have hs (a : K) := w33_physical_shift_via_chart L R j C D H hcoord hC hD hLD a
  constructor
  · intro a
    rw [hs a, hrank]
    exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet
  · intro a b hab c he
    have hcoordEq :
        (a • 1 - H) * (L * C * R) = c • ((b • 1 - H) * (L * C * R)) := by
      apply hj
      simpa only [map_smul, ← hs a, ← hs b] using he
    rw [← Matrix.smul_mul] at hcoordEq
    have hc := congrArg
      (fun X : Matrix (Fin 2) (Fin 2) K ↦ X * (L * C * R)⁻¹) hcoordEq
    apply w32_distinct_shifts_not_smul H hH a b hab c
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hdet] using hc

namespace ExactAlgorithm

variable {I : Type*} [Fintype I] [Infinite K]

/-- Actual visible labels admit one full-reading regular test in the same two-sided chart.
    The label set given to the supported-test space need not itself be visible. -/
theorem w33_actual_full_read_regular_pencil
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hd : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2)
    (hrow : finrank K (alg.toCoefficients.supportedTestImage G) = 2) :
    ∃ (E : Matrix (Fin 3) (Fin 2) K)
      (L : Matrix (Fin 2) (Fin 3) K)
      (R : Matrix (Fin 3) (Fin 2) K)
      (j : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 3) (Fin 3) K)
      (C D : Matrix (Fin 3) (Fin 3) K) (H : Matrix (Fin 2) (Fin 2) K),
      L * E = 1 ∧
      (∀ A : Matrix (Fin 3) (Fin 3) K,
        A.transpose ∈ matricesInto (matrixColumnSpan (alg.toCoefficients.supportedTests G)) →
        E * (L * A) = A) ∧
      Function.Injective j ∧
      alg.toCoefficients.supportedTests G ≤ j.range ∧
      (∀ X, (j X).rank = X.rank) ∧
      (∀ X, L * j X * R = X) ∧
      C ∈ alg.toCoefficients.supportedTests G ∧
      D ∈ alg.toCoefficients.supportedTests G ∧
      C.rank = 2 ∧
      (∀ i ∈ alg.visibleTestLabels G, alg.toCoefficients.gamma C i ≠ 0) ∧
      IsUnit (L * C * R) ∧
      L * D = H * (L * C) ∧
      (∀ a : K, H ≠ a • 1) ∧
      (∀ a : K, (a • C - D).rank = (a • 1 - H).rank) ∧
      (∀ a b : K, a ≠ b → ∀ c : K, a • C - D ≠ c • (b • C - D)) := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let F := matrixColumnSpan T
  let Hrow := alg.toCoefficients.supportedTestImage G
  let V := alg.visibleTestLabels G
  change finrank K Hrow = 2 at hrow
  have htr : 2 ≤ finrank K
      (matrixColumnSpan (T.map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap)) := by
    rw [matrixColumnSpan_transpose]
    change 2 ≤ finrank K Hrow
    omega
  obtain ⟨C0, hC0, hC0lo⟩ := exists_rank_ge_two_of_joint_spans T (by simpa [T] using hcol.ge) htr
  have hrC0 : C0.vecMulLinear.range ≤ Hrow :=
    le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C0, hC0⟩
  have hC0hi := Submodule.finrank_mono hrC0
  rw [← matrix_rank_eq_finrank_rowRange] at hC0hi
  have hC02 : C0.rank = 2 := by omega
  obtain ⟨E, L, R, j, hLE, hret, hj, hTj, hrj, hcoord, haj⟩ :=
    exists_two_sided_slice_chart (Q := Fin 3) T F Hrow 2 2 hcol hrow
      (by
        intro C hC
        apply (mem_matricesInto F _).mpr
        change C.transpose.vecMulLinear.range ≤ matrixColumnSpan T
        exact le_iSup (fun D : T ↦ D.val.transpose.vecMulLinear.range) ⟨C, hC⟩)
      (by
        intro C hC
        apply (mem_matricesInto Hrow _).mpr
        exact le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C, hC⟩)
  let γ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (V → K) :=
    LinearMap.pi fun i : V ↦ (LinearMap.proj i.val).comp alg.toCoefficients.gamma
  have hγ : ∀ i : V, ∃ C ∈ T, γ C i ≠ 0 := by
    intro i
    obtain ⟨C, hC, hg⟩ := i.property
    exact ⟨C, hC, hg⟩
  have hreg0 : ∃ C ∈ T, C.rank = Fintype.card (Fin 2) :=
    ⟨C0, hC0, by simpa using hC02⟩
  obtain ⟨C, hC, D, hD, H, hCr, hγC, hLD, hH, _⟩ :=
    exists_regular_slice_pair T j L hj hTj (by change finrank K T = 2 at hd; omega)
      hrj haj γ hγ hreg0
  obtain ⟨X, hX⟩ := hTj hC
  have hbar : L * C * R = X := by rw [← hX, hcoord]
  have hbar_rank : (L * C * R).rank = Fintype.card (Fin 2) := by
    rw [hbar, ← hrj X, hX, hCr]
  have hreg := (matrix_isUnit_iff_rank_eq_card (L * C * R)).mpr hbar_rank
  have hs := w33_physical_shift_rank_and_distinct L R j C D H hj hcoord hrj
    (hTj hC) (hTj hD) hreg hLD hH
  exact ⟨E, L, R, j, C, D, H, hLE, hret, hj, hTj, hrj, hcoord,
    hC, hD, by simpa using hCr, (fun i hi ↦ hγC ⟨i, hi⟩), hreg, hLD, hH, hs⟩

end ExactAlgorithm
end MMRank

