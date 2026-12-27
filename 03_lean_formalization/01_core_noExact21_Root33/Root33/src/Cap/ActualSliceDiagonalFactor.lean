import Cap.SquareZeroCompression
import Cap.W32SinglePencilAux

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- A full-read actual regular test and a second actual supported test give
    an exact identity/diagonal factorization on the same finite label set. -/
theorem actual_test_slices_diagonal_factorization
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (C T : Matrix (Fin 3) (Fin 3) K)
    (hC : C ∈ alg.toCoefficients.supportedTests G)
    (hT : T ∈ alg.toCoefficients.supportedTests G)
    (L : Matrix (Fin 2) (Fin 3) K) (R : Matrix (Fin 3) (Fin 2) K)
    (hunit : IsUnit (L * C * R))
    (hc : ∀ i : G, alg.toCoefficients.gamma C i ≠ 0) :
    ∃ (A : (G → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K)
      (B : Matrix (Fin 3) (Fin 2) K →ₗ[K] (G → K)) (d : G → K),
      A.comp B = LinearMap.id ∧
      A.comp ((coordinateDiagonal d).comp B) =
        mulRightLinearMap (Fin 3) K ((L * T * R) * (L * C * R)⁻¹) := by
  classical
  let Cbar := L * C * R
  let synth : (G → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K :=
    Fintype.linearCombination K (fun i : G ↦ alg.V i * R)
  let A := (mulRightLinearMap (Fin 3) K Cbar⁻¹).comp synth
  let B : Matrix (Fin 3) (Fin 2) K →ₗ[K] (G → K) :=
    LinearMap.pi fun i : G ↦ alg.toCoefficients.gamma C i •
      ((LinearMap.proj i.val).comp (alg.toCoefficients.alpha.comp (mulRightLinearMap (Fin 3) K L)))
  let d : G → K := fun i ↦ alg.toCoefficients.gamma T i / alg.toCoefficients.gamma C i
  have hread (Z : Matrix (Fin 3) (Fin 3) K)
      (hZ : Z ∈ alg.toCoefficients.supportedTests G) (X : Matrix (Fin 3) (Fin 2) K) :
      (∑ i : G, (alg.toCoefficients.gamma Z i * alg.toCoefficients.alpha (X * L) i) •
        (alg.V i * R)) = (X * L * Z) * R := by
    have hh := alg.rotate.rotate.exact_formula Z (X * L)
    change (X * L) * Z = ∑ i,
      (alg.toCoefficients.gamma Z i * alg.toCoefficients.alpha (X * L) i) • alg.V i at hh
    have hs : (∑ i, (alg.toCoefficients.gamma Z i * alg.toCoefficients.alpha (X * L) i) • alg.V i) =
        ∑ i : G, (alg.toCoefficients.gamma Z i * alg.toCoefficients.alpha (X * L) i) • alg.V i := by
      apply Finset.sum_congr_set G _ _ (fun _ _ ↦ rfl)
      intro i hi
      rw [(Coefficients.mem_supportedTests _ _ _).mp hZ i hi, zero_mul, zero_smul]
    rw [hs] at hh
    have hm := congrArg (fun Y : Matrix (Fin 3) (Fin 3) K ↦ Y * R) hh
    simpa only [Matrix.sum_mul, Matrix.smul_mul] using hm.symm
  refine ⟨A, B, d, ?_, ?_⟩
  · apply LinearMap.ext
    intro X
    change ((∑ i : G, (alg.toCoefficients.gamma C i * alg.toCoefficients.alpha (X * L) i) •
      (alg.V i * R)) * Cbar⁻¹) = X
    rw [hread C hC X]
    calc
      (X * L * C * R) * Cbar⁻¹ = (X * Cbar) * Cbar⁻¹ := by simp [Cbar, Matrix.mul_assoc]
      _ = X := Matrix.mul_nonsing_inv_cancel_right Cbar X ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  · apply LinearMap.ext
    intro X
    change ((∑ i : G, ((alg.toCoefficients.gamma T i / alg.toCoefficients.gamma C i) *
      (alg.toCoefficients.gamma C i * alg.toCoefficients.alpha (X * L) i)) • (alg.V i * R)) * Cbar⁻¹) =
      X * ((L * T * R) * Cbar⁻¹)
    have he : (∑ i : G, ((alg.toCoefficients.gamma T i / alg.toCoefficients.gamma C i) *
      (alg.toCoefficients.gamma C i * alg.toCoefficients.alpha (X * L) i)) • (alg.V i * R)) =
      ∑ i : G, (alg.toCoefficients.gamma T i * alg.toCoefficients.alpha (X * L) i) • (alg.V i * R) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      field_simp [hc i]
    rw [he, hread T hT X]
    simp only [Matrix.mul_assoc]

/-- On at most eight actual labels, a same-chart full-read regular test
    cannot have a second test whose normalised right operator is rank-one
    and square-zero. The chart and its regular test remain explicit inputs. -/
theorem actual_full_read_chart_no_square_zero_shift
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (hG : G.ncard ≤ 8) (C T : Matrix (Fin 3) (Fin 3) K)
    (hC : C ∈ alg.toCoefficients.supportedTests G)
    (hT : T ∈ alg.toCoefficients.supportedTests G)
    (L : Matrix (Fin 2) (Fin 3) K) (R : Matrix (Fin 3) (Fin 2) K)
    (hunit : IsUnit (L * C * R))
    (hc : ∀ i : G, alg.toCoefficients.gamma C i ≠ 0)
    (hJ2 : ((L * T * R) * (L * C * R)⁻¹) *
      ((L * T * R) * (L * C * R)⁻¹) = 0)
    (hJrank : ((L * T * R) * (L * C * R)⁻¹).rank = 1) : False := by
  classical
  let J := (L * T * R) * (L * C * R)⁻¹
  obtain ⟨A, B, d, hAB, hdiag⟩ :=
    alg.actual_test_slices_diagonal_factorization G C T hC hT L R hunit hc
  let N := mulRightLinearMap (Fin 3) K J
  have hN : N = A.comp ((coordinateDiagonal d).comp B) := hdiag.symm
  have hN2 : N.comp N = 0 := w32_mulRight_square_zero (Q := Fin 3) J hJ2
  have hb := square_zero_diagonal_compression_rank_bound A B d N hAB hN hN2
  have hnr : finrank K N.range = 3 := by
    rw [w32_finrank_mulRight_range, hJrank]
    decide
  rw [hnr] at hb
  simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
    Set.fintypeCard_eq_ncard, Nat.mul_one] at hb
  omega

end MMRank.ExactAlgorithm
