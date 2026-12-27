import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option maxRecDepth 20000
namespace WP1A
open Matrix Module
open scoped BigOperators
/-- Base `6×6` integer Koszul matrix `K_1` for `sl_2` and its exact integer inverse. -/
def koszulBaseInt : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, 0, 0, 0, 1],
    ![0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0],
    ![1, 0, 0, 0, 0, 1],
    ![0, -1, 1, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0]]

def koszulBaseInvInt : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![-1, 0, 0, 1, 0, 0],
    ![0, -1, 0, 0, -1, 0],
    ![0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1],
    ![0, 0, -1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0]]

theorem koszulBase_mul_inv_int :
    koszulBaseInt * koszulBaseInvInt = 1 ∧ koszulBaseInvInt * koszulBaseInt = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)
theorem koszul_sl2_kron_mul_inv {K : Type*} [Field K] (n : ℕ) :
    let K1 : Matrix (Fin 6 × Fin n) (Fin 6 × Fin n) K :=
      Matrix.kroneckerMap (· * ·) (koszulBaseInt.map (Int.castRingHom K)) (1 : Matrix (Fin n) (Fin n) K)
    let K1i : Matrix (Fin 6 × Fin n) (Fin 6 × Fin n) K :=
      Matrix.kroneckerMap (· * ·) (koszulBaseInvInt.map (Int.castRingHom K)) (1 : Matrix (Fin n) (Fin n) K)
    K1 * K1i = 1 ∧ K1i * K1 = 1 := by
  intro K1 K1i
  have h1 : (koszulBaseInt.map (Int.castRingHom K)) * (koszulBaseInvInt.map (Int.castRingHom K)) = 1 := by
    rw [← Matrix.map_mul, koszulBase_mul_inv_int.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : (koszulBaseInvInt.map (Int.castRingHom K)) * (koszulBaseInt.map (Int.castRingHom K)) = 1 := by
    rw [← Matrix.map_mul, koszulBase_mul_inv_int.2, Matrix.map_one _ (map_zero _) (map_one _)]
  constructor
  · change Matrix.kroneckerMap (· * ·) _ _ * Matrix.kroneckerMap (· * ·) _ _ = 1
    rw [← Matrix.mul_kronecker_mul, h1, Matrix.mul_one, Matrix.one_kronecker_one]
  · change Matrix.kroneckerMap (· * ·) _ _ * Matrix.kroneckerMap (· * ·) _ _ = 1
    rw [← Matrix.mul_kronecker_mul, h2, Matrix.mul_one, Matrix.one_kronecker_one]
#print axioms koszul_sl2_kron_mul_inv
end WP1A

