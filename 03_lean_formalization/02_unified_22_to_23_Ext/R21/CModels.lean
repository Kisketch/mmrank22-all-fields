import R21.CMinorA
import R21.CMinorB
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open Matrix Module

namespace Kernel21.C

theorem a_cast (K : Type*) [Field K] :
    (Int.castRingHom K).mapMatrix MinorA.A = koszul (axesA K) := by
  rw [MinorA.A,base_change]
  congr 1
  funext i
  fin_cases i <;> ext j k <;> simp [axesA, Matrix.single_apply]

theorem b_cast (K : Type*) [Field K] :
    (Int.castRingHom K).mapMatrix MinorB.A = koszul (axesB K) := by
  rw [MinorB.A,base_change]
  congr 1
  funext i
  fin_cases i <;> ext j k <;> simp [axesB, Matrix.single_apply]

theorem modelA (K : Type*) [Field K] : 26 ≤ (koszul (axesA K)).rank := by
  rw [← a_cast]
  exact rank26 (K := K) _ _ _ (Or.inr MinorA.signed)

theorem modelB (K : Type*) [Field K] : 26 ≤ (koszul (axesB K)).rank := by
  rw [← b_cast]
  exact rank26 (K := K) _ _ _ (Or.inl MinorB.signed)

end Kernel21.C