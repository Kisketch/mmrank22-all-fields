import MMRank.CrossTestRelations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D4R21

open Matrix
open scoped BigOperators

/-- Compress the terms with nonzero second coefficient into one matrix. -/
theorem axis_compress {K J : Type*} [Field K] [Fintype J]
    (a b l : J → K) (p : J → Fin 3 → K) (f r : Fin 3 → K)
    (V : J → Matrix (Fin 3) (Fin 3) K)
    (hp : ∀ i, b i • p i = l i • f)
    (hs : ∀ y, vecMulVec y r = ∑ i, (a i * (y ⬝ᵥ p i)) • V i) :
    let X := ∑ i, (l i * (a i / b i)) • V i
    ∀ y, vecMulVec y r ∈ Submodule.span K
      (insert X (V '' {i | a i ≠ 0 ∧ b i = 0})) := by
  classical
  let X : Matrix (Fin 3) (Fin 3) K := ∑ i, (l i * (a i / b i)) • V i
  let S := Submodule.span K (insert X (V '' {i | a i ≠ 0 ∧ b i = 0}))
  change ∀ y, vecMulVec y r ∈ S
  intro y
  have hX : X ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  let c : J → K := fun i => a i * (y ⬝ᵥ p i) - (y ⬝ᵥ f) * (l i * (a i / b i))
  have hterm (i : J) : c i • V i ∈ S := by
    by_cases hb : b i = 0
    · by_cases ha : a i = 0
      · have hc : c i = 0 := by simp [c, ha]
        simpa only [hc, zero_smul] using S.zero_mem
      · have hV : V i ∈ S := Submodule.subset_span
          (Set.mem_insert_iff.mpr (Or.inr ⟨i, ⟨ha, hb⟩, rfl⟩))
        exact S.smul_mem (c i) hV
    · have hdot : b i * (y ⬝ᵥ p i) = l i * (y ⬝ᵥ f) := by
        have h := congrArg (fun z : Fin 3 → K => y ⬝ᵥ z) (hp i)
        simpa only [dotProduct_smul, smul_eq_mul] using h
      have hcoeff : a i * (y ⬝ᵥ p i) = (y ⬝ᵥ f) * (l i * (a i / b i)) := by
        apply mul_right_cancel₀ hb
        calc
          (a i * (y ⬝ᵥ p i)) * b i = a i * (b i * (y ⬝ᵥ p i)) := by ring
          _ = a i * (l i * (y ⬝ᵥ f)) := by rw [hdot]
          _ = ((y ⬝ᵥ f) * (l i * (a i / b i))) * b i := by
            field_simp [hb] <;> ring
      have hc : c i = 0 := by simp only [c, hcoeff, sub_self]
      simpa only [hc, zero_smul] using S.zero_mem
  have hsum : (∑ i, c i • V i) ∈ S := S.sum_mem (fun i _ => hterm i)
  have hdiff : vecMulVec y r - (y ⬝ᵥ f) • X ∈ S := by
    simp only [hs y, X, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simpa only [c, sub_smul, smul_smul] using hsum
  have hadd := S.add_mem hdiff (S.smul_mem (y ⬝ᵥ f) hX)
  simpa only [sub_add_cancel] using hadd

end D4R21

#print axioms D4R21.axis_compress
