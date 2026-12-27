import R21.GCompression
import MMRank.CrossTestRelations

set_option autoImplicit false

open Matrix MMRank
open scoped Classical BigOperators

namespace D4R21

variable {K I : Type*} [Field K] [Fintype I]

/-- A test supported on one exterior group reads into its output span modulo the internal space. -/
theorem group_test_projection05
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (g : Set (↥(Gᶜ))) (u : Fin 3 → K)
    (T : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (H : ∀ i ∈ G, u ᵥ* alg.U i ≠ 0 → alg.V i ∈ T) :
    ∀ C : Matrix (Fin 3) (Fin 3) K,
      (∀ j : ↥(Gᶜ), j ∉ g → alg.toCoefficients.gamma C j.val = 0) →
      ∀ y : Fin 3 → K, vecMulVec y (u ᵥ* C) ∈
        T ⊔ Submodule.span K ((fun j : ↥(Gᶜ) => alg.V j.val) '' g) := by
  classical
  intro C hC y
  let W := Submodule.span K ((fun j : ↥(Gᶜ) => alg.V j.val) '' g)
  change vecMulVec y (u ᵥ* C) ∈ T ⊔ W
  rw [alg.test_projection_formula]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ G
  · by_cases hu : u ᵥ* alg.U i = 0
    · rw [hu, dotProduct_zero, mul_zero, zero_smul]
      exact (T ⊔ W).zero_mem
    · exact (show T ≤ T ⊔ W from le_sup_left)
        (T.smul_mem _ (H i hi hu))
  · let j : ↥(Gᶜ) := ⟨i, hi⟩
    by_cases hj : j ∈ g
    · have hV : alg.V i ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
      exact (show W ≤ T ⊔ W from le_sup_right) (W.smul_mem _ hV)
    · have hz : alg.toCoefficients.gamma C i = 0 := hC j hj
      rw [hz, zero_mul, zero_smul]
      exact (T ⊔ W).zero_mem

/-- A nonzero supported test read at an annihilator makes the group evaluation surjective. -/
theorem group_eval_surjective05
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (g : Set (↥(Gᶜ))) (u : Fin 3 → K)
    (T : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (H : ∀ i ∈ G, u ᵥ* alg.U i ≠ 0 → alg.V i ∈ T)
    (L : Submodule K (Fin 3 → K)) (hT : T ≤ matricesInto (S := Fin 3) L)
    (z : Fin 3 → K) (hz : ∀ w ∈ L, w ⬝ᵥ z = 0)
    (C : Matrix (Fin 3) (Fin 3) K)
    (hC : ∀ j : ↥(Gᶜ), j ∉ g → alg.toCoefficients.gamma C j.val = 0)
    (hread : (u ᵥ* C) ⬝ᵥ z ≠ 0) :
    Function.Surjective
      (fun B : ↥(Submodule.span K ((fun j : ↥(Gᶜ) => alg.V j.val) '' g)) =>
        B.val *ᵥ z) := by
  classical
  intro y
  have hproj := group_test_projection05 alg G g u T H C hC
    (((u ᵥ* C) ⬝ᵥ z)⁻¹ • y)
  obtain ⟨A, hA, B, hB, hsum⟩ := Submodule.mem_sup.mp hproj
  have hrows := (mem_matricesInto L A).mp (hT hA)
  have hAz : A *ᵥ z = 0 := by
    funext r
    have hr : A r ∈ A.vecMulLinear.range := by
      rw [range_vecMulLinear]
      exact Submodule.subset_span (Set.mem_range_self r)
    exact hz (A r) (hrows hr)
  have hsumEval := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M *ᵥ z) hsum
  refine ⟨⟨B, hB⟩, ?_⟩
  change B *ᵥ z = y
  rw [add_mulVec, hAz, zero_add, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    mul_inv_cancel₀ hread, one_smul] at hsumEval
  exact hsumEval

#print axioms group_test_projection05
#print axioms group_eval_surjective05

end D4R21
