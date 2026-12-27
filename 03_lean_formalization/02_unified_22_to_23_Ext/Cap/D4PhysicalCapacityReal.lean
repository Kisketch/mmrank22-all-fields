import MMRank.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Cap.PhysicalLineCapacity21
import Cap.WP1A_CrossEight
import Cap.W64PlaneCapThm595AndEightNineClose

set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

theorem cross_subspace_capacity_le_seven_all_fields
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (x₀ z₁ : Fin 3 → K) (hx₀ : x₀ ≠ 0) (hz₁ : z₁ ≠ 0) :
    {i : I | alg.W i ∈ crossSubspace x₀ z₁}.ncard ≤ 7 := by
  classical
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let alg' := alg.map f
  let x' : Fin 3 → AlgebraicClosure K := fun j => f (x₀ j)
  let z' : Fin 3 → AlgebraicClosure K := fun j => f (z₁ j)
  have hx' : x' ≠ 0 := by
    intro hx
    apply hx₀
    funext j
    apply f.injective
    simpa [x'] using congrFun hx j
  have hz' : z' ≠ 0 := by
    intro hz
    apply hz₁
    funext j
    apply f.injective
    simpa [z'] using congrFun hz j
  have hsubset :
      {i : I | alg.W i ∈ crossSubspace x₀ z₁} ⊆
        {i : I | alg'.W i ∈ crossSubspace x' z'} := by
    intro i hi
    change alg.W i ∈ crossSubspace x₀ z₁ at hi
    change alg'.W i ∈ crossSubspace x' z'
    obtain ⟨a, b, hab⟩ := hi
    refine ⟨fun j => f (a j), fun j => f (b j), ?_⟩
    change (alg.W i).map f =
      vecMulVec z' (fun j => f (a j)) + vecMulVec (fun j => f (b j)) x'
    rw [hab]
    ext r c
    simp [Matrix.map_apply, Matrix.add_apply, vecMulVec, x', z']
  exact (Set.ncard_le_ncard hsubset (Set.toFinite _)).trans
    (cross_subspace_capacity_le_seven alg' hl x' z' hx' hz')

-- These capacities are proved from genuine exact algorithms. The nine-label
-- exclusion is unconditional; it is not the final six-label theorem.
theorem actual_column_plane_card_le_eight
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 8 :=
  plane_card_le_eight_unconditional alg hl F hF

#print axioms MMRank.ExactAlgorithm.column_class_capacity_at_twenty_one
#print axioms MMRank.ExactAlgorithm.row_class_card_le_four_at_twenty_one
#print axioms MMRank.ExactAlgorithm.cross_subspace_capacity_le_seven_all_fields
#print axioms MMRank.ExactAlgorithm.actual_column_plane_card_le_eight

end MMRank.ExactAlgorithm
