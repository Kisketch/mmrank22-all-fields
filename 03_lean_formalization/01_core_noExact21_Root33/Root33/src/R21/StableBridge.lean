import R21.Stable

set_option autoImplicit false

open Module
open scoped Classical

namespace R21.Split

theorem joint_block_eq_ker_block {K I Y V : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
    (a : I → Y →ₗ[K] K) (B : (I → K) →ₗ[K] V) (i : I) :
    joint a B ⊓ supportedOn (stableGroup a i) =
      B.ker ⊓ supportedOn (stableGroup a i) := by
  apply le_antisymm
  · intro w hw
    exact ⟨LinearMap.mem_ker.mpr hw.1.1, hw.2⟩
  · intro w hw
    have hzero : B w = 0 := LinearMap.mem_ker.mp hw.1
    refine ⟨⟨hzero, fun y => ?_⟩, hw.2⟩
    have he : diag a y w = a i y • w := by
      funext j
      change a j y * w j = a i y * w j
      by_cases hj : j ∈ stableGroup a i
      · rw [(mem_stableGroup a i j).mp hj]
      · rw [hw.2 j hj, mul_zero, mul_zero]
    rw [he, map_smul, hzero, smul_zero]

theorem stable_joint_excluded_of_diag {K I Y V : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
    (a : I → Y →ₗ[K] K) (B : (I → K) →ₗ[K] V)
    (hlabels : Fintype.card I = 14)
    (hstable : ∀ y v, v ∈ joint a B → diag a y v ∈ joint a B)
    (hdim : ∀ i, finrank K ↥(B.ker ⊓ supportedOn (stableGroup a i)) ≤ 1)
    (hcases :
      (finrank K (joint a B) = 4 ∧ ∀ i,
        (B.ker ⊓ supportedOn (stableGroup a i)) ≠ ⊥ → 4 ≤ (stableGroup a i).card) ∨
      (finrank K (joint a B) = 5 ∧ ∀ i,
        (B.ker ⊓ supportedOn (stableGroup a i)) ≠ ⊥ → 3 ≤ (stableGroup a i).card)) :
    False := by
  apply stable_joint_excluded a B hlabels
  · exact fun i v hv => project a ⊤ (joint a B) (fun y _ w hw => hstable y w hw) i v hv
  · intro i; rw [joint_block_eq_ker_block]; exact hdim i
  · simpa only [joint_block_eq_ker_block] using hcases

#print axioms joint_block_eq_ker_block
#print axioms stable_joint_excluded_of_diag
end R21.Split

