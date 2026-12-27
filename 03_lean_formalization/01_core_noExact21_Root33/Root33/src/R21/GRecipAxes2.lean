import MMRank.ReciprocalColumnSpace

set_option autoImplicit false

namespace D4R21.GRecipAxes

open Matrix

variable {K : Type*} [Field K]

private theorem firstAxis
    (C : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hRecip : ∀ u v, u ᵥ* C v = v ᵥ* C u)
    (x0 x1 f0 f1 u0 u1 z0 z1 : Fin 3 → K)
    (hRange : C.range = Submodule.span K {vecMulVec x0 f0, vecMulVec x1 f1})
    (hu00 : u0 ⬝ᵥ x0 = 1) (hu01 : u0 ⬝ᵥ x1 = 0)
    (hu10 : u1 ⬝ᵥ x0 = 0) (hu11 : u1 ⬝ᵥ x1 = 1)
    (hf00 : f0 ⬝ᵥ z0 = 1) (hf01 : f0 ⬝ᵥ z1 = 0)
    (hf11 : f1 ⬝ᵥ z1 = 1) :
    ∃ a : K, a ≠ 0 ∧ C u0 = a • vecMulVec x0 f0 := by
  classical
  have hmem (u : Fin 3 → K) :
      C u ∈ Submodule.span K {vecMulVec x0 f0, vecMulVec x1 f1} := by
    rw [← hRange]
    exact ⟨u, rfl⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hmem u0)
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp (hmem u1)
  have hleft : u1 ᵥ* C u0 = b • f1 := by
    rw [← hab, vecMul_add, vecMul_smul, vecMul_smul, vecMul_vecMulVec, vecMul_vecMulVec]
    simp [hu10, hu11]
  have hright : u0 ᵥ* C u1 = c • f0 := by
    rw [← hcd, vecMul_add, vecMul_smul, vecMul_smul, vecMul_vecMulVec, vecMul_vecMulVec]
    simp [hu00, hu01]
  have hcross : b • f1 = c • f0 := hleft.symm.trans ((hRecip u1 u0).trans hright)
  have hb : b = 0 := by
    have hread := congrArg (fun v : Fin 3 → K => v ⬝ᵥ z1) hcross
    simpa only [smul_dotProduct, hf01, hf11, smul_eq_mul, mul_one, mul_zero] using hread
  have hu : C u0 = a • vecMulVec x0 f0 := by
    simpa [hb] using hab.symm
  refine ⟨a, ?_, hu⟩
  intro ha
  have hzero : C u0 = 0 := by simp [hu, ha]
  have haxis : vecMulVec x0 f0 ∈ C.range := by
    rw [hRange]
    exact Submodule.subset_span (by simp)
  obtain ⟨v, hv⟩ := haxis
  have hrow := hRecip u0 v
  rw [hv, hzero, vecMul_vecMulVec, hu00, one_smul, vecMul_zero] at hrow
  have hread := congrArg (fun w : Fin 3 → K => w ⬝ᵥ z0) hrow
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [hf00] using hread)

/-- A reciprocal family with two outer-product axes is diagonal on the dual inputs. -/
theorem reciprocalAxes
    (C : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hRecip : ∀ u v, u ᵥ* C v = v ᵥ* C u)
    (x0 x1 f0 f1 u0 u1 z0 z1 : Fin 3 → K)
    (hRange : C.range = Submodule.span K {vecMulVec x0 f0, vecMulVec x1 f1})
    (hu00 : u0 ⬝ᵥ x0 = 1) (hu01 : u0 ⬝ᵥ x1 = 0)
    (hu10 : u1 ⬝ᵥ x0 = 0) (hu11 : u1 ⬝ᵥ x1 = 1)
    (hf00 : f0 ⬝ᵥ z0 = 1) (hf01 : f0 ⬝ᵥ z1 = 0)
    (hf10 : f1 ⬝ᵥ z0 = 0) (hf11 : f1 ⬝ᵥ z1 = 1) :
    (∃ a : K, a ≠ 0 ∧ C u0 = a • vecMulVec x0 f0) ∧
      (∃ b : K, b ≠ 0 ∧ C u1 = b • vecMulVec x1 f1) := by
  constructor
  · exact firstAxis C hRecip x0 x1 f0 f1 u0 u1 z0 z1
      hRange hu00 hu01 hu10 hu11 hf00 hf01 hf11
  · have hSwap : ({vecMulVec x0 f0, vecMulVec x1 f1} : Set _) =
        {vecMulVec x1 f1, vecMulVec x0 f0} := by
      ext M
      simp [or_comm]
    rw [hSwap] at hRange
    exact firstAxis C hRecip x1 x0 f1 f0 u1 u0 z1 z0
      hRange hu11 hu10 hu01 hu00 hf11 hf10 hf00

end D4R21.GRecipAxes

#print axioms D4R21.GRecipAxes.reciprocalAxes
