import R21.GColPlane
import MMRank.PointWordPhysical
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical

namespace D4R21

theorem reciprocal_range_of_section {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (core : alg.NormalizedHyperplaneCore) (G : Set I)
    (w : I → K)
    (hw : w ∈ conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn core.F))
    (himage : (alg.toCoefficients.alphaOn core.F).map (LinearMap.mulRight K w) =
      coordinateSection K alg.toCoefficients.gamma.range G) :
    ∃ (η : Fin 3 → K) (C : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K),
      η ≠ 0 ∧ core.F = coordinateHyperplane η ∧
      C.range = alg.toCoefficients.supportedTests G ∧
      (∀ u v, u ᵥ* C v = v ᵥ* C u) ∧
      ∀ u i, alg.toCoefficients.gamma (C u) i = (u ⬝ᵥ (alg.U i *ᵥ η)) * w i := by
  obtain ⟨η,hη,hF,_⟩ := core.generic_column
  rw [hF] at hw himage
  let d : conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)) := ⟨w,hw⟩
  let C := (alg.conductorMatrix (coordinateHyperplane η) d).comp (hyperplaneInput η)
  have hr : C.range = (alg.conductorMatrix (coordinateHyperplane η) d).range := by
    ext D
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨hyperplaneInput η x, rfl⟩
    · rintro ⟨A, rfl⟩
      obtain ⟨x, rfl⟩ := hyperplaneInput_surjective η hη A
      exact ⟨x, rfl⟩
  refine ⟨η,C,hη,hF,?_,fun u v => (alg.conductorMatrix_hyperplane_reciprocity η hη d u v).symm,?_⟩
  · have he : C.range.map alg.toCoefficients.gamma =
        coordinateSection K alg.toCoefficients.gamma.range G := by
      rw [hr, alg.conductorMatrix_range_map_gamma]
      exact himage
    ext X
    change X ∈ C.range ↔ alg.toCoefficients.gamma X ∈ coordinateSection K alg.toCoefficients.gamma.range G
    rw [← he]
    constructor
    · intro h; exact ⟨X,h,rfl⟩
    · rintro ⟨Y,hY,hXY⟩
      exact alg.gamma_injective hXY ▸ hY
  · intro u i
    dsimp only [C, LinearMap.comp_apply]
    rw [alg.gamma_conductorMatrix, Pi.mul_apply, Coefficients.alpha_hyperplaneInput_apply]

theorem axis_read_nonzero_row {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η u : Fin 3 → K) (w : I → K)
    (A : Matrix (Fin 3) (Fin 3) K) (k : K) (hk : k ≠ 0)
    (i : I) (hi : alg.toCoefficients.gamma A i ≠ 0)
    (h : alg.toCoefficients.gamma (k • A) i = (u ⬝ᵥ (alg.U i *ᵥ η)) * w i) :
    u ᵥ* alg.U i ≠ 0 := by
  intro hzero
  rw [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.dotProduct_mulVec, hzero,
    zero_dotProduct, zero_mul] at h
  exact mul_ne_zero hk hi h

#print axioms reciprocal_range_of_section
#print axioms axis_read_nonzero_row
end D4R21
