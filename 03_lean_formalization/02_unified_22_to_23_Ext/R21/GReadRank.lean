import MMRank.SupportedTestSpace

set_option autoImplicit false

open MMRank Matrix Module

namespace D4R21

variable {K I : Type*} [Field K] [Fintype I]

/-- Evaluate the simultaneous right action of the tests supported on G. -/
def testRead (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I) :
    (Fin 3 → K) →ₗ[K] (↥(alg.toCoefficients.supportedTests G) → Fin 3 → K) where
  toFun v C := C.val *ᵥ v
  map_add' v w := by
    funext C
    exact C.val.mulVecLin.map_add v w
  map_smul' a v := by
    funext C
    exact C.val.mulVecLin.map_smul a v

/-- Seven supported labels impose a rank bound on simultaneous right action. -/
theorem testRead_rank (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (hG : G.ncard = 7) :
    finrank K (testRead alg G).range ≤ 2 := by
  classical
  let E := alg.toCoefficients.supportedTestImage G
  have hmass : Fintype.card (Fin 3) * finrank K E ≤ G.ncard :=
    (alg.supportedTestImage_mass G).trans (alg.rotate.finrank_span_coefficients_le_ncard G)
  have hker : coordinateOrthogonal E ≤ (testRead alg G).ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    funext C i
    have hrow : C.val i ∈ C.val.vecMulLinear.range := by
      rw [range_vecMulLinear]
      exact Submodule.subset_span (Set.mem_range_self i)
    have hle : C.val.vecMulLinear.range ≤ E :=
      le_iSup (fun D : alg.toCoefficients.supportedTests G ↦ D.val.vecMulLinear.range) C
    change C.val i ⬝ᵥ v = 0
    have hz := hv (C.val i) (hle hrow)
    simpa only [dotProductBilin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_comm] using hz
  have horth := Submodule.finrank_mono hker
  rw [finrank_coordinateOrthogonal] at horth
  have hrank := (testRead alg G).finrank_range_add_finrank_ker
  simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, hG] at hmass horth hrank
  omega

#print axioms testRead_rank

end D4R21
