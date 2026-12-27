import R21.SectionG
import MMRank.SupportedTestSpace
set_option autoImplicit false
open MMRank Matrix Module
namespace D4R21

theorem supportedTest_of_separating_word
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (M : Submodule K (I → K)) (G : Set I) (w : I → K)
    (hone : (1 : I → K) ∈ M)
    (hsupp : {i | w i ≠ 0} = G)
    (himage : M.map (LinearMap.mulRight K w) =
       coordinateSection K alg.toCoefficients.gamma.range G)
    (i j : I) (hj : j ∈ G) (sep : ∃ x ∈ M, x i ≠ x j) :
    ∃ C ∈ alg.toCoefficients.supportedTests G,
      alg.toCoefficients.gamma C i = 0 ∧ alg.toCoefficients.gamma C j ≠ 0 := by
  classical
  obtain ⟨x,hx,hneq⟩ := sep
  let y := x - x i • (1 : I → K)
  have hy : y ∈ M := M.sub_mem hx (M.smul_mem _ hone)
  have hm : LinearMap.mulRight K w y ∈ coordinateSection K alg.toCoefficients.gamma.range G := by
    rw [← himage]
    exact ⟨y,hy,rfl⟩
  obtain ⟨C,hC⟩ := (mem_coordinateSection.mp hm).1
  have htest : C ∈ alg.toCoefficients.supportedTests G := by
    change alg.toCoefficients.gamma C ∈ coordinateSection K alg.toCoefficients.gamma.range G
    rw [hC]
    exact hm
  have hw : w j ≠ 0 := by
    rw [← hsupp] at hj
    exact hj
  refine ⟨C,htest,?_⟩
  rw [hC]
  change y i * w i = 0 ∧ y j * w j ≠ 0
  constructor
  · simp [y]
  · apply mul_ne_zero _ hw
    simpa [y] using sub_ne_zero.mpr (Ne.symm hneq)

#print axioms supportedTest_of_separating_word
end D4R21