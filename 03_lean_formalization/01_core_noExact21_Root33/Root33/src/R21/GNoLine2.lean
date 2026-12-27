import Cap.PhysicalLineCapacity21

set_option autoImplicit false

namespace D4R21

open Matrix MMRank

variable {K I : Type*} [Field K] [Fintype I]

theorem not_common_column_of_duals
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I) (hG : G.ncard = 7)
    (hvisible : ∀ i ∈ G, ∃ C ∈ alg.toCoefficients.supportedTests G,
      alg.toCoefficients.gamma C i ≠ 0)
    (hdual : ∀ i ∈ G, ∃ B : Matrix (Fin 3) (Fin 3) K,
      ∀ C ∈ alg.toCoefficients.supportedTests G,
        C * B = (alg.toCoefficients.gamma C i) • alg.U i)
    (p : Fin 3 → K) (hp : p ≠ 0) :
    ¬ (∀ C ∈ alg.toCoefficients.supportedTests G, ∀ v : Fin 3 → K,
      C *ᵥ v ∈ Submodule.span K {p}) := by
  intro hline
  have hspan : Submodule.span K (alg.U '' G) ≤ fixedColumnSpace (Q := Fin 3) p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨C, hC, hn⟩ := hvisible i hi
    obtain ⟨B, hB⟩ := hdual i hi
    apply (transpose_mem_matricesInto_span_iff p (alg.U i)).mp
    apply (mem_matricesInto (Submodule.span K {p}) _).mpr
    rintro _ ⟨v, rfl⟩
    have hm : (alg.toCoefficients.gamma C i • alg.U i) *ᵥ v ∈
        Submodule.span K {p} := by
      rw [← hB C hC, ← Matrix.mulVec_mulVec]
      exact hline C hC (B *ᵥ v)
    have hs := (Submodule.span K {p}).smul_mem (alg.toCoefficients.gamma C i)⁻¹ hm
    simpa only [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hn, one_smul,
      Matrix.vecMulLinear_apply, Matrix.vecMul_transpose] using hs
  have hc := (alg.column_class_capacity_at_twenty_one (by decide) (by decide)
    (by decide) hl p hp G hspan).1
  omega

#print axioms not_common_column_of_duals
end D4R21