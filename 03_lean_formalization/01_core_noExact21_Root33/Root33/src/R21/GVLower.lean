import MMRank.SupportedTestSpace

set_option autoImplicit false

open MMRank Matrix Module
open scoped Classical BigOperators

namespace D4R21

variable {K I : Type*} [Field K] [Fintype I]

theorem seven_image_finrank_ge_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (G : Set I)
    (hF : finrank K F = 2) (_h7 : G.ncard = 7)
    (hG : G = {i | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F})
    (hdim : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hr : ∀ s : Fin 3 → K, s ≠ 0 →
      ¬ (∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G)) :
    2 ≤ finrank K (alg.toCoefficients.supportedTestImage G) := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  have hGcols : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F := by
    intro i hi
    rw [hG] at hi
    exact hi
  have hcap : finrank K T ≤ finrank K F * finrank K H :=
    alg.supportedTests_capacity F G hGcols
  change finrank K T = 2 at hdim
  rw [hdim, hF] at hcap
  change 2 ≤ finrank K H
  by_contra hsmall
  have hH1 : finrank K H = 1 := by omega
  have hHne : H ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hH1
    omega
  obtain ⟨s, hsH, hs⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHne
  have hHs : H = Submodule.span K {s} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hH1 hsH hs
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hs
  let L : F →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun p => vecMulVec p.val s
      map_add' := fun p q => by ext i j; simp [vecMulVec_apply, add_mul]
      map_smul' := fun a p => by ext i j; simp [vecMulVec_apply, mul_assoc] }
  have hsub : T ≤ L.range := by
    intro C hC
    have hrow : ∀ i, ∃ a : K, a • s = C i := by
      intro i
      apply Submodule.mem_span_singleton.mp
      rw [← hHs]
      apply le_iSup (fun D : T => D.val.vecMulLinear.range) ⟨C, hC⟩
      rw [range_vecMulLinear]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose p hp using hrow
    have hCp : vecMulVec p s = C := by
      ext i j
      exact congrFun (hp i) j
    have hcols := (mem_matricesInto F _).mp
      (alg.supportedTests_columns F G hGcols ⟨C, hC⟩)
    have hkF : C.transpose k ∈ F := by
      apply hcols
      rw [range_vecMulLinear]
      exact Submodule.subset_span (Set.mem_range_self k)
    have hcolumn : C.transpose k = s k • p := by
      ext i
      have hi := congrFun (hp i) k
      change C i k = s k * p i
      change p i * s k = C i k at hi
      rw [← hi, mul_comm]
    have hpF : p ∈ F := by
      rw [hcolumn] at hkF
      simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using F.smul_mem (s k)⁻¹ hkF
    exact ⟨⟨p, hpF⟩, hCp⟩
  have hEq : T = L.range := by
    apply Submodule.eq_of_le_of_finrank_eq hsub
    have hle := L.finrank_range_le
    have hge := Submodule.finrank_mono hsub
    omega
  apply hr s hs
  intro v hv
  change vecMulVec v s ∈ T
  rw [hEq]
  exact ⟨⟨v, hv⟩, rfl⟩

theorem seven_V_span_finrank_ge_six
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (G : Set I)
    (hF : finrank K F = 2) (h7 : G.ncard = 7)
    (hG : G = {i | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F})
    (hdim : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hr : ∀ s : Fin 3 → K, s ≠ 0 →
      ¬ (∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G)) :
    6 ≤ finrank K (Submodule.span K (alg.V '' G)) := by
  have himage := seven_image_finrank_ge_two alg F G hF h7 hG hdim hr
  have hmass := alg.supportedTestImage_mass G
  rw [Fintype.card_fin] at hmass
  omega

#print axioms seven_image_finrank_ge_two
#print axioms seven_V_span_finrank_ge_six

end D4R21
