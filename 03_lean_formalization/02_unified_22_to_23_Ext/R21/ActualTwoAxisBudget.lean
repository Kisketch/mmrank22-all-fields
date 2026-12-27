import R21.ActualAutomaticIndependentPair
import MMRank.TensorRank
set_option autoImplicit false


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- Actual b-times-q-annihilating inputs are supported by J. -/
def twoAxisDot (q : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K := {
  toFun := fun f => q ⬝ᵥ f
  map_add' := by intro x y; exact dotProduct_add q x y
  map_smul' := by intro c x; exact dotProduct_smul c q x }

def twoAxisRowSpace (q : Fin 3 → K) : Submodule K (Fin 3 → K) :=
  (twoAxisDot q).ker

/-- The actual second-leg readout, restricted to the two-axis input space. -/
def twoAxisRead (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (i : I) : twoAxisRowSpace q →ₗ[K] K :=
  ((LinearMap.proj i).comp (alg.toCoefficients.beta.comp (vecMulVecBilin K K b))).domRestrict (twoAxisRowSpace q)

/-- Actual readout-output pairs in the quotient by b⊗P*. -/
noncomputable def twoAxisExternalPair (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (i : I) :
    twoAxisRowSpace q →ₗ[K] ((Matrix (Fin 3) (Fin 3) K) ⧸ fixedColumnSpace b) :=
  (twoAxisRead alg b q i).smulRight ((fixedColumnSpace b).mkQ (alg.W i))

noncomputable def twoAxisExternalSum (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I) :
    (J → K) →ₗ[K] (twoAxisRowSpace q →ₗ[K] ((Matrix (Fin 3) (Fin 3) K) ⧸ fixedColumnSpace b)) :=
  Fintype.linearCombination K (fun i : J => twoAxisExternalPair alg b q i)

/-- The actual first factors span at least six dimensions, without assuming
    any nonzero term or any algorithm length. -/
theorem two_axis_actual_first_span_at_least_six
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I) (hb : b ≠ 0)
    (hsupp : ∀ f : Fin 3 → K, q ⬝ᵥ f = 0 → ∀ i ∉ J,
      trace (alg.V i * vecMulVec b f) = 0) :
    6 ≤ finrank K (Submodule.span K (alg.U '' J)) := by
  classical
  let F := twoAxisRowSpace q
  let P := alg.rotate.rotate.toCoefficients.supportedTestParameters b J
  have hsub : F ≤ P := by
    intro f hf
    apply (Coefficients.mem_supportedTestParameters _ _ _ _).mpr
    intro i hi
    change trace (alg.V i * vecMulVec b f) = 0
    exact hsupp f (show q ⬝ᵥ f = 0 from hf) i hi
  have hdim : 2 ≤ finrank K F := by
    let l := twoAxisDot q
    have hh := l.finrank_range_add_finrank_ker
    have hb' := Submodule.finrank_le l.range
    rw [Module.finrank_fintype_fun_eq_card] at hh
    simp only [Fintype.card_fin] at hh
    simp only [finrank_self] at hb'
    change 2 ≤ finrank K l.ker
    omega
  have hP := Submodule.finrank_mono hsub
  have hmass := Submodule.finrank_mono (alg.rotate.rotate.matricesInto_testParameters_le_span b hb J)
  rw [finrank_matricesInto] at hmass
  change Fintype.card (Fin 3) * finrank K P ≤
    finrank K (Submodule.span K (alg.U '' J)) at hmass
  simp only [Fintype.card_fin] at hmass
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- The actual complete first-factor span and the rank of the actual
    q-annihilating readout/output-quotient family share the J-label budget. -/
theorem two_axis_actual_joint_budget
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I)
    (hsupp : ∀ f : Fin 3 → K, q ⬝ᵥ f = 0 → ∀ i ∉ J,
      trace (alg.V i * vecMulVec b f) = 0) :
    finrank K (Submodule.span K (alg.U '' J)) +
      finrank K (twoAxisExternalSum alg b q J).range ≤ J.ncard := by
  classical
  let U := Matrix (Fin 3) (Fin 3) K
  let ev : Module.Dual K U →ₗ[K] (J → K) :=
    LinearMap.pi (fun i : J => (Module.Dual.eval K U) (alg.U i))
  let ex := twoAxisExternalSum alg b q J
  have hker : ev.range ≤ ex.ker := by
    rintro _ ⟨φ, rfl⟩
    apply LinearMap.ext
    intro f
    obtain ⟨A,hA,_⟩ := exists_unique_trace_representation φ
    have he := alg.exact_formula A (vecMulVec b f.val)
    have hs : (∑ i, (trace (alg.U i * A) * trace (alg.V i * vecMulVec b f.val)) • alg.W i) =
        ∑ i : J, (trace (alg.U i * A) * trace (alg.V i * vecMulVec b f.val)) • alg.W i := by
      apply Finset.sum_congr_set J _ _ (fun _ _ => rfl)
      intro i hi
      have hz := hsupp f.val (show q ⬝ᵥ f.val = 0 from f.property) i hi
      simp [hz]
    change vecMulVec b f.val * A =
      ∑ i, (trace (alg.U i * A) * trace (alg.V i * vecMulVec b f.val)) • alg.W i at he
    rw [hs, Matrix.vecMulVec_mul] at he
    have hzero : (fixedColumnSpace b).mkQ (vecMulVec b (f.val ᵥ* A)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨f.val ᵥ* A, rfl⟩
    have hh := congrArg (fixedColumnSpace b).mkQ he
    rw [hzero] at hh
    change (ex (ev φ)) f = 0
    simp only [ex, twoAxisExternalSum, Fintype.linearCombination_apply,
      ev, LinearMap.pi_apply, Module.Dual.eval_apply, hA,
      LinearMap.sum_apply, LinearMap.smul_apply, twoAxisExternalPair,
      LinearMap.smulRight_apply, twoAxisRead, LinearMap.domRestrict_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Coefficients.beta,
      traceCoordinates, vecMulVecBilin, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
    simpa only [map_sum, map_smul] using hh.symm
  have hi := Submodule.finrank_mono hker
  have hr := ex.finrank_range_add_finrank_ker
  have hev : finrank K ev.range = finrank K (Submodule.span K (alg.U '' J)) := by
    rw [finrank_range_familyEvaluation]
    have hs : Set.range (fun i : J => alg.U i) = alg.U '' J := by
      ext X
      simp
    rw [hs]
  rw [hev] at hi
  rw [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard] at hr
  change finrank K (Submodule.span K (alg.U '' J)) + finrank K ex.range ≤ J.ncard
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- The actual complete first factors contain every matrix whose rows kill q. -/
theorem two_axis_actual_first_span_contains
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I) (hb : b ≠ 0)
    (hsupp : ∀ f : Fin 3 → K, q ⬝ᵥ f = 0 → ∀ i ∉ J,
      trace (alg.V i * vecMulVec b f) = 0) :
    matricesInto (S := Fin 3) (twoAxisRowSpace q) ≤
      Submodule.span K (alg.U '' J) := by
  classical
  let P := alg.rotate.rotate.toCoefficients.supportedTestParameters b J
  have hsub : twoAxisRowSpace q ≤ P := by
    intro f hf
    apply (Coefficients.mem_supportedTestParameters _ _ _ _).mpr
    intro i hi
    change trace (alg.V i * vecMulVec b f) = 0
    exact hsupp f (show q ⬝ᵥ f = 0 from hf) i hi
  have hi : matricesInto (S := Fin 3) (twoAxisRowSpace q) ≤ matricesInto (S := Fin 3) P := by
    intro B hB
    rw [mem_matricesInto] at hB ⊢
    exact hB.trans hsub
  exact hi.trans (alg.rotate.rotate.matricesInto_testParameters_le_span b hb J)

/-- The same actual label set has both the genuine six-dimensional slice
    and the shared first-span/external-pair dimension budget. -/
theorem two_axis_actual_complete_budget
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I) (hb : b ≠ 0)
    (hsupp : ∀ f : Fin 3 → K, q ⬝ᵥ f = 0 → ∀ i ∉ J,
      trace (alg.V i * vecMulVec b f) = 0) :
    matricesInto (S := Fin 3) (twoAxisRowSpace q) ≤ Submodule.span K (alg.U '' J) ∧
    6 ≤ finrank K (Submodule.span K (alg.U '' J)) ∧
    finrank K (Submodule.span K (alg.U '' J)) +
      finrank K (twoAxisExternalSum alg b q J).range ≤ J.ncard := by
  exact ⟨alg.two_axis_actual_first_span_contains b q J hb hsupp,
    alg.two_axis_actual_first_span_at_least_six b q J hb hsupp,
    alg.two_axis_actual_joint_budget b q J hsupp⟩

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- If one actual q-annihilating input reads every J label, evaluation on
    that same input sees the whole actual output quotient span. -/
theorem two_axis_full_read_output_quotient_lower
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q f : Fin 3 → K) (J : Set I) (hf : q ⬝ᵥ f = 0)
    (hread : ∀ i ∈ J, trace (alg.V i * vecMulVec b f) ≠ 0) :
    finrank K (Submodule.span K (Set.range (fun i : J =>
      (fixedColumnSpace b).mkQ (alg.W i)))) ≤
      finrank K (twoAxisExternalSum alg b q J).range := by
  classical
  let F := twoAxisRowSpace q
  let Q := (Matrix (Fin 3) (Fin 3) K) ⧸ fixedColumnSpace b
  let f0 : F := ⟨f,hf⟩
  let eval : (F →ₗ[K] Q) →ₗ[K] Q := (LinearMap.applyₗ (R := K) (M := F) (M₂ := Q)) f0
  let ex := twoAxisExternalSum alg b q J
  let w : J → Q := fun i => (fixedColumnSpace b).mkQ (alg.W i)
  let c : J → K := fun i => trace (alg.V i * vecMulVec b f)
  have hc : ∀ i, c i ≠ 0 := fun i => hread i i.property
  have he : eval.comp ex = Fintype.linearCombination K (fun i : J => c i • w i) := by
    ext x
    simp [eval, ex, twoAxisExternalSum, twoAxisExternalPair, twoAxisRead,
      Coefficients.beta, traceCoordinates, vecMulVecBilin, c, w, f0,
      Fintype.linearCombination_apply, Pi.single_apply, smul_smul]
  have hh := Submodule.finrank_map_le eval ex.range
  rw [← LinearMap.range_comp, he, Fintype.range_linearCombination,
    span_range_smul_eq_of_ne_zero w c hc] at hh
  exact hh

/-- The actual twelve-label, full-read, four-dimensional output-quotient
    configuration forces the complete first-factor span to have dimension ≤8. -/
theorem two_axis_twelve_labels_full_read_first_span_le_eight
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q f : Fin 3 → K) (J : Set I)
    (hsupp : ∀ z : Fin 3 → K, q ⬝ᵥ z = 0 → ∀ i ∉ J,
      trace (alg.V i * vecMulVec b z) = 0)
    (hf : q ⬝ᵥ f = 0)
    (hread : ∀ i ∈ J, trace (alg.V i * vecMulVec b f) ≠ 0)
    (hcard : J.ncard ≤ 12)
    (hout : 4 ≤ finrank K (Submodule.span K (Set.range (fun i : J =>
      (fixedColumnSpace b).mkQ (alg.W i))))) :
    finrank K (Submodule.span K (alg.U '' J)) ≤ 8 := by
  have hb := alg.two_axis_actual_joint_budget b q J hsupp
  have he := alg.two_axis_full_read_output_quotient_lower b q f J hf hread
  omega

end MMRank.ExactAlgorithm
