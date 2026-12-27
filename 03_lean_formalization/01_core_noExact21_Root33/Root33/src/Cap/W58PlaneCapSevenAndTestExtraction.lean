import Cap.W57PhysicalPlaneCapacitySixUnconditional
import Cap.LowVisibleFullSplit

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section ArbitraryFieldPlaneTestAndExtStructure

variable {K I : Type*} [Field K] [Fintype I]

private lemma dotProduct_mulVec_eq_vecMul_dotProduct_w58 {P Q : Type*} [Fintype P] [Fintype Q]
    (x₀ : P → K) (M : Matrix P Q K) (y : Q → K) :
    x₀ ⬝ᵥ (M *ᵥ y) = (x₀ ᵥ* M) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => ?_))
  ring

private lemma trace_mul_vecMulVec_w58 {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q K) (y : Q → K) (x₀ : P → K) :
    trace (M * vecMulVec y x₀) = x₀ ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

private lemma matrix_mul_vecMulVec_w58 {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S]
    (B : Matrix S Q K) (y : Q → K) (x₀ : P → K) :
    B * vecMulVec y x₀ = vecMulVec (B *ᵥ y) x₀ := by
  ext s p
  simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma vecMulVec_mul_matrix_w58 {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S]
    (b : S → K) (x₀ : P → K) (C : Matrix P Q K) :
    vecMulVec b x₀ * C = vecMulVec b (x₀ ᵥ* C) := by
  ext s q
  simp [Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private lemma trace_vecMulVec_w58 {S : Type*} [Fintype S] (a b : S → K) :
    trace (vecMulVec a b) = a ⬝ᵥ b := by
  simp [Matrix.trace, vecMulVec, dotProduct]

private lemma transpose_mem_matricesInto_iff_mulVec_w58 {P Q : Type*} [Fintype P] [Fintype Q]
    (F : Submodule K (P → K)) (M : Matrix P Q K) :
    M.transpose ∈ matricesInto (S := Q) F ↔ M.mulVecLin.range ≤ F := by
  rw [mem_matricesInto]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    exact h ⟨x, by ext p; simp [Matrix.mulVec, dotProduct]⟩
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    exact h ⟨x, by ext p; simp [Matrix.mulVec, dotProduct]⟩

private lemma vecMul_eq_zero_of_mem_matricesInto_orthogonal_w58
    {F : Submodule K (Fin 3 → K)} {x₀ : Fin 3 → K}
    (hx₀ : x₀ ∈ coordinateOrthogonal F)
    {M : Matrix (Fin 3) (Fin 3) K} (hM : M.transpose ∈ matricesInto (S := Fin 3) F) :
    x₀ ᵥ* M = 0 := by
  have hmul : M.mulVecLin.range ≤ F :=
    (transpose_mem_matricesInto_iff_mulVec_w58 F M).mp hM
  ext j
  have hmem : M *ᵥ Pi.single j (1 : K) ∈ F := hmul ⟨Pi.single j 1, rfl⟩
  have hdot : (M *ᵥ Pi.single j (1 : K)) ⬝ᵥ x₀ = 0 := hx₀ _ hmem
  rw [dotProduct_comm, dotProduct_mulVec_eq_vecMul_dotProduct_w58, dotProduct_single, mul_one] at hdot
  exact hdot

/-- Any `7`-label physical column plane at length `21` has at least one nonzero actual
    supported test (`supportedTests_exterior_budget` over **every** `[Field K]`). -/
theorem plane_supportedTests_dim_ge_one_of_card_eq_seven
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 7)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    1 ≤ finrank K (alg.toCoefficients.supportedTests G) := by
  have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
  simp only [Fintype.card_fin, hcard, hl, hF] at he
  omega

/-- Over **every** `[Field K]`, a `7`-label physical column plane at length `21` has supported
    output test dimension `1` or `2` (`seven_plane_test_space.md`: `d ∈ {1, 2}`). -/
theorem seven_plane_supportedTests_dim_range
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 7)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    finrank K (alg.toCoefficients.supportedTests G) = 1 ∨
      finrank K (alg.toCoefficients.supportedTests G) = 2 := by
  have h1 := alg.plane_supportedTests_dim_ge_one_of_card_eq_seven hl F hF G hcard hG
  have hvis : (alg.visibleTestLabels G).ncard ≤ 8 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset G) (Set.toFinite G)).trans (by omega)
  have h2 := alg.low_visible_supported_tests_dimension_le_two G hvis
  omega

/-- Over **every** `[Field K]`, any `8`-label physical column plane at length `21` has
    supported test dimension exactly `2`. -/
theorem plane_supportedTests_dim_eq_two_of_card_eq_eight
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    finrank K (alg.toCoefficients.supportedTests G) = 2 :=
  alg.eight_plane_supported_tests_dimension_two hl F hF G hcard hG

/-- Over **every** `[Field K]` at length `21`, any label set `G` with `2 ≤ dim (supportedTests G)`
    has at least `6` actually visible labels (`6 ≤ |visibleTestLabels G|`). -/
theorem visibleTestLabels_card_ge_six_of_dim_ge_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G)) :
    6 ≤ (alg.visibleTestLabels G).ncard := by
  by_contra! hlt
  have hvis6 : (alg.visibleTestLabels G).ncard ≤ 6 := by omega
  have hsat := (alg.six_visible_two_tests_saturation hl G hT hvis6).1
  omega

/-- For **every** `[Field K]` and **any** 2-D column plane `F` with `G := {i | (U i)ᵀ ∈ matricesInto F}`
    and `J := Gᶜ`, the exterior second-factor map `sevenPlaneMapB alg J` has full rank `9`
    (`finrank K (sevenPlaneMapB alg J).range = 9`), with zero extra hypotheses! -/
theorem seven_plane_mapB_range_eq_nine
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
    finrank K (sevenPlaneMapB alg Gᶜ).range = 9 := by
  classical
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := Gᶜ
  let R := (sevenPlaneMapB alg J).range
  have horth : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  have hne : coordinateOrthogonal F ≠ ⊥ := by
    intro hz; rw [hz, finrank_bot] at horth; omega
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hx₀U : ∀ i ∈ G, x₀ ᵥ* alg.U i = 0 := fun i hi =>
    vecMul_eq_zero_of_mem_matricesInto_orthogonal_w58 hx₀_mem hi
  have hRtop : R = ⊤ := by
    by_contra hnt
    have hlt : finrank K R < 9 := by
      have hsub : finrank K R < finrank K (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K)) :=
        Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnt)
      have h9 : finrank K (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K)) = 9 := by
        rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one]
      omega
    let trEval : Matrix (Fin 3) (Fin 3) K →ₗ[K] (R →ₗ[K] K) := {
      toFun := fun B => {
        toFun := fun M => trace (M.1 * B)
        map_add' := fun M₁ M₂ => by simp [Matrix.add_mul, trace_add]
        map_smul' := fun r M => by simp }
      map_add' := fun B₁ B₂ => by ext M; simp [Matrix.mul_add, trace_add]
      map_smul' := fun r B => by ext M; simp }
    have hdim := trEval.finrank_range_add_finrank_ker
    have hmat9 : finrank K (Matrix (Fin 3) (Fin 3) K) = 9 := by
      rw [Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one]
    rw [hmat9] at hdim
    have hrng : finrank K trEval.range ≤ finrank K R := by
      have h1 := Submodule.finrank_le trEval.range
      rw [Module.finrank_linearMap, finrank_self, mul_one] at h1
      exact h1
    have hker_pos : 0 < finrank K trEval.ker := by omega
    have hker_ne : trEval.ker ≠ ⊥ := by
      intro hz; rw [hz, finrank_bot] at hker_pos; omega
    obtain ⟨B, hBker, hBne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hBJ : ∀ j ∈ J, trace (alg.V j * B) = 0 := by
      intro j hj
      have hmem : alg.V j ∈ R := ⟨Pi.single (⟨j, hj⟩ : J) (1 : K), by
        simp [sevenPlaneMapB, Fintype.linearCombination_apply]⟩
      exact DFunLike.congr_fun hBker ⟨alg.V j, hmem⟩
    have hB_zero : ∀ y : Fin 3 → K, B * vecMulVec y x₀ = 0 := by
      intro y
      have he := alg.exact_formula (vecMulVec y x₀) B
      change B * vecMulVec y x₀ = ∑ i : I,
        (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) • alg.W i at he
      rw [he]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hiG : i ∈ G
      · have htr : trace (alg.U i * vecMulVec y x₀) = 0 := by
          rw [trace_mul_vecMulVec_w58, dotProduct_mulVec_eq_vecMul_dotProduct_w58, hx₀U i hiG,
            zero_dotProduct]
        simp [htr]
      · have hiJ : i ∈ J := hiG
        simp [hBJ i hiJ]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx₀_ne
    apply hBne
    ext r c
    have hBy := congrFun (congrFun (hB_zero (Pi.single c 1)) r) k
    rw [matrix_mul_vecMulVec_w58] at hBy
    change (B *ᵥ Pi.single c 1) r * x₀ k = 0 at hBy
    have hBc : (B *ᵥ Pi.single c 1) r = 0 := (mul_eq_zero.mp hBy).resolve_right hk
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hBc
  dsimp only
  change finrank K R = 9
  rw [hRtop, finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one]

/-- The `6`-dimensional "old output" subspace `{C : Matrix (Fin 3) (Fin 3) K | x₀ ᵥ* C = 0}`
    orthogonal to the physical plane normal `x₀`. -/
def oldOutSubspace (x₀ : Fin 3 → K) : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {C | x₀ ᵥ* C = 0}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, Matrix.vecMul_add] at ha hb ⊢; rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' r a ha := by simp only [Set.mem_ofPred_eq, Matrix.vecMul_smul] at ha ⊢; rw [ha, smul_zero]

/-- Over **every** `[Field K]`, `oldOutSubspace x₀` has `finrank = 6` whenever `x₀ ≠ 0`, and
    always contains `alg.toCoefficients.supportedTests {i | (alg.U i)ᵀ ∈ matricesInto F}`
    when `x₀ ∈ coordinateOrthogonal F`. -/
theorem seven_plane_old_output_subspace_le
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K))
    (x₀ : Fin 3 → K) (hx₀_ne : x₀ ≠ 0) (hx₀_mem : x₀ ∈ coordinateOrthogonal F) :
    finrank K (oldOutSubspace x₀) = 6 ∧
      alg.toCoefficients.supportedTests {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} ≤
        oldOutSubspace x₀ := by
  let rowMul : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) := {
    toFun := fun C => x₀ ᵥ* C
    map_add' := fun C₁ C₂ => by ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r C => by ext j; simp [Matrix.vecMul, dotProduct, mul_left_comm, Finset.mul_sum] }
  have hker : rowMul.ker = oldOutSubspace x₀ := by
    ext C; rfl
  obtain ⟨y, hy⟩ := exists_dotProduct_eq_one x₀ hx₀_ne
  have hsurj : rowMul.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    refine ⟨vecMulVec y v, ?_⟩
    change x₀ ᵥ* vecMulVec y v = v
    ext j
    simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct]
    calc ∑ p : Fin 3, x₀ p * (y p * v j)
        = (∑ p : Fin 3, y p * x₀ p) * v j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun p _ => by ring)
      _ = v j := by change (y ⬝ᵥ x₀) * v j = v j; rw [hy, one_mul]
  have hdim := rowMul.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one, hker] at hdim
  refine ⟨by omega, ?_⟩
  intro C hC
  change x₀ ᵥ* C = 0
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  have hx₀U : ∀ i ∈ G, x₀ ᵥ* alg.U i = 0 := fun i hi =>
    vecMul_eq_zero_of_mem_matricesInto_orthogonal_w58 hx₀_mem hi
  have hzero_vec : ∀ yv : Fin 3 → K, (1 *ᵥ yv) ⬝ᵥ (x₀ ᵥ* C) = 0 := by
    intro yv
    have he := alg.exact_formula (vecMulVec yv x₀) (1 : Matrix (Fin 3) (Fin 3) K)
    change (1 : Matrix (Fin 3) (Fin 3) K) * vecMulVec yv x₀ = ∑ i : I,
      (trace (alg.U i * vecMulVec yv x₀) * trace (alg.V i * 1)) • alg.W i at he
    have htr := congrArg (fun M => trace (M * C)) he
    rw [matrix_mul_vecMulVec_w58, vecMulVec_mul_matrix_w58, trace_vecMulVec_w58] at htr
    rw [htr, Finset.sum_mul, trace_sum]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]
    by_cases hiG : i ∈ G
    · have htr0 : trace (alg.U i * vecMulVec yv x₀) = 0 := by
        rw [trace_mul_vecMulVec_w58, dotProduct_mulVec_eq_vecMul_dotProduct_w58,
          hx₀U i hiG, zero_dotProduct]
      simp [htr0]
    · have hWC : trace (alg.W i * C) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hC i hiG
      simp [hWC]
  ext s
  have hs := hzero_vec (Pi.single s 1)
  rw [Matrix.one_mulVec, single_dotProduct, one_mul] at hs
  exact hs

end ArbitraryFieldPlaneTestAndExtStructure

section InfiniteAndClosedFieldExtraction

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Over `[Infinite K]`, on a `7`-label column plane `G` with `dim T_G = 2` and
    `dim (matrixColumnSpan T_G) = 2`, the visible label count `p := |visibleTestLabels G|`
    satisfies `6 ≤ p ≤ 7`, and the visible second-factor null-evaluation dimension `δ`
    satisfies `δ ≤ p - 6` (`p = 6 ⇒ δ = 0`, `p = 7 ⇒ δ ≤ 1`). -/
theorem seven_plane_visible_null_dim_le_sub_six [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (G : Set I) (hcard : G.ncard = 7)
    (hT2 : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2) :
    ∃ z : Fin 3 → K, z ≠ 0 ∧
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0) ∧
      6 ≤ (alg.visibleTestLabels G).ncard ∧ (alg.visibleTestLabels G).ncard ≤ 7 ∧
      finrank K (Submodule.span K ((fun i => alg.V i *ᵥ z) '' alg.visibleTestLabels G)) ≤
        (alg.visibleTestLabels G).ncard - 6 := by
  have hp6 : 6 ≤ (alg.visibleTestLabels G).ncard :=
    alg.visibleTestLabels_card_ge_six_of_dim_ge_two hl G (by omega)
  have hp7 : (alg.visibleTestLabels G).ncard ≤ 7 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset G) (Set.toFinite G)).trans (by omega)
  obtain ⟨z, hz0, hz⟩ := alg.exists_common_test_axis_of_card_le_eight G (by omega)
  have hbud := alg.common_axis_visible_budget G z hz
  rw [Fintype.card_fin, hcol] at hbud
  exact ⟨z, hz0, hz, hp6, hp7, by omega⟩

/-- Direct `[Infinite K]` extraction of normalizing `(α, y₀)` and `4`-D `Q ≤ ker E` from
    `MMRank.ExactAlgorithm`: for **any** 2-D physical column plane `F`, `G := {i | (U i)ᵀ ∈ matricesInto F}`,
    `J := Gᶜ`, proves `∀ j ∈ J, α j ⬝ᵥ y₀ = 1`, `finrank K (sevenPlaneMapB alg J).range = 9`,
    `Q ≤ (sevenPlaneExtMapE alg α J).ker`, and `finrank K Q + finrank K (supportedTests G) = 6`
    (so `dim T_G = 2 ⇒ finrank Q = 4`, and `dim T_G = 1 ⇒ finrank Q = 5`). -/
theorem seven_plane_actual_ext_extraction [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
    let J : Set I := Gᶜ
    ∃ (α : I → (Fin 3 → K)) (y₀ : Fin 3 → K),
      (∀ j ∈ J, α j ⬝ᵥ y₀ = 1) ∧
      finrank K (sevenPlaneMapB alg J).range = 9 ∧
      ∃ Q : Submodule K (J → K),
        Q ≤ (sevenPlaneExtMapE alg α J).ker ∧
        finrank K Q + finrank K (alg.toCoefficients.supportedTests G) = 6 := by
  classical
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := Gᶜ
  have horth : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  have hne : coordinateOrthogonal F ≠ ⊥ := by
    intro hz; rw [hz, finrank_bot] at horth; omega
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hα_raw_ne : ∀ j : J, x₀ ᵥ* alg.U j.1 ≠ 0 := by
    intro j hz
    apply j.2
    change (alg.U j.1).transpose ∈ matricesInto (S := Fin 3) F
    rw [transpose_mem_matricesInto_iff_mulVec_w58]
    intro v hv
    obtain ⟨y, rfl⟩ := hv
    have hdot : (alg.U j.1 *ᵥ y) ⬝ᵥ x₀ = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec_eq_vecMul_dotProduct_w58, hz, zero_dotProduct]
    have hmem_orth : alg.U j.1 *ᵥ y ∈ coordinateOrthogonal (coordinateOrthogonal F) := by
      intro w hw
      have hspan : coordinateOrthogonal F = Submodule.span K {x₀} :=
        eq_span_singleton_of_mem_of_finrank_eq_one horth hx₀_mem hx₀_ne
      rw [hspan] at hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change (c • x₀) ⬝ᵥ (alg.U j.1 *ᵥ y) = 0
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm x₀, hdot, mul_zero]
    have hdouble : coordinateOrthogonal (coordinateOrthogonal F) = F := by
      have hle : F ≤ coordinateOrthogonal (coordinateOrthogonal F) := fun v hv w hw => by
        change w ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hw v hv
      exact (Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_coordinateOrthogonal, finrank_coordinateOrthogonal, Fintype.card_fin, hF])).symm
    rw [hdouble] at hmem_orth
    exact hmem_orth
  let evalForm : J → (Fin 3 → K) →ₗ[K] K := fun j => {
    toFun := fun y => (x₀ ᵥ* alg.U j.1) ⬝ᵥ y
    map_add' := fun y₁ y₂ => dotProduct_add _ y₁ y₂
    map_smul' := fun r y => dotProduct_smul r _ y }
  have hex : ∀ j : J, ∃ y ∈ (⊤ : Submodule K (Fin 3 → K)), evalForm j y ≠ 0 := by
    intro j
    obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (x₀ ᵥ* alg.U j.1) (hα_raw_ne j)
    exact ⟨y, Submodule.mem_top, by
      change (x₀ ᵥ* alg.U j.1) ⬝ᵥ y ≠ 0; rw [dotProduct_comm, hy]; exact one_ne_zero⟩
  obtain ⟨y₀, _, hy₀_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K (Fin 3 → K)) evalForm hex
  let α : I → (Fin 3 → K) := fun i =>
    if hi : i ∈ J then (((x₀ ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U i) else 0
  have hy₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1 := by
    intro j hj
    have hnz : (x₀ ᵥ* alg.U j) ⬝ᵥ y₀ ≠ 0 := hy₀_nz ⟨j, hj⟩
    have hαj : α j = (((x₀ ᵥ* alg.U j) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U j) := by simp [α, hj]
    rw [hαj, smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ hnz
  have hB9 : finrank K (sevenPlaneMapB alg J).range = 9 :=
    alg.seven_plane_mapB_range_eq_nine F hF
  obtain ⟨hCold6, hT_le_Cold⟩ := alg.seven_plane_old_output_subspace_le F x₀ hx₀_ne hx₀_mem
  let qMap : oldOutSubspace x₀ →ₗ[K] (J → K) := {
    toFun := fun C j => ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) * trace (alg.W j.1 * C.1)
    map_add' := fun C₁ C₂ => by
      ext j; simp [trace_add, mul_add]
    map_smul' := fun r C => by
      ext j; simp [trace_smul, smul_eq_mul]; ring }
  let Q : Submodule K (J → K) := qMap.range
  have hQ_le : Q ≤ (sevenPlaneExtMapE alg α J).ker := by
    rintro _ ⟨C, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    ext r c
    change ((sevenPlaneExtMapE alg α J (qMap C)) y) r c = 0
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.single c r (1 : K)
    have hBtr : ∀ M : Matrix (Fin 3) (Fin 3) K, trace (M * B) = M r c := by
      intro M
      fin_cases r <;> fin_cases c <;>
        simp [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
          Fin.sum_univ_three]
    rw [← hBtr ((sevenPlaneExtMapE alg α J (qMap C)) y)]
    have he := alg.exact_formula (vecMulVec y x₀) B
    change B * vecMulVec y x₀ = ∑ i : I,
      (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) • alg.W i at he
    have htr := congrArg (fun M => trace (M * C.1)) he
    rw [matrix_mul_vecMulVec_w58, vecMulVec_mul_matrix_w58, trace_vecMulVec_w58] at htr
    have hCx₀ : x₀ ᵥ* C.1 = 0 := C.2
    rw [hCx₀, dotProduct_zero, Finset.sum_mul, trace_sum] at htr
    have hsum_zero : ∑ i : I, (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) *
        trace (alg.W i * C.1) = 0 := by
      simpa [Matrix.smul_mul, trace_smul, smul_eq_mul] using htr.symm
    have hsplit : ∑ i : I, (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) *
        trace (alg.W i * C.1) =
        ∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B)) *
          trace (alg.W j.1 * C.1) := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ J)) (by intro i; simp)
        (fun i => (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) * trace (alg.W i * C.1))]
      have hG0 : ∀ i ∈ G, (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) *
          trace (alg.W i * C.1) = 0 := by
        intro i hiG
        have hx₀Ui : x₀ ᵥ* alg.U i = 0 :=
          vecMul_eq_zero_of_mem_matricesInto_orthogonal_w58 hx₀_mem hiG
        have htr0 : trace (alg.U i * vecMulVec y x₀) = 0 := by
          rw [trace_mul_vecMulVec_w58, dotProduct_mulVec_eq_vecMul_dotProduct_w58,
            hx₀Ui, zero_dotProduct]
        simp [htr0]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ J)]
      have hrest : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ J),
          (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) * trace (alg.W i * C.1) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact hG0 i (not_not.mp (Finset.mem_filter.mp hi).2)
      rw [hrest, add_zero]
    rw [hsplit] at hsum_zero
    have hEeq : trace ((sevenPlaneExtMapE alg α J (qMap C)) y * B) =
        ∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B)) *
          trace (alg.W j.1 * C.1) := by
      simp only [sevenPlaneExtMapE, Fintype.linearCombination_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, Finset.sum_mul, trace_sum]
      refine Finset.sum_congr (by ext x; simp) (fun j _ => ?_)
      change trace ((qMap C j • ((α j.1 ⬝ᵥ y) • alg.V j.1)) * B) = _
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, qMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hnz : (x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀ ≠ 0 := hy₀_nz j
      have hα_dot : α j.1 ⬝ᵥ y = (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) * ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y) := by
        have hαj : α j.1 = (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U j.1) := by simp [α, j.2]
        rw [hαj, smul_dotProduct, smul_eq_mul]
      have hU_tr : trace (alg.U j.1 * vecMulVec y x₀) = (x₀ ᵥ* alg.U j.1) ⬝ᵥ y := by
        rw [trace_mul_vecMulVec_w58, dotProduct_mulVec_eq_vecMul_dotProduct_w58]
      rw [hα_dot, hU_tr]
      calc
        ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀ * trace (alg.W j.1 * C.1)) *
            ((((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹ * ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y)) * trace (alg.V j.1 * B)) =
          (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) * ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) *
            (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1)) := by ring
        _ = 1 * (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1)) := by
            rw [mul_inv_cancel₀ hnz]
        _ = ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1) := one_mul _
    rw [hEeq]
    exact hsum_zero
  have hker_eq : qMap.ker.map (oldOutSubspace x₀).subtype = alg.toCoefficients.supportedTests G := by
    ext C
    constructor
    · rintro ⟨⟨C, hC_old⟩, hkerC, rfl⟩
      rw [Coefficients.mem_supportedTests]
      intro j hjG
      have hj_eq : qMap ⟨C, hC_old⟩ ⟨j, hjG⟩ = 0 := congrFun (LinearMap.mem_ker.mp hkerC) ⟨j, hjG⟩
      change ((x₀ ᵥ* alg.U j) ⬝ᵥ y₀) * trace (alg.W j * C) = 0 at hj_eq
      exact (mul_eq_zero.mp hj_eq).resolve_left (hy₀_nz ⟨j, hjG⟩)
    · intro hC
      refine ⟨⟨C, hT_le_Cold hC⟩, ?_, rfl⟩
      change qMap ⟨C, hT_le_Cold hC⟩ = 0
      ext j
      have hj0 : trace (alg.W j.1 * C) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hC j.1 j.2
      simp [qMap, hj0]
  have hdim_q := qMap.finrank_range_add_finrank_ker
  have hker_dim : finrank K qMap.ker = finrank K (alg.toCoefficients.supportedTests G) := by
    rw [← hker_eq, Submodule.finrank_map_subtype_eq]
  rw [hCold6, hker_dim] at hdim_q
  exact ⟨α, y₀, hy₀, hB9, Q, hQ_le, hdim_q⟩

/-- Over `[Infinite K]`, on a `7`-label plane (`|G| = 7`, `|J| = 14`), if `dim (supportedTests G) = 1`,
    then `seven_plane_actual_ext_extraction` automatically forces `finrank Q = 5 = finrank ker B_J`,
    so **`Q = ker E = ker B_J`** (`rk(E) = 9` and `ker B_J` is `D_y`-invariant)! -/
theorem seven_plane_dim_one_ext_ker_eq_B_ker [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (hG7 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 7)
    (hT1 : finrank K (alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) = 1) :
    let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
    let J : Set I := Gᶜ
    ∃ (α : I → (Fin 3 → K)) (y₀ : Fin 3 → K),
      (∀ j ∈ J, α j ⬝ᵥ y₀ = 1) ∧
      finrank K (sevenPlaneMapB alg J).ker = 5 ∧
      (sevenPlaneExtMapE alg α J).ker = (sevenPlaneMapB alg J).ker ∧
      (∀ y : Fin 3 → K, ∀ s ∈ (sevenPlaneMapB alg J).ker,
        sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ (sevenPlaneMapB alg J).ker) := by
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := Gᶜ
  obtain ⟨α, y₀, hy₀, hB9, Q, hQ_le, hsumQ⟩ := alg.seven_plane_actual_ext_extraction F hF
  have hQ5 : finrank K Q = 5 := by change finrank K Q + finrank K _ = 6 at hsumQ; rw [hT1] at hsumQ; omega
  have hJcard_set : J.ncard = 14 := by
    have hs : G.ncard + J.ncard = Fintype.card I := by simpa [G, J] using Set.ncard_add_ncard_compl G
    rw [hG7, hl] at hs; omega
  have hJcard : Fintype.card J = 14 := by rw [Set.fintypeCard_eq_ncard, hJcard_set]
  have hdimB := (sevenPlaneMapB alg J).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, hJcard, hB9] at hdimB
  have hKB5 : finrank K (sevenPlaneMapB alg J).ker = 5 := by omega
  have hker_le : (sevenPlaneExtMapE alg α J).ker ≤ (sevenPlaneMapB alg J).ker :=
    seven_plane_ext_kernel_le_B_kernel alg α J y₀ hy₀
  have hQ_le_B : Q ≤ (sevenPlaneMapB alg J).ker := hQ_le.trans hker_le
  have hmono : 5 ≤ finrank K (sevenPlaneExtMapE alg α J).ker := by
    rw [← hQ5]; exact Submodule.finrank_mono hQ_le
  have hmono2 : finrank K (sevenPlaneExtMapE alg α J).ker ≤ 5 := by
    rw [← hKB5]; exact Submodule.finrank_mono hker_le
  have hker_eq : (sevenPlaneExtMapE alg α J).ker = (sevenPlaneMapB alg J).ker :=
    Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
  have hinv : ∀ y : Fin 3 → K, ∀ s ∈ (sevenPlaneMapB alg J).ker,
      sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ (sevenPlaneMapB alg J).ker := by
    intro y s hs
    rw [← hker_eq] at hs
    exact (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J s).mp hs y
  exact ⟨α, y₀, hy₀, hKB5, hker_eq, hinv⟩

/-- Bundles `LowVisibleFullSplit` + `ThreeTermTestBothSides` for any `8`-label column plane
    over `[IsAlgClosed K]`. -/
theorem eight_plane_regular_pair_and_six_visible_atoms [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    finrank K (alg.toCoefficients.supportedTests G) = 2 ∧
      6 ≤ (alg.visibleTestLabels G).ncard ∧ (alg.visibleTestLabels G).ncard ≤ 8 ∧
      (∃ A ∈ alg.toCoefficients.supportedTests G,
        ∃ B ∈ alg.toCoefficients.supportedTests G,
          A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] ∧
          alg.toCoefficients.supportedTests G = Submodule.span K {A, B}) ∧
      ((alg.visibleTestLabels G).ncard ≤ 6 →
        ∃ A B : Matrix (Fin 3) (Fin 3) K,
          A ∈ alg.toCoefficients.supportedTests G ∧ B ∈ alg.toCoefficients.supportedTests G ∧
          A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] ∧
          alg.ThreeTermPhysicalAtom A ∧ alg.ThreeTermPhysicalAtom B ∧
          {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 ∧
          {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 ∧
          Disjoint {i | alg.toCoefficients.gamma A i ≠ 0} {i | alg.toCoefficients.gamma B i ≠ 0} ∧
          (G \ alg.visibleTestLabels G).ncard = 2) := by
  have hd2 := alg.eight_plane_supported_tests_dimension_two hl F hF G hcard hG
  have hp6 : 6 ≤ (alg.visibleTestLabels G).ncard :=
    alg.visibleTestLabels_card_ge_six_of_dim_ge_two hl G (by omega)
  have hp8 : (alg.visibleTestLabels G).ncard ≤ 8 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset G) (Set.toFinite G)).trans (by omega)
  have hpair := alg.eight_plane_supported_tests_equal_rank_one_span hl F hF G hcard hG
  refine ⟨hd2, hp6, hp8, hpair, ?_⟩
  intro hvis6
  obtain ⟨A, B, hA, hB, hrA, hrB, hli, _, hVA, hVB, hcA, hcB, hdis, _, hhid, _⟩ :=
    alg.eight_plane_six_visible_two_physical_atoms hl F hF G hcard hG hvis6
  exact ⟨A, B, hA, hB, hrA, hrB, hli, hVA, hVB, hcA, hcB, hdis, hhid⟩

/-- Discharges `W57`'s `hcap7` (`{i | (alg.U i)ᵀ ∈ matricesInto F}.ncard ≤ 7`) over `[IsAlgClosed K]`
    from `≤ 8` (`double_plane_exclusion.md`) plus the three `8`-plane subcase exclusions
    (`p = 8`, `p = 7`, and `p = 6` on the machine-extracted `3 + 3` `ThreeTermPhysicalAtom` + `2`-hidden split). -/
theorem seven_plane_column_capacity_le_seven_of_subcases [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (hcap8 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 8)
    (hp8_excl : ∀ G : Set I, G.ncard = 8 →
      (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) →
      (alg.visibleTestLabels G).ncard = 8 → False)
    (hp7_excl : ∀ G : Set I, G.ncard = 8 →
      (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) →
      (alg.visibleTestLabels G).ncard = 7 → False)
    (hp6_excl : ∀ G : Set I, G.ncard = 8 →
      (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) →
      (alg.visibleTestLabels G).ncard = 6 →
      (∃ A B : Matrix (Fin 3) (Fin 3) K,
        A ∈ alg.toCoefficients.supportedTests G ∧ B ∈ alg.toCoefficients.supportedTests G ∧
        A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] ∧
        alg.ThreeTermPhysicalAtom A ∧ alg.ThreeTermPhysicalAtom B ∧
        {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 ∧
        {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 ∧
        Disjoint {i | alg.toCoefficients.gamma A i ≠ 0} {i | alg.toCoefficients.gamma B i ≠ 0} ∧
        (G \ alg.visibleTestLabels G).ncard = 2) → False) :
    {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 := by
  by_contra! hgt
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  change G.ncard ≤ 8 at hcap8
  change 7 < G.ncard at hgt
  have h8 : G.ncard = 8 := by omega
  have hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F := fun _ hi => hi
  obtain ⟨_, hp6, hp8, _, h6split⟩ :=
    alg.eight_plane_regular_pair_and_six_visible_atoms hl F hF G h8 hG
  have hcases : (alg.visibleTestLabels G).ncard = 6 ∨
      (alg.visibleTestLabels G).ncard = 7 ∨ (alg.visibleTestLabels G).ncard = 8 := by omega
  rcases hcases with hv6 | hv7 | hv8
  · exact hp6_excl G h8 hG hv6 (h6split (by omega))
  · exact hp7_excl G h8 hG hv7
  · exact hp8_excl G h8 hG hv8
end InfiniteAndClosedFieldExtraction
end MMRank.ExactAlgorithm
