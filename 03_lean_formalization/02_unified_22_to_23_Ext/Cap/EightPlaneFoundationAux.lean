import Cap.LowVisibleFullSplit
import Cap.ThreeTermTestBothSides
import Cap.PlaneEightVisibleSixFull
import Cap.PhysicalLineCapacity21
import MMRank.TwoByTwoLengthBound
import MMRank.ConductorLengthBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

section CrossSubspaceAndUpstreamW64

universe u v

/-- The `5`-D physical row-column cross `{M | ∃ f g, M = vecMulVec z₁ f + vecMulVec g x₀}`. -/
def crossSubspaceEp {K : Type*} [Field K] (x₀ z₁ : Fin 3 → K) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∃ f g : Fin 3 → K, M = vecMulVec z₁ f + vecMulVec g x₀}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f₁, g₁, rfl⟩ ⟨f₂, g₂, rfl⟩
    exact ⟨f₁ + f₂, g₁ + g₂, by ext r c; simp [vecMulVec]; ring⟩
  smul_mem' := by
    rintro r _ ⟨f, g, rfl⟩
    exact ⟨r • f, r • g, by ext a b; simp [vecMulVec]; ring⟩

/-- Explicit upstream `W64` physical capacity bounds (`W64CrossEight` + `D4PhysicalCapacityReal`
    non-cyclic cross capacity `≤ 7` and `W64PlaneCapThm595AndEightNineClose` plane capacity `≤ 8`),
    instantiated directly from `D4PhysicalCapacityReal` in `PhysicalPlaneCapacitySevenW64Splice.lean`. -/
class UpstreamW64Capacities (K : Type u) [Field K] (I : Type v) [Fintype I] : Prop where
  cross_le_seven :
    ∀ (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (x₀ z₁ : Fin 3 → K), x₀ ≠ 0 → z₁ ≠ 0 →
        {i : I | alg.W i ∈ crossSubspaceEp x₀ z₁}.ncard ≤ 7
  plane_le_eight :
    [Infinite K] →
    ∀ (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (F : Submodule K (Fin 3 → K)), finrank K F = 2 →
        {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 8
  sub_one_length_ge_twenty_one :
    ∀ (i₀ : I) [Fintype {i : I // i ≠ i₀}]
      (_alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) {i : I // i ≠ i₀}),
      21 ≤ Fintype.card {i : I // i ≠ i₀}

theorem cross_subspace_capacity_le_seven_ep
    {K : Type u} {I : Type v} [Field K] [Fintype I] [UpstreamW64Capacities K I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (x₀ z₁ : Fin 3 → K) (hx₀ : x₀ ≠ 0) (hz₁ : z₁ ≠ 0) :
    {i : I | alg.W i ∈ crossSubspaceEp x₀ z₁}.ncard ≤ 7 :=
  UpstreamW64Capacities.cross_le_seven alg hl x₀ z₁ hx₀ hz₁

theorem plane_card_le_eight_ep
    {K : Type u} {I : Type v} [Field K] [Infinite K] [Fintype I] [UpstreamW64Capacities K I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 8 :=
  UpstreamW64Capacities.plane_le_eight alg hl F hF

end CrossSubspaceAndUpstreamW64

section PlaneTestAndOldOutput

variable {K I : Type*} [Field K] [Fintype I]

/-- The actual second-factor linear combination map on a complement label set `J`. -/
noncomputable def sevenPlaneMapBEp
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (J : Set I) :
    (J → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
  Fintype.linearCombination K (fun j : J => alg.V j.1)

private lemma dotProduct_mulVec_eq_vecMul_dotProduct_epaux {P Q : Type*} [Fintype P] [Fintype Q]
    (x₀ : P → K) (M : Matrix P Q K) (y : Q → K) :
    x₀ ⬝ᵥ (M *ᵥ y) = (x₀ ᵥ* M) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => ?_))
  ring

private lemma trace_mul_vecMulVec_epaux {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q K) (y : Q → K) (x₀ : P → K) :
    trace (M * vecMulVec y x₀) = x₀ ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

private lemma matrix_mul_vecMulVec_epaux {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S]
    (B : Matrix S Q K) (y : Q → K) (x₀ : P → K) :
    B * vecMulVec y x₀ = vecMulVec (B *ᵥ y) x₀ := by
  ext s p
  simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma vecMulVec_mul_matrix_epaux {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S]
    (b : S → K) (x₀ : P → K) (C : Matrix P Q K) :
    vecMulVec b x₀ * C = vecMulVec b (x₀ ᵥ* C) := by
  ext s q
  simp [Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private lemma trace_vecMulVec_epaux {S : Type*} [Fintype S] (a b : S → K) :
    trace (vecMulVec a b) = a ⬝ᵥ b := by
  simp [Matrix.trace, vecMulVec, dotProduct]

private lemma transpose_mem_matricesInto_iff_mulVec_epaux {P Q : Type*} [Fintype P] [Fintype Q]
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

private lemma vecMul_eq_zero_of_mem_matricesInto_orthogonal_epaux
    {F : Submodule K (Fin 3 → K)} {x₀ : Fin 3 → K}
    (hx₀ : x₀ ∈ coordinateOrthogonal F)
    {M : Matrix (Fin 3) (Fin 3) K} (hM : M.transpose ∈ matricesInto (S := Fin 3) F) :
    x₀ ᵥ* M = 0 := by
  have hmul : M.mulVecLin.range ≤ F :=
    (transpose_mem_matricesInto_iff_mulVec_epaux F M).mp hM
  ext j
  have hmem : M *ᵥ Pi.single j (1 : K) ∈ F := hmul ⟨Pi.single j 1, rfl⟩
  have hdot : (M *ᵥ Pi.single j (1 : K)) ⬝ᵥ x₀ = 0 := hx₀ _ hmem
  rw [dotProduct_comm, dotProduct_mulVec_eq_vecMul_dotProduct_epaux, dotProduct_single, mul_one] at hdot
  exact hdot

/-- Over **every** `[Field K]`, any `8`-label physical column plane at length `21` has
    supported test dimension exactly `2`. -/
theorem plane_supportedTests_dim_eq_two_of_card_eq_eight_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    finrank K (alg.toCoefficients.supportedTests G) = 2 :=
  alg.eight_plane_supported_tests_dimension_two hl F hF G hcard hG

/-- Over **every** `[Field K]` at length `21`, any label set `G` with `2 ≤ dim (supportedTests G)`
    has at least `6` actually visible labels (`6 ≤ |visibleTestLabels G|`). -/
theorem visibleTestLabels_card_ge_six_of_dim_ge_two_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G)) :
    6 ≤ (alg.visibleTestLabels G).ncard := by
  by_contra! hlt
  have hvis6 : (alg.visibleTestLabels G).ncard ≤ 6 := by omega
  have hsat := (alg.six_visible_two_tests_saturation hl G hT hvis6).1
  omega

/-- For **every** `[Field K]` and **any** 2-D column plane `F` with `G := {i | (U i)ᵀ ∈ matricesInto F}`,
    the exterior second-factor map `sevenPlaneMapBEp alg Gᶜ` has full rank `9`. -/
theorem seven_plane_mapB_range_eq_nine_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
    finrank K (sevenPlaneMapBEp alg Gᶜ).range = 9 := by
  classical
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := Gᶜ
  let R := (sevenPlaneMapBEp alg J).range
  have horth : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  have hne : coordinateOrthogonal F ≠ ⊥ := by
    intro hz; rw [hz, finrank_bot] at horth; omega
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hx₀U : ∀ i ∈ G, x₀ ᵥ* alg.U i = 0 := fun i hi =>
    vecMul_eq_zero_of_mem_matricesInto_orthogonal_epaux hx₀_mem hi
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
        simp [sevenPlaneMapBEp, Fintype.linearCombination_apply]⟩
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
          rw [trace_mul_vecMulVec_epaux, dotProduct_mulVec_eq_vecMul_dotProduct_epaux, hx₀U i hiG,
            zero_dotProduct]
        simp [htr]
      · have hiJ : i ∈ J := hiG
        simp [hBJ i hiJ]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx₀_ne
    apply hBne
    ext r c
    have hBy := congrFun (congrFun (hB_zero (Pi.single c 1)) r) k
    rw [matrix_mul_vecMulVec_epaux] at hBy
    change (B *ᵥ Pi.single c 1) r * x₀ k = 0 at hBy
    have hBc : (B *ᵥ Pi.single c 1) r = 0 := (mul_eq_zero.mp hBy).resolve_right hk
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hBc
  dsimp only
  change finrank K R = 9
  rw [hRtop, finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one]

/-- The `6`-dimensional "old output" subspace `{C : Matrix (Fin 3) (Fin 3) K | x₀ ᵥ* C = 0}`
    orthogonal to the physical plane normal `x₀`. -/
def oldOutSubspaceEp (x₀ : Fin 3 → K) : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {C | x₀ ᵥ* C = 0}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, Matrix.vecMul_add] at ha hb ⊢; rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' r a ha := by simp only [Set.mem_ofPred_eq, Matrix.vecMul_smul] at ha ⊢; rw [ha, smul_zero]

/-- Over **every** `[Field K]`, `oldOutSubspaceEp x₀` has `finrank = 6` whenever `x₀ ≠ 0`, and
    contains `alg.toCoefficients.supportedTests {i | (alg.U i)ᵀ ∈ matricesInto F}`
    when `x₀ ∈ coordinateOrthogonal F`. -/
theorem seven_plane_old_output_subspace_le_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K))
    (x₀ : Fin 3 → K) (hx₀_ne : x₀ ≠ 0) (hx₀_mem : x₀ ∈ coordinateOrthogonal F) :
    finrank K (oldOutSubspaceEp x₀) = 6 ∧
      alg.toCoefficients.supportedTests {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} ≤
        oldOutSubspaceEp x₀ := by
  let rowMul : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) := {
    toFun := fun C => x₀ ᵥ* C
    map_add' := fun C₁ C₂ => by ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r C => by ext j; simp [Matrix.vecMul, dotProduct, mul_left_comm, Finset.mul_sum] }
  have hker : rowMul.ker = oldOutSubspaceEp x₀ := by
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
    vecMul_eq_zero_of_mem_matricesInto_orthogonal_epaux hx₀_mem hi
  have hzero_vec : ∀ yv : Fin 3 → K, (1 *ᵥ yv) ⬝ᵥ (x₀ ᵥ* C) = 0 := by
    intro yv
    have he := alg.exact_formula (vecMulVec yv x₀) (1 : Matrix (Fin 3) (Fin 3) K)
    change (1 : Matrix (Fin 3) (Fin 3) K) * vecMulVec yv x₀ = ∑ i : I,
      (trace (alg.U i * vecMulVec yv x₀) * trace (alg.V i * 1)) • alg.W i at he
    have htr := congrArg (fun M => trace (M * C)) he
    rw [matrix_mul_vecMulVec_epaux, vecMulVec_mul_matrix_epaux, trace_vecMulVec_epaux] at htr
    rw [htr, Finset.sum_mul, trace_sum]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]
    by_cases hiG : i ∈ G
    · have htr0 : trace (alg.U i * vecMulVec yv x₀) = 0 := by
        rw [trace_mul_vecMulVec_epaux, dotProduct_mulVec_eq_vecMul_dotProduct_epaux,
          hx₀U i hiG, zero_dotProduct]
      simp [htr0]
    · have hWC : trace (alg.W i * C) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hC i hiG
      simp [hWC]
  ext s
  have hs := hzero_vec (Pi.single s 1)
  rw [Matrix.one_mulVec, single_dotProduct, one_mul] at hs
  exact hs

/-- Bundles `LowVisibleFullSplit` + `ThreeTermTestBothSides` for any `8`-label column plane
    over `[IsAlgClosed K]`. -/
theorem eight_plane_regular_pair_and_six_visible_atoms_ep [IsAlgClosed K]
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
    alg.visibleTestLabels_card_ge_six_of_dim_ge_two_ep hl G (by omega)
  have hp8 : (alg.visibleTestLabels G).ncard ≤ 8 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset G) (Set.toFinite G)).trans (by omega)
  have hpair := alg.eight_plane_supported_tests_equal_rank_one_span hl F hF G hcard hG
  refine ⟨hd2, hp6, hp8, hpair, ?_⟩
  intro hvis6
  obtain ⟨A, B, hA, hB, hrA, hrB, hli, _, hVA, hVB, hcA, hcB, hdis, _, hhid, _⟩ :=
    alg.eight_plane_six_visible_two_physical_atoms hl F hF G hcard hG hvis6
  exact ⟨A, B, hA, hB, hrA, hrB, hli, hVA, hVB, hcA, hcB, hdis, hhid⟩

/-- Proves `{i | (alg.U i)ᵀ ∈ matricesInto F}.ncard ≤ 7` over `[IsAlgClosed K]`
    from `≤ 8` plus the three `8`-plane subcase exclusions (`p = 8`, `p = 7`, and `p = 6`). -/
theorem seven_plane_column_capacity_le_seven_of_subcases_ep [IsAlgClosed K]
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
    alg.eight_plane_regular_pair_and_six_visible_atoms_ep hl F hF G h8 hG
  have hcases : (alg.visibleTestLabels G).ncard = 6 ∨
      (alg.visibleTestLabels G).ncard = 7 ∨ (alg.visibleTestLabels G).ncard = 8 := by omega
  rcases hcases with hv6 | hv7 | hv8
  · exact hp6_excl G h8 hG hv6 (h6split (by omega))
  · exact hp7_excl G h8 hG hv7
  · exact hp8_excl G h8 hG hv8

end PlaneTestAndOldOutput

section AdjacentPlanesAndSevenPureAux

universe uK
variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private lemma finrank_iSup_le_sum_finrank_epaux
    {V T : Type*} [AddCommGroup V] [Module K V] [Fintype T]
    (Q_g : T → Submodule K V) [∀ t : T, Module.Finite K (Q_g t)] :
    finrank K ↥(⨆ t : T, Q_g t) ≤ ∑ t : T, finrank K (Q_g t) := by
  let sSum : (∀ t : T, Q_g t) →ₗ[K] V := {
    toFun := fun y => ∑ t : T, (y t : V)
    map_add' := fun y₁ y₂ => by simp [Finset.sum_add_distrib]
    map_smul' := fun r y => by simp [Finset.smul_sum] }
  have hrng : (⨆ t : T, Q_g t) ≤ sSum.range := by
    apply iSup_le
    intro t v hv
    refine ⟨fun s => if hs : s = t then ⟨v, hs ▸ hv⟩ else 0, ?_⟩
    simp only [sSum, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst; simp [hst]
    · intro hm; exact False.elim (hm (Finset.mem_univ t))
  have h1 := (Submodule.finrank_mono hrng).trans (LinearMap.finrank_range_le sSum)
  rwa [Module.finrank_pi_fintype] at h1

theorem adjacent_planes_eight_excluded_ep
    {G_idx Q_out : Type*} [Fintype G_idx]
    [AddCommGroup Q_out] [Module K Q_out] [Module.Finite K Q_out]
    (hQ4 : finrank K Q_out = 4)
    (P_out : Submodule K Q_out) (hP2 : finrank K P_out = 2)
    (Q_g : G_idx → Submodule K Q_out) (proj : ∀ g : G_idx, Q_out →ₗ[K] Q_g g)
    (hproj_sum : ∀ q : Q_out, (∑ g : G_idx, (proj g q : Q_out)) = q)
    (hproj_self : ∀ (g : G_idx) (y : Q_g g), proj g y.1 = y)
    (hproj_orth : ∀ (g h : G_idx), g ≠ h → ∀ (y : Q_g h), proj g y.1 = 0)
    (r : G_idx → ℕ) (hr_sum : (∑ g : G_idx, r g) ≤ 9)
    (hP_nonvanish : ∀ g, P_out.map (proj g) ≠ ⊥ → r g = 3 ∧ finrank K (Q_g g) = 1)
    (hP_vanish_r : ∀ g, P_out.map (proj g) = ⊥ → 0 < finrank K (Q_g g) → 1 ≤ r g)
    (g_set : G_idx → Set I)
    (hdisj : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (g_set g₁) (g_set g₂))
    (hsize : ∀ g, (g_set g).ncard = r g + finrank K (Q_g g))
    (C_cross : Set I) (hcross7 : C_cross.ncard ≤ 7)
    (hcross_mem : ∀ S : Finset G_idx,
      (P_out ≤ ⨆ g ∈ S, Q_g g) → ∀ g ∈ S, g_set g ⊆ C_cross) :
    False := by
  classical
  let d : G_idx → ℕ := fun g => finrank K (Q_g g)
  let splitQ : Q_out →ₗ[K] (∀ g : G_idx, Q_g g) := LinearMap.pi proj
  have hsplit_bij : Function.Bijective splitQ := by
    constructor
    · intro q₁ q₂ heq
      have h1 : ∀ g, proj g q₁ = proj g q₂ := fun g => congrFun heq g
      rw [← hproj_sum q₁, ← hproj_sum q₂]
      exact Finset.sum_congr rfl (fun g _ => congrArg Subtype.val (h1 g))
    · intro y
      refine ⟨∑ h : G_idx, (y h : Q_out), ?_⟩
      ext g
      simp only [splitQ, LinearMap.pi_apply, map_sum]
      rw [Finset.sum_eq_single g]
      · exact congrArg Subtype.val (hproj_self g (y g))
      · intro h _ hne; rw [hproj_orth g h hne.symm (y h)]
      · intro hm; exact False.elim (hm (Finset.mem_univ g))
  have hd_sum : (∑ g : G_idx, d g) = 4 := by
    have heq := (LinearEquiv.ofBijective splitQ hsplit_bij).finrank_eq
    rw [Module.finrank_pi_fintype, hQ4] at heq
    exact heq.symm
  let P_act := Finset.univ.filter (fun g : G_idx => P_out.map (proj g) ≠ ⊥)
  have hP_le : P_out ≤ ⨆ g : P_act, Q_g g.1 := by
    intro p hp
    rw [← hproj_sum p]
    apply Submodule.sum_mem
    intro g _
    by_cases hg : g ∈ P_act
    · exact le_iSup (fun x : P_act => Q_g x.1) ⟨g, hg⟩ (proj g p).2
    · have hp0 : P_out.map (proj g) = ⊥ := by
        simpa [P_act] using hg
      have hmem : proj g p ∈ P_out.map (proj g) := ⟨p, hp, rfl⟩
      rw [hp0, Submodule.mem_bot] at hmem
      rw [congrArg Subtype.val hmem]
      exact Submodule.zero_mem _
  have hW_dim : finrank K ↥(⨆ g : P_act, Q_g g.1) ≤ P_act.card := by
    have h1 := finrank_iSup_le_sum_finrank_epaux (fun g : P_act => Q_g g.1)
    have h2 : (∑ g : P_act, d g.1) = P_act.card := by
      have heq1 : (∑ g : P_act, d g.1) = ∑ _g : P_act, 1 :=
        Finset.sum_congr rfl (fun g _ => (hP_nonvanish g.1 (Finset.mem_filter.mp g.2).2).2)
      rw [heq1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe]
    exact h1.trans h2.le
  have hP_ge2 : 2 ≤ P_act.card := by
    have hmono := Submodule.finrank_mono hP_le
    omega
  have hr_Pact : 3 * P_act.card ≤ (∑ g : G_idx, r g) := by
    have h1 := Finset.sum_le_sum_of_subset (f := r) (Finset.subset_univ P_act)
    have h2 : (∑ _g ∈ P_act, 3) ≤ ∑ g ∈ P_act, r g :=
      Finset.sum_le_sum (fun g hg => (hP_nonvanish g (Finset.mem_filter.mp hg).2).1.ge)
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2
    exact h2.trans h1
  have hP_le3 : P_act.card ≤ 3 := by omega
  by_cases hcard3 : P_act.card = 3
  · have hr_eq9 : (∑ g ∈ P_act, r g) = 9 := by
      have h1 : (∑ g ∈ P_act, r g) = ∑ _g ∈ P_act, 3 :=
        Finset.sum_congr rfl (fun g hg => (hP_nonvanish g (Finset.mem_filter.mp hg).2).1)
      rw [h1, Finset.sum_const, smul_eq_mul, hcard3]
    have hsplit_r := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : G_idx => P_out.map (proj g) ≠ ⊥) r).symm
    change (∑ g : G_idx, r g) = (∑ g ∈ P_act, r g) +
      ∑ g ∈ Finset.univ.filter (fun g => ¬ P_out.map (proj g) ≠ ⊥), r g at hsplit_r
    have hr_rest0 : ∀ g ∉ P_act, r g = 0 := by
      intro g hg
      have hmem : g ∈ Finset.univ.filter (fun g => ¬ P_out.map (proj g) ≠ ⊥) := by
        simpa [P_act] using hg
      have hle : r g ≤ ∑ x ∈ Finset.univ.filter (fun g => ¬ P_out.map (proj g) ≠ ⊥), r x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    have hd_rest0 : ∀ g ∉ P_act, d g = 0 := by
      intro g hg
      by_contra hdpos
      have hpv : P_out.map (proj g) = ⊥ := by simpa [P_act] using hg
      have hr1 := hP_vanish_r g hpv (Nat.pos_of_ne_zero hdpos)
      have hr0 := hr_rest0 g hg
      omega
    have hsplit_d := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : G_idx => P_out.map (proj g) ≠ ⊥) d).symm
    have hd_rest_sum : (∑ g ∈ Finset.univ.filter (fun g => ¬ P_out.map (proj g) ≠ ⊥), d g) = 0 := by
      apply Finset.sum_eq_zero; intro g hg
      exact hd_rest0 g (by simpa [P_act] using (Finset.mem_filter.mp hg).2)
    have hd_Pact_sum : (∑ g ∈ P_act, d g) = 3 := by
      have h1 : (∑ g ∈ P_act, d g) = ∑ _g ∈ P_act, 1 :=
        Finset.sum_congr rfl (fun g hg => (hP_nonvanish g (Finset.mem_filter.mp hg).2).2)
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one, hcard3]
    change (∑ g : G_idx, d g) = (∑ g ∈ P_act, d g) + _ at hsplit_d
    rw [hd_sum, hd_Pact_sum, hd_rest_sum, add_zero] at hsplit_d
    omega
  · have hcard2 : P_act.card = 2 := by omega
    have hP_le_bi : P_out ≤ ⨆ g ∈ P_act, Q_g g :=
      hP_le.trans (iSup_le (fun g => le_biSup Q_g g.2))
    have hsub_cross : (⋃ g ∈ P_act, g_set g) ⊆ C_cross := by
      rintro i hi
      simp only [Set.mem_iUnion, exists_prop] at hi
      obtain ⟨g, hg, hig⟩ := hi
      exact hcross_mem P_act hP_le_bi g hg hig
    have hsum_ncard : (⋃ g ∈ P_act, g_set g).ncard = ∑ g ∈ P_act, (g_set g).ncard := by
      have hgen : ∀ S : Finset G_idx, (⋃ g ∈ S, g_set g).ncard = ∑ g ∈ S, (g_set g).ncard := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
            rw [Finset.sum_insert has]
            have huni : (⋃ g ∈ insert a s, g_set g) = g_set a ∪ (⋃ g ∈ s, g_set g) := by
              ext x; simp
            have hdisj_a : Disjoint (g_set a) (⋃ g ∈ s, g_set g) := by
              rw [Set.disjoint_iUnion_right]
              intro g
              rw [Set.disjoint_iUnion_right]
              intro hg
              exact hdisj a g (fun heq => has (heq ▸ hg))
            have hfin : (⋃ g ∈ s, g_set g).Finite :=
              s.finite_toSet.biUnion (fun _ _ => Set.toFinite _)
            rw [huni, Set.ncard_union_eq hdisj_a (Set.toFinite _) hfin, ih]
      exact hgen P_act
    have h8 : (⋃ g ∈ P_act, g_set g).ncard = 8 := by
      rw [hsum_ncard]
      have h4 : (∑ g ∈ P_act, (g_set g).ncard) = ∑ _g ∈ P_act, 4 := by
        refine Finset.sum_congr rfl (fun g hg => ?_)
        have ⟨hr3, hd1⟩ := hP_nonvanish g (Finset.mem_filter.mp hg).2
        rw [hsize g, hr3, hd1]
      rw [h4, Finset.sum_const, smul_eq_mul, hcard2]
    have hle7 := Set.ncard_le_ncard hsub_cross (Set.toFinite C_cross)
    omega

theorem eight_plane_seven_pure_row_contradiction_ep
    (z₀ f₀ : Fin 3 → K) (hf₀z₀ : f₀ ⬝ᵥ z₀ = 1)
    (h₀ y₀ : Fin 3 → K) (hh₀ : h₀ ≠ 0) (hh₀y₀ : h₀ ⬝ᵥ y₀ = 1)
    (bStar : Matrix (Fin 3) (Fin 3) K)
    (φ : Fin 2 → Fin 3 → K) (hφ_li : LinearIndependent K φ)
    (hφ_ann : ∀ k : Fin 2, φ k ∈ coordinateHyperplane z₀)
    (B_sub : Fin 2 → Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hB_dim : ∀ k : Fin 2, finrank K (B_sub k) ≤ 2)
    (hW_sub : ∀ k : Fin 2, ∀ w ∈ coordinateHyperplane h₀,
      vecMulVec w (φ k) ∈ B_sub k ⊔ matricesInto (S := Fin 3) (Submodule.span K {f₀}))
    (hfull_sub : ∀ k : Fin 2,
      vecMulVec y₀ (φ k) ∈
        B_sub k ⊔ matricesInto (S := Fin 3) (Submodule.span K {f₀}) ⊔ Submodule.span K {bStar}) :
    False := by
  classical
  let D₀ : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₀})
  let W : Submodule K (Fin 3 → K) := coordinateHyperplane h₀
  let evalH : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) := {
    toFun := fun B => h₀ ᵥ* B
    map_add' := fun B₁ B₂ => by ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r B => by ext j; simp [Matrix.vecMul, dotProduct, mul_left_comm, Finset.mul_sum] }
  have hD₀_eval : ∀ d ∈ D₀, evalH d ∈ Submodule.span K {f₀} := by
    intro d hd
    have hd_row : ∀ j : Fin 3, d j ∈ Submodule.span K {f₀} := fun j =>
      (mem_matricesInto _ _).mp hd ⟨Pi.single j 1, by ext k; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
    choose c hc using fun j => Submodule.mem_span_singleton.mp (hd_row j)
    refine Submodule.mem_span_singleton.mpr ⟨∑ j : Fin 3, h₀ j * c j, ?_⟩
    ext s
    simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hdj : d j s = c j * f₀ s := (congrFun (hc j) s).symm
    rw [hdj, mul_assoc]
  have hW_eval : ∀ (k : Fin 2) (w : Fin 3 → K), w ∈ W → evalH (vecMulVec w (φ k)) = 0 := by
    intro k w hw
    ext s
    have hw0 : h₀ ⬝ᵥ w = 0 := hw
    simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, vecMulVec, Matrix.of_apply,
      dotProduct]
    calc ∑ j : Fin 3, h₀ j * (w j * φ k s)
        = (∑ j : Fin 3, h₀ j * w j) * φ k s := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by change (h₀ ⬝ᵥ w) * φ k s = 0; rw [hw0, zero_mul]
  have hB_eval : ∀ (k : Fin 2) (b : Matrix (Fin 3) (Fin 3) K),
      b ∈ B_sub k → evalH b ∈ Submodule.span K {f₀} := by
    intro k b hb
    have hφ_ne : φ k ≠ 0 := hφ_li.ne_zero k
    let mapW : W →ₗ[K] (Matrix (Fin 3) (Fin 3) K ⧸ D₀) := {
      toFun := fun w => D₀.mkQ (vecMulVec w.1 (φ k))
      map_add' := fun w₁ w₂ => by
        rw [← map_add]; congr 1; ext i j; simp [vecMulVec, add_mul]
      map_smul' := fun r w => by
        rw [← map_smul]; congr 1; ext i j; simp [vecMulVec, mul_assoc] }
    have hmapW_inj : Function.Injective mapW := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨w, hw⟩ hker
      rw [LinearMap.mem_ker] at hker
      change D₀.mkQ (vecMulVec w (φ k)) = 0 at hker
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
      by_contra hne0
      have hw_ne : w ≠ 0 := fun h => hne0 (Subtype.ext h)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
      have hrow : vecMulVec w (φ k) j ∈ Submodule.span K {f₀} :=
        (mem_matricesInto _ _).mp hker ⟨Pi.single j 1, by ext s; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hrow
      have hvec : (vecMulVec w (φ k) j) = w j • φ k := by ext s; simp [vecMulVec]
      rw [hvec] at hc
      have hdot1 : (c • f₀) ⬝ᵥ z₀ = c := by rw [smul_dotProduct, smul_eq_mul, hf₀z₀, mul_one]
      have hdot2 : (w j • φ k) ⬝ᵥ z₀ = 0 := by
        have hz : φ k ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact hφ_ann k
        rw [smul_dotProduct, smul_eq_mul, hz, mul_zero]
      have hc0 : c = 0 := by rw [← hdot1, hc, hdot2]
      rw [hc0, zero_smul] at hc
      exact hφ_ne ((smul_eq_zero.mp hc.symm).resolve_left hj)
    have hW_dim2 : finrank K W = 2 := by
      have hh := finrank_coordinateHyperplane_add_one h₀ hh₀
      change finrank K W + 1 = Fintype.card (Fin 3) at hh
      rw [Fintype.card_fin] at hh; omega
    have hrange_dim : finrank K mapW.range = 2 := by
      rw [LinearMap.finrank_range_of_inj hmapW_inj, hW_dim2]
    have hrange_le : mapW.range ≤ (B_sub k).map D₀.mkQ := by
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      have hmem := hW_sub k w hw
      rw [Submodule.mem_sup] at hmem
      obtain ⟨b', hb', d', hd', hbd⟩ := hmem
      refine ⟨b', hb', ?_⟩
      change D₀.mkQ b' = D₀.mkQ (vecMulVec w (φ k))
      rw [← hbd, map_add]
      simp only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D₀).mpr hd', add_zero]
    have hmap_dim : finrank K ((B_sub k).map D₀.mkQ) ≤ 2 :=
      (Submodule.finrank_map_le D₀.mkQ (B_sub k)).trans (hB_dim k)
    have hrange_eq : mapW.range = (B_sub k).map D₀.mkQ := by
      have hle_dim := Submodule.finrank_mono hrange_le
      exact Submodule.eq_of_le_of_finrank_eq hrange_le (by omega)
    have hb_in : D₀.mkQ b ∈ mapW.range := by
      rw [hrange_eq]; exact ⟨b, hb, rfl⟩
    obtain ⟨⟨w, hw⟩, hw_eq⟩ := hb_in
    have hdiff : b - vecMulVec w (φ k) ∈ D₀ := by
      rw [← Submodule.Quotient.mk_eq_zero D₀]
      change D₀.mkQ (b - vecMulVec w (φ k)) = 0
      rw [map_sub]
      change D₀.mkQ b - mapW ⟨w, hw⟩ = 0
      rw [hw_eq, sub_self]
    have hbeq : b = vecMulVec w (φ k) + (b - vecMulVec w (φ k)) := (add_sub_cancel _ b).symm
    rw [hbeq, map_add, hW_eval k w hw, zero_add]
    exact hD₀_eval _ hdiff
  let L_span : Submodule K (Fin 3 → K) := Submodule.span K ({f₀, evalH bStar} : Set (Fin 3 → K))
  have hφ_in_L : ∀ k : Fin 2, φ k ∈ coordinateHyperplane z₀ ⊓ L_span := by
    intro k
    refine ⟨hφ_ann k, ?_⟩
    have hmem := hfull_sub k
    rw [Submodule.mem_sup] at hmem
    obtain ⟨u, hu, bs, hbs, hub⟩ := hmem
    rw [Submodule.mem_sup] at hu
    obtain ⟨b, hb, d, hd, hbd⟩ := hu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hbs
    have hev : evalH (vecMulVec y₀ (φ k)) = φ k := by
      ext s
      simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, vecMulVec, Matrix.of_apply,
        dotProduct]
      calc ∑ j : Fin 3, h₀ j * (y₀ j * φ k s)
          = (∑ j : Fin 3, h₀ j * y₀ j) * φ k s := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = φ k s := by change (h₀ ⬝ᵥ y₀) * φ k s = φ k s; rw [hh₀y₀, one_mul]
    rw [← hev, ← hub, ← hbd, map_add, map_add, ← hc, map_smul]
    have hf₀_L : f₀ ∈ L_span := Submodule.subset_span (by simp)
    have hbS_L : evalH bStar ∈ L_span := Submodule.subset_span (by simp)
    have hbf : evalH b ∈ L_span :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₀_L)) (hB_eval k b hb)
    have hdf : evalH d ∈ L_span :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₀_L)) (hD₀_eval d hd)
    exact L_span.add_mem (L_span.add_mem hbf hdf) (L_span.smul_mem c hbS_L)
  have hL_dim : finrank K L_span ≤ 2 := by
    have hr : Set.range (![f₀, evalH bStar] : Fin 2 → Fin 3 → K) = {f₀, evalH bStar} := by
      ext v; simp [eq_comm, or_comm]
    change finrank K (Submodule.span K ({f₀, evalH bStar} : Set (Fin 3 → K))) ≤ 2
    rw [← hr]
    exact (finrank_range_le_card (R := K) ![f₀, evalH bStar]).trans (by simp)
  have hnot_le : L_span ≠ ⊥ → ¬ L_span ≤ coordinateHyperplane z₀ := by
    intro _ hle
    have hf_ann : f₀ ∈ coordinateHyperplane z₀ := hle (Submodule.subset_span (by simp))
    change z₀ ⬝ᵥ f₀ = 0 at hf_ann
    rw [dotProduct_comm, hf₀z₀] at hf_ann
    exact one_ne_zero hf_ann
  have hinf_dim : finrank K ↥(coordinateHyperplane z₀ ⊓ L_span) ≤ 1 := by
    have h1 := finrank_coordinateHyperplane_inf z₀ L_span hnot_le
    omega
  have hle_span : Submodule.span K (Set.range φ) ≤ coordinateHyperplane z₀ ⊓ L_span :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hφ_in_L k)
  have h2_le := Submodule.finrank_mono hle_span
  rw [finrank_span_eq_card hφ_li, Fintype.card_fin] at h2_le
  omega

lemma trace_repr_ep {P S : Type*} [Fintype P] [Fintype S]
    (φ : Matrix P S K →ₗ[K] K) :
    ∃ W : Matrix S P K, ∀ C : Matrix P S K, φ C = trace (W * C) := by
  refine ⟨Matrix.of (fun s p => φ (Matrix.single p s 1)), fun C => ?_⟩
  have hC : C = ∑ p : P, ∑ s : S, C p s • Matrix.single p s (1 : K) := by
    ext p₀ s₀; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hs; simp [hs]
      · intro hm; exact False.elim (hm (Finset.mem_univ s₀))
    · intro p _ hp; rw [Finset.sum_eq_zero]; intro s _; simp [hp]
    · intro hm; exact False.elim (hm (Finset.mem_univ p₀))
  conv_lhs => rw [hC]
  conv_rhs => rw [hC]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun s _ => ?_))
  simp [Matrix.trace_mul_single, Matrix.of_apply]

lemma extend_vec_outside_span_ep (S : Submodule K (Fin 3 → K)) (hS : finrank K S ≤ 2) :
    ∃ e : Fin 3 → K, e ∉ S := by
  by_contra! hall
  have hle : (⊤ : Submodule K (Fin 3 → K)) ≤ S := fun v _ => by
    rw [show v = ∑ i : Fin 3, v i • Pi.single i (1 : K) from by ext j; simp [Finset.sum_apply, Pi.single_apply]]
    exact S.sum_mem (fun i _ => S.smul_mem (v i) (hall (Pi.single i 1)))
  have h3 := Submodule.finrank_mono hle
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
  omega

lemma exists_unit_cols_from_pair_ep (c₀ c₁ : Fin 3 → K) (hli : LinearIndependent K ![c₀, c₁]) :
    ∃ M : (Matrix (Fin 3) (Fin 3) K)ˣ,
      (fun i => (↑M : Matrix (Fin 3) (Fin 3) K) i 0) = c₀ ∧
      (fun i => (↑M : Matrix (Fin 3) (Fin 3) K) i 1) = c₁ := by
  have hdim2 : finrank K (Submodule.span K ({c₀, c₁} : Set (Fin 3 → K))) ≤ 2 := by
    have hr : Set.range (![c₀, c₁] : Fin 2 → Fin 3 → K) = {c₀, c₁} := by ext v; simp [eq_comm, or_comm]
    rw [← hr]; exact (finrank_range_le_card (R := K) ![c₀, c₁]).trans (by simp)
  obtain ⟨c₂, hc₂⟩ := extend_vec_outside_span_ep (Submodule.span K {c₀, c₁}) hdim2
  have hli3 : LinearIndependent K ![c₀, c₁, c₂] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    have hf' : f 2 • c₂ = -(f 0 • c₀ + f 1 • c₁) := by
      have hs : (∑ k : Fin 3, f k • ![c₀, c₁, c₂] k) = f 0 • c₀ + f 1 • c₁ + f 2 • c₂ := by simp [Fin.sum_univ_three]
      rw [hs] at hf; exact eq_neg_of_add_eq_zero_right hf
    have f2 : f 2 = 0 := by
      by_contra h2; apply hc₂
      have hm : (f 2)⁻¹ • (f 2 • c₂) ∈ Submodule.span K ({c₀, c₁} : Set (Fin 3 → K)) := by
        rw [hf']; exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hm
    have hs : (∑ k : Fin 3, f k • ![c₀, c₁, c₂] k) = f 0 • c₀ + f 1 • c₁ + f 2 • c₂ := by simp [Fin.sum_univ_three]
    rw [hs, f2, zero_smul, add_zero] at hf
    have h01 := LinearIndependent.pair_iff.mp hli (f 0) (f 1) hf
    intro k; fin_cases k <;> simp [h01.1, h01.2, f2]
  let B : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => ![c₀, c₁, c₂] j i)
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv' : ∑ j : Fin 3, v j • ![c₀, c₁, c₂] j = 0 := by
      rw [← show B *ᵥ v = ∑ j : Fin 3, v j • ![c₀, c₁, c₂] j from by ext i; simp [B, Matrix.mulVec, dotProduct, mul_comm]]
      exact LinearMap.mem_ker.mp hv
    ext j; exact Fintype.linearIndependent_iff.mp hli3 v hv' j
  let e := LinearEquiv.ofBijective B.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨⟨B, e.symm.toLinearMap.toMatrix', ?_, ?_⟩, rfl, rfl⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext e.apply_symm_apply
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext e.symm_apply_apply

theorem exactAlgorithm_two_term_same_V_basis_change_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (F : Submodule K (Fin 3 → K))
    (i₁ i₂ : I) (hne : i₁ ≠ i₂) (hi₁ : i₁ ∈ G) (hi₂ : i₂ ∈ G)
    (hi₁_vis : i₁ ∈ alg.visibleTestLabels G) (hi₂_vis : i₂ ∈ alg.visibleTestLabels G)
    (c : K) (hV : alg.V i₂ = c • alg.V i₁)
    (U'₀ U'₁ : Matrix (Fin 3) (Fin 3) K)
    (hU0F : U'₀.transpose ∈ matricesInto (S := Fin 3) F)
    (hU1F : U'₁.transpose ∈ matricesInto (S := Fin 3) F)
    (α₁₁ α₁₂ α₂₁ α₂₂ : K)
    (hU1 : alg.U i₁ = α₁₁ • U'₀ + α₁₂ • U'₁)
    (hU2 : alg.U i₂ = α₂₁ • U'₀ + α₂₂ • U'₁) :
    ∃ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      alg'.U i₁ = U'₀ ∧ alg'.U i₂ = U'₁ ∧ alg'.V i₁ = alg.V i₁ ∧ alg'.V i₂ = alg.V i₁ ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → alg'.U i = alg.U i ∧ alg'.V i = alg.V i ∧ alg'.W i = alg.W i) ∧
      (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F → (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F) ∧
      alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G ∧
      alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G ∧
      (alg'.visibleTestLabels G = alg.visibleTestLabels G ∨
        (alg'.visibleTestLabels G).ncard + 1 ≤ (alg.visibleTestLabels G).ncard) := by
  let U' : I → Matrix (Fin 3) (Fin 3) K := fun i => if i = i₁ then U'₀ else if i = i₂ then U'₁ else alg.U i
  let V' : I → Matrix (Fin 3) (Fin 3) K := fun i => if i = i₁ ∨ i = i₂ then alg.V i₁ else alg.V i
  let W'₀ := α₁₁ • alg.W i₁ + (c * α₂₁) • alg.W i₂
  let W'₁ := α₁₂ • alg.W i₁ + (c * α₂₂) • alg.W i₂
  let W' : I → Matrix (Fin 3) (Fin 3) K := fun i => if i = i₁ then W'₀ else if i = i₂ then W'₁ else alg.W i
  have hex : Coefficients.IsExact ⟨U', V', W'⟩ := fun A B => by
    have h0 := alg.exact_formula A B; change B * A = ∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i at h0
    rw [h0]; change (∑ i : I, _) = ∑ i : I, _
    have hpair : (trace (U'₀ * A) * trace (alg.V i₁ * B)) • W'₀ + (trace (U'₁ * A) * trace (alg.V i₁ * B)) • W'₁ =
        (trace (alg.U i₁ * A) * trace (alg.V i₁ * B)) • alg.W i₁ + (trace (alg.U i₂ * A) * trace (alg.V i₂ * B)) • alg.W i₂ := by
      rw [hU1, hU2, hV, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_add, trace_smul, trace_smul, trace_smul, trace_smul, trace_smul]
      simp only [W'₀, W'₁, smul_add, add_smul, smul_smul, smul_eq_mul, add_mul]
      simp only [mul_comm, mul_left_comm, mul_assoc]; abel
    have hs₁ : ∀ (f : I → Matrix (Fin 3) (Fin 3) K), (∑ i : I, f i) =
        f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i := fun f => by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₂),
        ← Finset.add_sum_erase (Finset.univ.erase i₂) f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
      abel
    rw [hs₁ (fun i => (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i),
      hs₁ (fun i => (trace (U' i * A) * trace (V' i * B)) • W' i)]
    congr 1
    · simp only [U', V', W', ↓reduceIte, hne.symm, true_or, or_true]; exact hpair.symm
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [U', V', W', h1, h2]
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := ⟨⟨U', V', W'⟩, hex⟩
  have hsup : alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G := by
    ext C; simp only [Coefficients.mem_supportedTests]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have hi1 : i ≠ i₁ := fun heq => hi (heq ▸ hi₁); have hi2 : i ≠ i₂ := fun heq => hi (heq ▸ hi₂)
      have h0 := h i hi; change trace (W' i * C) = 0 at h0
      change trace (alg.W i * C) = 0; simp only [W', hi1, hi2, ↓reduceIte] at h0; exact h0
    · by_cases hi1 : i = i₁; · exact False.elim (hi (hi1 ▸ hi₁))
      by_cases hi2 : i = i₂; · exact False.elim (hi (hi2 ▸ hi₂))
      change trace (W' i * C) = 0; simp only [W', hi1, hi2, ↓reduceIte]; exact h i hi
  have hvis_sub : alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G := fun i hi => by
    by_cases h1 : i = i₁; · exact h1 ▸ hi₁_vis
    by_cases h2 : i = i₂; · exact h2 ▸ hi₂_vis
    rcases hi with ⟨C, hC, hneC⟩; rw [hsup] at hC
    refine ⟨C, hC, ?_⟩; change trace (alg.W i * C) ≠ 0
    have hneC' : trace (W' i * C) ≠ 0 := hneC
    simp only [W', h1, h2, ↓reduceIte] at hneC'; exact hneC'
  have hvis_other : ∀ i, i ≠ i₁ → i ≠ i₂ → (i ∈ alg'.visibleTestLabels G ↔ i ∈ alg.visibleTestLabels G) := fun i h1 h2 => by
    simp only [visibleTestLabels, Set.mem_ofPred_eq, hsup]
    have hw : W' i = alg.W i := by simp [W', h1, h2]
    exact ⟨fun ⟨C, hC, hneC⟩ => ⟨C, hC, by change trace (alg.W i * C) ≠ 0; rw [← hw]; exact hneC⟩,
      fun ⟨C, hC, hneC⟩ => ⟨C, hC, by change trace (W' i * C) ≠ 0; rw [hw]; exact hneC⟩⟩
  refine ⟨alg', by simp [alg', U'], by simp [alg', U', hne.symm], by simp [alg', V'], by simp [alg', V'],
    fun i h1 h2 => ⟨by simp [alg', U', h1, h2], by simp [alg', V', h1, h2], by simp [alg', W', h1, h2]⟩,
    fun i hiG hiU => by
      by_cases h1 : i = i₁; · simpa [alg', U', h1] using hU0F
      by_cases h2 : i = i₂; · simp only [alg', U', h2, hne.symm, ↓reduceIte]; exact hU1F
      simpa [alg', U', h1, h2] using hiU,
    hsup, hvis_sub, ?_⟩
  by_cases h12 : i₁ ∈ alg'.visibleTestLabels G ∧ i₂ ∈ alg'.visibleTestLabels G
  · left; apply Set.eq_of_subset_of_ncard_le hvis_sub; apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro i hi; by_cases h1 : i = i₁; · exact h1 ▸ h12.1
    by_cases h2 : i = i₂; · exact h2 ▸ h12.2
    exact (hvis_other i h1 h2).mpr hi
  · right
    have hdrop : ∃ k ∈ alg.visibleTestLabels G, k ∉ alg'.visibleTestLabels G := by
      by_cases h1 : i₁ ∈ alg'.visibleTestLabels G
      · exact ⟨i₂, hi₂_vis, fun h2 => h12 ⟨h1, h2⟩⟩
      · exact ⟨i₁, hi₁_vis, h1⟩
    obtain ⟨k, hk_mem, hk_not⟩ := hdrop
    have hnc := Set.ncard_le_ncard (show alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G \ {k} from
      fun i hi => ⟨hvis_sub hi, fun heq => hk_not (heq ▸ hi)⟩) (Set.toFinite _)
    rw [Set.ncard_sdiff_singleton_of_mem hk_mem] at hnc
    have hk_pos : 1 ≤ (alg.visibleTestLabels G).ncard := by
      by_contra! h0; have hz : (alg.visibleTestLabels G).ncard = 0 := by omega
      rw [Set.ncard_eq_zero (Set.toFinite _)] at hz; rw [hz] at hk_mem; exact hk_mem
    omega

theorem exactAlgorithm_three_term_pair_basis_change_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (F : Submodule K (Fin 3 → K))
    (idx : Fin 3 → I) (hidx_inj : Function.Injective idx) (hidx_G : ∀ k, idx k ∈ G)
    (hidx_vis : ∀ k, idx k ∈ alg.visibleTestLabels G)
    (M : (Matrix (Fin 3) (Fin 3) K)ˣ) (U' V' : Fin 3 → Matrix (Fin 3) (Fin 3) K)
    (hU'F : ∀ k, (U' k).transpose ∈ matricesInto (S := Fin 3) F)
    (hpairs : ∀ (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 3),
      trace (U' r * A) * trace (V' r * B) = ∑ k : Fin 3, (↑M : Matrix (Fin 3) (Fin 3) K) r k *
        (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)))
    (hzero2 : ∀ C ∈ alg.toCoefficients.supportedTests G,
      trace ((∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)) * C) = 0) :
    ∃ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F →
        (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F) ∧
      alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G ∧
      alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G \ {idx 2} ∧
      (alg'.visibleTestLabels G).ncard + 1 ≤ (alg.visibleTestLabels G).ncard := by
  classical
  let W' : Fin 3 → Matrix (Fin 3) (Fin 3) K := fun r => ∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k r • alg.W (idx k)
  let U_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then U' h.choose else alg.U i
  let V_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then V' h.choose else alg.V i
  let W_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then W' h.choose else alg.W i
  have hUV : ∀ k : Fin 3, U_new (idx k) = U' k ∧ V_new (idx k) = V' k ∧ W_new (idx k) = W' k := fun k => by
    have hk : ∃ r, idx r = idx k := ⟨k, rfl⟩
    have heq : hk.choose = k := hidx_inj hk.choose_spec
    simp [U_new, V_new, W_new, hk, heq]
  have hex : Coefficients.IsExact ⟨U_new, V_new, W_new⟩ := fun A B => by
    rw [alg.exact_formula A B]; change (∑ i : I, _) = ∑ i : I, _
    let S := Finset.univ.image idx
    have hsplit : ∀ (f : I → Matrix (Fin 3) (Fin 3) K), (∑ i : I, f i) =
        (∑ k : Fin 3, f (idx k)) + ∑ i ∈ Finset.univ \ S, f i := fun f => by
      have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := f)
      rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
    rw [hsplit (fun i => (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i),
      hsplit (fun i => (trace (U_new i * A) * trace (V_new i * B)) • W_new i)]
    congr 1
    · let f : Fin 3 → K := fun k => trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)
      have h3 : (∑ r : Fin 3, (trace (U_new (idx r) * A) * trace (V_new (idx r) * B)) • W_new (idx r)) =
          ∑ k : Fin 3, f k • alg.W (idx k) := by
        have hstep1 : (∑ r : Fin 3, (trace (U_new (idx r) * A) * trace (V_new (idx r) * B)) • W_new (idx r)) =
            ∑ r : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
              ((↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) j r * (↑M : Matrix (Fin 3) (Fin 3) K) r k * f k) • alg.W (idx j) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [(hUV r).1, (hUV r).2.1, (hUV r).2.2, hpairs A B]
          simp only [f, W', Finset.smul_sum, smul_smul, Finset.sum_mul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by congr 1; ring))
        rw [hstep1, Finset.sum_comm]
        have hstep2 : (∑ k : Fin 3, ∑ r : Fin 3, ∑ j : Fin 3,
              ((↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) j r * (↑M : Matrix (Fin 3) (Fin 3) K) r k * f k) • alg.W (idx j)) =
            ∑ k : Fin 3, ∑ j : Fin 3,
              ((∑ r : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) j r * (↑M : Matrix (Fin 3) (Fin 3) K) r k) * f k) • alg.W (idx j) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => by
            rw [← Finset.sum_smul, Finset.sum_mul])
        rw [hstep2]; refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_eq_single k]
        · have h1 := congrFun (congrFun (Units.inv_mul M) k) k
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1; rw [h1, one_mul]
        · intro j _ hjk
          have h0 := congrFun (congrFun (Units.inv_mul M) j) k
          simp only [Matrix.mul_apply, Matrix.one_apply_ne hjk] at h0; rw [h0, zero_mul, zero_smul]
        · intro hm; exact False.elim (hm (Finset.mem_univ k))
      exact h3.symm
    · apply Finset.sum_congr rfl; intro i hi
      have hnot : ¬ ∃ k, idx k = i := fun ⟨k, hk⟩ => (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      simp [U_new, V_new, W_new, hnot]
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := ⟨⟨U_new, V_new, W_new⟩, hex⟩
  have hsup : alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G := by
    ext C; simp only [Coefficients.mem_supportedTests]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have hnot : ¬ ∃ k, idx k = i := fun ⟨k, hk⟩ => hi (hk ▸ hidx_G k)
      have h0 := h i hi; change trace (W_new i * C) = 0 at h0
      change trace (alg.W i * C) = 0; simp only [W_new, hnot, ↓reduceDIte] at h0; exact h0
    · have hnot : ¬ ∃ k, idx k = i := fun ⟨k, hk⟩ => hi (hk ▸ hidx_G k)
      change trace (W_new i * C) = 0; simp only [W_new, hnot, ↓reduceDIte]; exact h i hi
  have hvis_sub : alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G \ {idx 2} := by
    intro i hi; rcases hi with ⟨C, hC, hneC⟩; rw [hsup] at hC
    have hne2 : i ≠ idx 2 := fun h2 => by
      subst h2; apply hneC; change trace (W_new (idx 2) * C) = 0
      rw [(hUV 2).2.2]; exact hzero2 C hC
    refine ⟨?_, fun h2 => hne2 h2⟩
    by_cases hexk : ∃ k, idx k = i
    · obtain ⟨k, rfl⟩ := hexk; exact hidx_vis k
    · refine ⟨C, hC, ?_⟩; change trace (alg.W i * C) ≠ 0
      have hneC' : trace (W_new i * C) ≠ 0 := hneC
      simp only [W_new, hexk, ↓reduceDIte] at hneC'; exact hneC'
  have hnc := Set.ncard_le_ncard hvis_sub (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem (hidx_vis 2)] at hnc
  have hpos : 1 ≤ (alg.visibleTestLabels G).ncard := by
    by_contra! h0; have hz : (alg.visibleTestLabels G).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hz
    have h2v := hidx_vis 2; rw [hz] at h2v; exact h2v
  refine ⟨alg', fun i hiG hiU => ?_, hsup, hvis_sub, by omega⟩
  by_cases hexk : ∃ k, idx k = i
  · obtain ⟨k, rfl⟩ := hexk; simpa [alg', (hUV k).1] using hU'F k
  · simpa [alg', U_new, hexk] using hiU

end AdjacentPlanesAndSevenPureAux


section SpectralDiagAndCrossBudgetsAux

universe uK
variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- The actual external-row-tensored map `E(c) y = ∑ j : J, c j * (α j ⬝ᵥ y) • alg.V j` on `J`. -/
noncomputable def sevenPlaneExtMapEEp
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (α : I → (Fin 3 → K)) (J : Set I) :
    (J → K) →ₗ[K] ((Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K) :=
  Fintype.linearCombination K (fun j : J =>
    ({ toFun := fun y => α j.1 ⬝ᵥ y
       map_add' := fun y₁ y₂ => dotProduct_add _ y₁ y₂
       map_smul' := fun r y => by simp [dotProduct_smul] } : (Fin 3 → K) →ₗ[K] K).smulRight (alg.V j.1))

theorem seven_plane_ext_kernel_le_B_kernel_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (α : I → (Fin 3 → K)) (J : Set I)
    (y₀ : Fin 3 → K) (hy₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1) :
    (sevenPlaneExtMapEEp alg α J).ker ≤ (sevenPlaneMapBEp alg J).ker := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  have heval := congrArg (fun f : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K => f y₀) hc
  simp only [sevenPlaneExtMapEEp, Fintype.linearCombination_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.zero_apply] at heval
  change ∑ j : J, c j • ((α j.1 ⬝ᵥ y₀) • alg.V j.1) = 0 at heval
  have heq : (∑ j : J, c j • alg.V j.1) = ∑ j : J, c j • ((α j.1 ⬝ᵥ y₀) • alg.V j.1) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hy₀ j.1 j.2, one_smul]
  change ∑ j : J, c j • alg.V j.1 = 0
  rw [heq]
  exact heval

def sevenPlaneDiagOpEp {J : Type*} (α : J → (Fin 3 → K)) (y : Fin 3 → K) :
    (J → K) →ₗ[K] (J → K) where
  toFun c j := (α j ⬝ᵥ y) * c j
  map_add' c₁ c₂ := by ext j; simp [mul_add]
  map_smul' r c := by ext j; simp [mul_left_comm]

private noncomputable def stepSepOp_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) :
    (J → K) →ₗ[K] (J → K) := by
  classical
  exact if hgh : g = h then LinearMap.id
    else let r := Classical.choose (Function.ne_iff.mp hgh)
      (g r - h r)⁻¹ • (sevenPlaneDiagOpEp α (Pi.single r (1 : K)) - (h r) • LinearMap.id)

private lemma stepSepOp_invariant_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (S : Submodule K (J → K))
    (hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOpEp α y s ∈ S)
    (g h : Fin 3 → K) (s : J → K) (hs : s ∈ S) :
    stepSepOp_epaux α g h s ∈ S := by
  classical
  unfold stepSepOp_epaux
  by_cases hgh : g = h
  · simp [hgh, hs]
  · simp only [hgh, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
    apply S.smul_mem
    apply S.sub_mem
    · exact hinv _ s hs
    · exact S.smul_mem _ hs

private lemma stepSepOp_eq_self_at_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J) (hj : α j = g) :
    stepSepOp_epaux α g h c j = c j := by
  classical
  unfold stepSepOp_epaux
  by_cases hgh : g = h
  · simp [hgh]
  · simp only [hgh, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    set r := Classical.choose (Function.ne_iff.mp hgh)
    have hr_ne : g r ≠ h r := Classical.choose_spec (Function.ne_iff.mp hgh)
    have hdot : α j ⬝ᵥ (Pi.single r (1 : K) : Fin 3 → K) = g r := by
      rw [hj, dotProduct_comm, single_dotProduct, one_mul]
    change (g r - h r)⁻¹ * ((α j ⬝ᵥ Pi.single r (1 : K)) * c j - h r * c j) = c j
    rw [hdot, ← sub_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hr_ne), one_mul]

private lemma stepSepOp_eq_zero_at_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J)
    (hj : α j = h) (hgh : g ≠ h) :
    stepSepOp_epaux α g h c j = 0 := by
  classical
  unfold stepSepOp_epaux
  simp only [hgh, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  set r := Classical.choose (Function.ne_iff.mp hgh)
  have hdot : α j ⬝ᵥ (Pi.single r (1 : K) : Fin 3 → K) = h r := by
    rw [hj, dotProduct_comm, single_dotProduct, one_mul]
  change (g r - h r)⁻¹ * ((α j ⬝ᵥ Pi.single r (1 : K)) * c j - h r * c j) = 0
  rw [hdot, sub_self, mul_zero]

private lemma stepSepOp_preserves_zero_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J) (hc : c j = 0) :
    stepSepOp_epaux α g h c j = 0 := by
  classical
  unfold stepSepOp_epaux
  by_cases hgh : g = h
  · simp [hgh, hc]
  · simp [hgh, sevenPlaneDiagOpEp, hc]

private noncomputable def applyStepList_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) : List (Fin 3 → K) → (J → K) →ₗ[K] (J → K)
  | [] => LinearMap.id
  | h :: hs => (stepSepOp_epaux α g h).comp (applyStepList_epaux α g hs)

private lemma applyStepList_invariant_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (S : Submodule K (J → K))
    (hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOpEp α y s ∈ S)
    (g : Fin 3 → K) : ∀ hs : List (Fin 3 → K), ∀ s ∈ S, applyStepList_epaux α g hs s ∈ S
  | [], _s, hs => hs
  | h :: hs, s, hsS =>
      stepSepOp_invariant_epaux α S hinv g h _ (applyStepList_invariant_epaux α S hinv g hs s hsS)

private lemma applyStepList_eq_self_at_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J) (hj : α j = g) :
    ∀ hs : List (Fin 3 → K), applyStepList_epaux α g hs c j = c j
  | [] => rfl
  | h :: hs => by
      change stepSepOp_epaux α g h (applyStepList_epaux α g hs c) j = c j
      rw [stepSepOp_eq_self_at_epaux α g h _ j hj, applyStepList_eq_self_at_epaux α g c j hj hs]

private lemma applyStepList_eq_zero_at_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J)
    (hneq : g ≠ α j) : ∀ hs : List (Fin 3 → K), α j ∈ hs → applyStepList_epaux α g hs c j = 0
  | [], hmem => False.elim (List.not_mem_nil hmem)
  | h :: hs, hmem => by
      change stepSepOp_epaux α g h (applyStepList_epaux α g hs c) j = 0
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact stepSepOp_eq_zero_at_epaux α g (α j) _ j rfl hneq
      · exact stepSepOp_preserves_zero_epaux α g h _ j (applyStepList_eq_zero_at_epaux α g c j hneq hs htail)

private lemma applyStepList_preserves_zero_epaux {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J) (hc : c j = 0) :
    ∀ hs : List (Fin 3 → K), applyStepList_epaux α g hs c j = 0
  | [] => hc
  | h :: hs =>
      stepSepOp_preserves_zero_epaux α g h _ j (applyStepList_preserves_zero_epaux α g c j hc hs)

theorem seven_plane_diag_invariance_spectral_split_ep
    {J : Type*} [Fintype J]
    (α : J → (Fin 3 → K)) (S : Submodule K (J → K))
    (hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOpEp α y s ∈ S) :
    ∃ (G_idx : Type uK) (_ : Fintype G_idx) (dirs : G_idx → (Fin 3 → K))
      (K_g : G_idx → Submodule K S) (proj : ∀ g : G_idx, S →ₗ[K] K_g g),
      Function.Injective dirs ∧
      (∀ (g : G_idx) (y : K_g g) (j : J), α j ≠ dirs g → ((y.1 : S) : J → K) j = 0) ∧
      (∀ s : S, (∑ g : G_idx, (proj g s : S)) = s) ∧
      (∀ (g : G_idx) (y : K_g g), proj g y.1 = y) ∧
      (∀ (g h : G_idx), g ≠ h → ∀ (y : K_g h), proj g y.1 = 0) := by
  classical
  let G_dirs : Finset (Fin 3 → K) := Finset.univ.image α
  let L_dirs : List (Fin 3 → K) := G_dirs.toList
  have hL_mem : ∀ j : J, α j ∈ L_dirs := fun j =>
    Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let K_g : G_dirs → Submodule K S := fun g => {
    carrier := {s : S | ∀ j : J, α j ≠ g.1 → s.1 j = 0}
    add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun r a ha j hj => by simp [ha j hj] }
  let proj : ∀ g : G_dirs, S →ₗ[K] K_g g := fun g => {
    toFun := fun s => ⟨⟨applyStepList_epaux α g.1 L_dirs s.1,
      applyStepList_invariant_epaux α S hinv g.1 L_dirs s.1 s.2⟩,
      fun j hj => applyStepList_eq_zero_at_epaux α g.1 s.1 j hj.symm L_dirs (hL_mem j)⟩
    map_add' := fun s₁ s₂ => by
      apply Subtype.ext; apply Subtype.ext
      change applyStepList_epaux α g.1 L_dirs (s₁.1 + s₂.1) = _
      rw [map_add]; rfl
    map_smul' := fun r s => by
      apply Subtype.ext; apply Subtype.ext
      change applyStepList_epaux α g.1 L_dirs (r • s.1) = _
      rw [map_smul]; rfl }
  refine ⟨G_dirs, inferInstance, (Subtype.val : G_dirs → (Fin 3 → K)), K_g, proj, Subtype.val_injective,
    fun g y j hj => y.2 j hj, ?_, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    ext j
    simp only [Submodule.coe_sum, Finset.sum_apply]
    have hαj : α j ∈ G_dirs := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [Finset.sum_eq_single ⟨α j, hαj⟩]
    · exact applyStepList_eq_self_at_epaux α (α j) s.1 j rfl L_dirs
    · intro g _ hne
      have hneq : g.1 ≠ α j := fun h => hne (Subtype.ext h)
      exact applyStepList_eq_zero_at_epaux α g.1 s.1 j hneq L_dirs (hL_mem j)
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro g y
    apply Subtype.ext; apply Subtype.ext
    ext j
    change applyStepList_epaux α g.1 L_dirs y.1.1 j = y.1.1 j
    by_cases hj : α j = g.1
    · exact applyStepList_eq_self_at_epaux α g.1 y.1.1 j hj L_dirs
    · rw [applyStepList_eq_zero_at_epaux α g.1 y.1.1 j (Ne.symm hj) L_dirs (hL_mem j),
        y.2 j hj]
  · intro g h hgh y
    apply Subtype.ext; apply Subtype.ext
    ext j
    change applyStepList_epaux α g.1 L_dirs y.1.1 j = 0
    by_cases hj : α j = h.1
    · have hneq : g.1 ≠ α j := fun heq => hgh (Subtype.ext (heq.trans hj))
      exact applyStepList_eq_zero_at_epaux α g.1 y.1.1 j hneq L_dirs (hL_mem j)
    · exact applyStepList_preserves_zero_epaux α g.1 y.1.1 j (y.2 j hj) L_dirs

theorem seven_plane_ext_map_eq_mapB_diagOp_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (α : I → (Fin 3 → K)) (J : Set I) (c : J → K) (y : Fin 3 → K) :
    sevenPlaneExtMapEEp alg α J c y =
      sevenPlaneMapBEp alg J (sevenPlaneDiagOpEp (fun j : J => α j.1) y c) := by
  simp only [sevenPlaneExtMapEEp, sevenPlaneMapBEp, sevenPlaneDiagOpEp,
    Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change c j • ((α j.1 ⬝ᵥ y) • alg.V j.1) = ((α j.1 ⬝ᵥ y) * c j) • alg.V j.1
  rw [smul_smul, mul_comm]

theorem seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (α : I → (Fin 3 → K)) (J : Set I) (c : J → K) :
    c ∈ (sevenPlaneExtMapEEp alg α J).ker ↔
      ∀ y : Fin 3 → K, sevenPlaneDiagOpEp (fun j : J => α j.1) y c ∈ (sevenPlaneMapBEp alg J).ker := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hc y
    rw [LinearMap.mem_ker, ← seven_plane_ext_map_eq_mapB_diagOp_ep]
    simp [hc]
  · intro hB
    apply LinearMap.ext
    intro y
    rw [seven_plane_ext_map_eq_mapB_diagOp_ep]
    exact LinearMap.mem_ker.mp (hB y)

lemma rank_one_matrix_eq_vecMulVec_epaux (M : Matrix (Fin 3) (Fin 3) K)
    (hr : finrank K M.mulVecLin.range = 1) :
    ∃ (z y : Fin 3 → K), z ≠ 0 ∧ y ≠ 0 ∧ M = vecMulVec z y := by
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show M.mulVecLin.range ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hr; omega)
  have hsp : M.mulVecLin.range = Submodule.span K {z} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hr hz_mem hz_ne
  choose y hy using fun c : Fin 3 => Submodule.mem_span_singleton.mp
    (show M *ᵥ Pi.single c (1 : K) ∈ Submodule.span K {z} from
      hsp ▸ ⟨Pi.single c 1, rfl⟩)
  have hM : M = vecMulVec z y := Matrix.ext fun r c => by
    have hrc := congrFun (hy c) r
    have hlhs : (M.mulVecLin (Pi.single c (1 : K))) r = M r c := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change y c * z r = (M.mulVecLin (Pi.single c 1)) r at hrc
    rw [hlhs] at hrc; rw [← hrc, vecMulVec, Matrix.of_apply, mul_comm]
  have hy_ne : y ≠ 0 := fun h0 => hz_ne (by
    obtain ⟨v, hv⟩ := hz_mem
    rw [← hv]; change M *ᵥ v = 0; rw [hM, h0]
    ext r; simp [Matrix.mulVec, vecMulVec, dotProduct])
  exact ⟨z, y, hz_ne, hy_ne, hM⟩

lemma pick_span_basis_subset_ep {J V : Type*} [Fintype J] [AddCommGroup V] [Module K V] (v : J → V) :
    ∀ k ≤ finrank K (Submodule.span K (Set.range v)),
      ∃ S : Finset J, S.card = k ∧ LinearIndependent K (fun j : S => v j.1) := by
  intro k; induction k with
  | zero => intro _; refine ⟨∅, rfl, linearIndependent_empty_type⟩
  | succ k ih =>
    intro hle
    obtain ⟨S, hcard, hli⟩ := ih (Nat.le_of_succ_le hle)
    have hlt : Submodule.span K (Set.range (fun j : S => v j.1)) < Submodule.span K (Set.range v) := by
      apply lt_of_le_of_ne (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, rfl⟩))
      intro heq
      have hd := finrank_span_eq_card hli
      rw [Fintype.card_coe, hcard, heq] at hd; omega
    obtain ⟨w, hw_mem, hw_not⟩ := SetLike.exists_of_lt hlt
    have hex : ∃ j₀ : J, v j₀ ∉ Submodule.span K (Set.range (fun j : S => v j.1)) := by
      by_contra! hall
      apply hw_not
      have hsp : Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (fun j : S => v j.1)) :=
        Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hall j)
      exact hsp hw_mem
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_not : j₀ ∉ S := fun hm => hj₀ (Submodule.subset_span ⟨⟨j₀, hm⟩, rfl⟩)
    refine ⟨insert j₀ S, Finset.card_insert_of_notMem hj₀_not ▸ hcard ▸ rfl, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro f hf ⟨j, hj⟩
    have hf_split : f ⟨j₀, Finset.mem_insert_self _ _⟩ • v j₀ +
        ∑ i : S, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • v i.1 = 0 := by
      rw [← hf]
      have hs := Finset.add_sum_erase Finset.univ
        (fun x : (insert j₀ S : Finset J) => f x • v x.1) (Finset.mem_univ ⟨j₀, Finset.mem_insert_self _ _⟩)
      rw [← hs]; congr 1
      exact Finset.sum_bij (fun i _ => ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => hj₀_not (by have heq : i.1 = j₀ := congrArg Subtype.val h; exact heq ▸ i.2), Finset.mem_univ _⟩)
        (fun x y _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun y hy => ⟨⟨y.1, (Finset.mem_insert.mp y.2).resolve_left fun h =>
          (Finset.mem_erase.mp hy).1 (Subtype.ext h)⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ => rfl
    have hfz0 : f ⟨j₀, Finset.mem_insert_self _ _⟩ = 0 := by
      by_contra hnz; apply hj₀
      have h1 : v j₀ = -((f ⟨j₀, Finset.mem_insert_self _ _⟩)⁻¹ •
          ∑ i : S, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • v i.1) := by
        have := eq_neg_of_add_eq_zero_left hf_split
        have := congrArg (fun z => (f ⟨j₀, Finset.mem_insert_self _ _⟩)⁻¹ • z) this
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_neg] at this
      rw [h1]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    rw [hfz0, zero_smul, zero_add] at hf_split
    have hrest := Fintype.linearIndependent_iff.mp hli (fun i : S => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hf_split
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact hfz0
    · exact hrest ⟨j, hjS⟩

lemma dual_basis_for_subset_ep {J : Type*} [Fintype J] (v : J → Fin 3 → K)
    (S : Finset J) (hli : LinearIndependent K (fun j : S => v j.1)) :
    ∃ b : S → (Fin 3 → K), ∀ q p : S, v q.1 ⬝ᵥ b p = if q = p then 1 else 0 := by
  let V_S := Submodule.span K (Set.range (fun j : S => v j.1))
  let bV : Basis S K V_S := Basis.span hli
  obtain ⟨W, hcpl⟩ := Submodule.exists_isCompl V_S
  let proj := V_S.projectionOnto W hcpl
  refine ⟨fun p c => bV.coord p (proj (Pi.single c (1 : K))), fun q p => ?_⟩
  have hv_sum : v q.1 = ∑ c : Fin 3, v q.1 c • Pi.single c (1 : K) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : v q.1 ⬝ᵥ (fun c => bV.coord p (proj (Pi.single c (1 : K)))) = bV.coord p (proj (v q.1)) := by
    conv_rhs => rw [hv_sum, map_sum, map_sum]
    rw [dotProduct]; exact Finset.sum_congr rfl fun c _ => by rw [map_smul, map_smul, smul_eq_mul]
  rw [h1]
  have hmem : v q.1 ∈ V_S := Submodule.subset_span ⟨q, rfl⟩
  have hpj : proj (v q.1) = ⟨v q.1, hmem⟩ := V_S.projectionOnto_apply_left hcpl ⟨v q.1, hmem⟩
  rw [hpj, ← Basis.span_apply hli q, bV.coord_apply, bV.repr_self, Finsupp.single_apply] <;> simp [eq_comm]

private lemma trace_mul_vecMulVec_cb_epaux {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q K) (y : Q → K) (x₀ : P → K) :
    trace (M * vecMulVec y x₀) = x₀ ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

lemma cross_uv_substitution_le_ten_ep
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21) :
    let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
    let J : Set I := I_setᶜ
    let β : J → (Fin 3 → K) := fun l => alg.V l.1 0
    let γ : J → (Fin 3 → K) := fun l => fun r => alg.W l.1 r 0
    11 + finrank K (Submodule.span K (Set.range β)) + finrank K (Submodule.span K (Set.range γ)) ≤
      21 - I_set.ncard := by
  classical
  intro I_set J β γ
  let u := finrank K (Submodule.span K (Set.range β))
  let v := finrank K (Submodule.span K (Set.range γ))
  obtain ⟨J_B, hJB_card, hJB_li⟩ := pick_span_basis_subset_ep β u le_rfl
  obtain ⟨b_dual, hb_dual⟩ := dual_basis_for_subset_ep β J_B hJB_li
  let A_in : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 3) (Fin 3) K := fun A2 =>
    Matrix.of fun r c => if hr : r = 0 then 0 else if hc : c = 0 then 0 else A2 ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
  have hU_kill : ∀ i ∈ I_set, ∀ A2, trace (alg.U i * A_in A2) = 0 := fun i hi A2 => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_in, Matrix.of_apply]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = 0 <;> by_cases hr : r = 0 <;> simp [hc, hr]
    exact Or.inl (hi r c hr hc)
  have hrel0 : ∀ A2 : Matrix (Fin 2) (Fin 2) K, ∀ b c : Fin 3 → K,
      (∑ l : J, (trace (alg.U l.1 * A_in A2) * (β l ⬝ᵥ b)) * (γ l ⬝ᵥ c)) = 0 := fun A2 b c => by
    have h0 := alg.trace_identity (A_in A2) (vecMulVec b (Pi.single 0 (1 : K))) (vecMulVec (Pi.single 0 (1 : K)) c)
    have hlhs : vecMulVec (Pi.single 0 (1 : K)) c * vecMulVec b (Pi.single 0 (1 : K)) * A_in A2 = 0 := by
      have hBA : vecMulVec b (Pi.single 0 (1 : K)) * A_in A2 = 0 := by
        ext r s; simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, A_in, Matrix.zero_apply]
        rw [Finset.sum_eq_zero]; intro k _; by_cases hk : k = 0 <;> simp [hk]
      rw [Matrix.mul_assoc, hBA, Matrix.mul_zero]
    rw [hlhs, Matrix.trace_zero] at h0
    have h0_not : (∑ i ∈ Finset.univ.filter (fun i : I => i ∉ J),
        trace (alg.U i * A_in A2) * trace (alg.V i * vecMulVec b (Pi.single 0 (1 : K))) *
          trace (alg.W i * vecMulVec (Pi.single 0 (1 : K)) c)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiI : i ∈ I_set := not_not.mp (Finset.mem_filter.mp hi).2
        rw [hU_kill i hiI A2, zero_mul, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J), h0_not, add_zero] at h0
    refine (Finset.sum_bij (fun l _ => l.1) (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun l _ => by
        have hV : trace (alg.V l.1 * vecMulVec b (Pi.single 0 (1 : K))) = β l ⬝ᵥ b := by
          rw [trace_mul_vecMulVec_cb_epaux]; simp [β, dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_mul, Finset.mul_sum]
        have hW : trace (alg.W l.1 * vecMulVec (Pi.single 0 (1 : K)) c) = γ l ⬝ᵥ c := by
          rw [trace_mul_vecMulVec_cb_epaux, dotProduct_comm]; simp [γ, dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [hV, hW]).trans h0.symm
  have hγ_rest : Submodule.span K (Set.range γ) =
      Submodule.span K (Set.range (fun l : {l : J // l ∉ J_B} => γ l.1)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact Submodule.subset_span ⟨l.1, rfl⟩))
    rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩
    by_cases hqB : q ∈ J_B
    · have hex_rc : ∃ r c : Fin 3, r ≠ 0 ∧ c ≠ 0 ∧ alg.U q.1 r c ≠ 0 := by
        by_contra! hall; exact q.2 hall
      obtain ⟨r, c, hr, hc, hrc⟩ := hex_rc
      let A2 : Matrix (Fin 2) (Fin 2) K := Matrix.single ⟨c.1 - 1, by omega⟩ ⟨r.1 - 1, by omega⟩ 1
      have htr_q : trace (alg.U q.1 * A_in A2) = alg.U q.1 r c := by
        fin_cases r <;> fin_cases c <;> first
          | exact absurd rfl hr
          | exact absurd rfl hc
          | simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_in, A2, Matrix.of_apply,
              Matrix.single_apply, Fin.sum_univ_three]
      have h_eq : γ q = -∑ l : {l : J // l ∉ J_B},
          ((alg.U q.1 r c)⁻¹ * (trace (alg.U l.1.1 * A_in A2) * (β l.1 ⬝ᵥ b_dual ⟨q, hqB⟩))) • γ l.1 := by
        ext k
        have hk := hrel0 A2 (b_dual ⟨q, hqB⟩) (Pi.single k 1)
        have hsum_B : ∑ l ∈ J_B, (trace (alg.U l.1 * A_in A2) * (β l ⬝ᵥ b_dual ⟨q, hqB⟩)) * (γ l ⬝ᵥ Pi.single k (1 : K)) =
            alg.U q.1 r c * γ q k := by
          rw [Finset.sum_eq_single q]; · rw [hb_dual ⟨q, hqB⟩ ⟨q, hqB⟩, if_pos rfl, htr_q]; simp [dotProduct, Pi.single_apply]
          · intro l hl hql; rw [hb_dual ⟨l, hl⟩ ⟨q, hqB⟩, if_neg (fun h => hql (congrArg Subtype.val h))]; simp
          · intro hm; exact False.elim (hm hqB)
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : J => l ∈ J_B),
          Finset.filter_mem_eq_inter, Finset.univ_inter, hsum_B] at hk
        have h1 := eq_neg_of_add_eq_zero_left hk
        have h2 := congrArg ((alg.U q.1 r c)⁻¹ * ·) h1
        rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul, mul_neg, Finset.mul_sum] at h2
        rw [h2, Pi.neg_apply, Finset.sum_apply]; congr 1
        exact (Finset.sum_bij (fun l _ => l.1) (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          fun l _ => by simp [dotProduct, Pi.single_apply, smul_eq_mul]; ring).symm
      rw [h_eq]; exact Submodule.neg_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    · exact Submodule.subset_span ⟨⟨q, hqB⟩, rfl⟩
  let J_rest := {l : J // l ∉ J_B}
  obtain ⟨J_C_sub, hJC_card, hJC_li⟩ := pick_span_basis_subset_ep (fun l : J_rest => γ l.1) v
    (by rw [← hγ_rest])
  obtain ⟨c_dual, hc_dual⟩ := dual_basis_for_subset_ep (fun l : J_rest => γ l.1) J_C_sub hJC_li
  let J_C : Finset J := J_C_sub.image Subtype.val
  have hJC_disj : Disjoint J_B J_C := Finset.disjoint_right.mpr fun l hl => by
    rcases Finset.mem_image.mp hl with ⟨l', _, rfl⟩; exact l'.2
  have hJC_card_eq : J_C.card = v := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hJC_card]
  let J_rem := {l : J // l ∉ J_B ∧ l ∉ J_C}
  let B_emb : Matrix (Fin 3) (Fin 2) K →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun B2 => Matrix.of fun r k =>
        if k = 0 then (-∑ q : J_B, (∑ r' : Fin 3, ∑ j : Fin 2, alg.V q.1.1 j.succ r' * B2 r' j) • b_dual q) r
        else B2 r ⟨k.1 - 1, by omega⟩
      map_add' := fun B₁ B₂ => by
        ext r k; by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, Matrix.of_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          simp_rw [add_mul]; rw [Finset.sum_add_distrib]; ring
        · simp [hk]
      map_smul' := fun s B₂ => by
        ext r k; by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, Matrix.of_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.smul_apply, RingHom.id_apply]
          rw [mul_neg, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun q _ => by
            rw [← mul_assoc s]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        · simp [hk] }
  have hB_kill_JB : ∀ (q : J_B) (B2 : Matrix (Fin 3) (Fin 2) K), trace (alg.V q.1.1 * B_emb B2) = 0 := fun q B2 => by
    have hsplit : trace (alg.V q.1.1 * B_emb B2) =
        (∑ r : Fin 3, alg.V q.1.1 0 r * (B_emb B2) r 0) +
        (∑ r' : Fin 3, ∑ j : Fin 2, alg.V q.1.1 j.succ r' * B2 r' j) := by
      have hk1 : ∀ r : Fin 3, (B_emb B2) r 1 = B2 r 0 := fun r => by simp [B_emb]
      have hk2 : ∀ r : Fin 3, (B_emb B2) r 2 = B2 r 1 := fun r => by simp [B_emb]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hk1, hk2,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    have hdot : (∑ r : Fin 3, alg.V q.1.1 0 r * (B_emb B2) r 0) =
        -(∑ r' : Fin 3, ∑ j : Fin 2, alg.V q.1.1 j.succ r' * B2 r' j) := by
      have h1 : ∀ r : Fin 3, (B_emb B2) r 0 =
          -∑ q' : J_B, (∑ r' : Fin 3, ∑ j : Fin 2, alg.V q'.1.1 j.succ r' * B2 r' j) * b_dual q' r := fun r => by
        simp [B_emb]
      simp_rw [h1, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hqb : ∀ q' : J_B, (∑ r : Fin 3, alg.V q.1.1 0 r *
          ((∑ r' : Fin 3, ∑ j : Fin 2, alg.V q'.1.1 j.succ r' * B2 r' j) * b_dual q' r)) =
          (∑ r' : Fin 3, ∑ j : Fin 2, alg.V q'.1.1 j.succ r' * B2 r' j) * (β q.1 ⬝ᵥ b_dual q') := fun q' => by
        rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by change _ = _ * (alg.V q.1.1 0 r * b_dual q' r); ring
      simp_rw [hqb, hb_dual q]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hqq'; simp [Ne.symm hqq']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsplit, hdot, neg_add_cancel]
  let π_W : Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 2) K :=
    { toFun := fun M => Matrix.of fun r j =>
        M r j.succ - ∑ q : J_C_sub, (∑ s : Fin 3, M s 0 * c_dual q s) * alg.W q.1.1.1 r j.succ
      map_add' := fun M₁ M₂ => by ext r j; simp [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun s M => by
        ext r j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, RingHom.id_apply]
        rw [mul_sub, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun q _ => by
          rw [← mul_assoc s]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring }
  have hW_kill_JC : ∀ (q : J_C_sub) (l : J), l = q.1.1 → π_W (alg.W l.1) = 0 := fun q l hlq => by
    subst hlq; ext r j
    change alg.W q.1.1.1 r j.succ - ∑ q' : J_C_sub, (∑ s : Fin 3, alg.W q.1.1.1 s 0 * c_dual q' s) * alg.W q'.1.1.1 r j.succ = 0
    have hsum : (∑ q' : J_C_sub, (∑ s : Fin 3, alg.W q.1.1.1 s 0 * c_dual q' s) * alg.W q'.1.1.1 r j.succ) =
        alg.W q.1.1.1 r j.succ := by
      have hc : ∀ q' : J_C_sub, (∑ s : Fin 3, alg.W q.1.1.1 s 0 * c_dual q' s) = if q = q' then 1 else 0 := fun q' => by
        by_cases hqq' : q = q' <;> simp only [hqq', ↓reduceIte]
        · simpa [γ, dotProduct, hqq'] using hc_dual q' q'
        · simpa [γ, dotProduct, hqq'] using hc_dual q q'
      simp_rw [hc]; rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hqq'; simp [Ne.symm hqq']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsum, sub_self]
  let U' : J_rem → Matrix (Fin 2) (Fin 2) K := fun l => Matrix.of fun j i => alg.U l.1.1 j.succ i.succ
  let V' : J_rem → Matrix (Fin 2) (Fin 3) K := fun l =>
    Matrix.of fun k r => (fun B2 : Matrix (Fin 3) (Fin 2) K => trace (alg.V l.1.1 * B_emb B2)) (Matrix.single r k 1)
  have hV'_tr : ∀ (l : J_rem) (B2 : Matrix (Fin 3) (Fin 2) K), trace (V' l * B2) = trace (alg.V l.1.1 * B_emb B2) := fun l B2 => by
    have hB2 : B2 = ∑ r : Fin 3, ∑ k : Fin 2, B2 r k • Matrix.single r k (1 : K) := by
      ext r₀ k₀; fin_cases r₀ <;> fin_cases k₀ <;>
        simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    conv_lhs => rw [hB2, Matrix.mul_sum]
    conv_rhs => rw [hB2, map_sum]
    simp only [Matrix.trace_sum, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_smul, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1; simp [V', Matrix.trace_mul_single]
  let W' : J_rem → Matrix (Fin 3) (Fin 2) K := fun l => π_W (alg.W l.1.1)
  let alg223 : ExactAlgorithm K (Fin 2) (Fin 2) (Fin 3) J_rem :=
    { U := U', V := V', W := W'
      exact_formula := fun A2 B2 => by
        have hBA_col0 : ∀ s : Fin 3, (B_emb B2 * A_in A2) s 0 = 0 := fun s => by
          simp only [Matrix.mul_apply, A_in, Matrix.of_apply]
          exact Finset.sum_eq_zero fun k _ => by simp
        have hBA_eq : π_W (B_emb B2 * A_in A2) = B2 * A2 := by
          ext r j
          change (B_emb B2 * A_in A2) r j.succ - ∑ q : J_C_sub, (∑ s : Fin 3, (B_emb B2 * A_in A2) s 0 * c_dual q s) * _ = (B2 * A2) r j
          have hz : (∑ q : J_C_sub, (∑ s : Fin 3, (B_emb B2 * A_in A2) s 0 * c_dual q s) * alg.W q.1.1.1 r j.succ) = 0 :=
            Finset.sum_eq_zero fun q _ => by rw [Finset.sum_eq_zero (fun s _ => by rw [hBA_col0 s, zero_mul]), zero_mul]
          rw [hz, sub_zero]; simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, B_emb, A_in, Matrix.of_apply]
          simp [Fin.succ_ne_zero]
        rw [← hBA_eq, alg.exact_formula (A_in A2) (B_emb B2)]; change π_W (∑ i : I, _) = _
        rw [map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J)]
        have h0_I : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
            π_W ((trace (alg.U i * A_in A2) * trace (alg.V i * B_emb B2)) • alg.W i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hiI : i ∈ I_set := not_not.mp (Finset.mem_filter.mp hi).2
            rw [hU_kill i hiI A2, zero_mul, zero_smul, map_zero]
        rw [h0_I, add_zero]
        have h_J : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ J),
            π_W ((trace (alg.U i * A_in A2) * trace (alg.V i * B_emb B2)) • alg.W i)) =
            ∑ l : J, (trace (alg.U l.1 * A_in A2) * trace (alg.V l.1 * B_emb B2)) • π_W (alg.W l.1) :=
          (Finset.sum_bij (fun l _ => l.1) (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
            fun l _ => (map_smul π_W _ _).symm).symm
        rw [h_J, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : J => l ∉ J_B ∧ l ∉ J_C)]
        have h0_JBJC : (∑ l ∈ Finset.univ.filter (fun l : J => ¬ (l ∉ J_B ∧ l ∉ J_C)),
            (trace (alg.U l.1 * A_in A2) * trace (alg.V l.1 * B_emb B2)) • π_W (alg.W l.1)) = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hnot := (Finset.mem_filter.mp hl).2; rw [not_and_or, not_not, not_not] at hnot
            rcases hnot with hlB | hlC
            · rw [hB_kill_JB ⟨l, hlB⟩ B2, mul_zero, zero_smul]
            · rcases Finset.mem_image.mp hlC with ⟨q, hq, hql⟩
              rw [hW_kill_JC ⟨q, hq⟩ l hql.symm, smul_zero]
        rw [h0_JBJC, add_zero]
        refine (Finset.sum_bij (fun l _ => l.1) (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          fun l _ => ?_).symm
        have hU' : trace (U' l * A2) = trace (alg.U l.1.1 * A_in A2) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, U', A_in, Matrix.of_apply,
            Fin.sum_univ_three, Fin.sum_univ_two]
          norm_num
        rw [hU', hV'_tr l B2] }
  have h11 := alg223.length_22n_ge_ceil
  norm_num at h11
  have hcard_J : Fintype.card J = 21 - I_set.ncard := by
    have hs := I_set.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card, hl] at hs
    change I_set.ncard + J.ncard = 21 at hs
    rw [← Set.fintypeCard_eq_ncard J] at hs; omega
  have hcard_rem : Fintype.card J_rem + u + v = Fintype.card J := by
    have hJB_f : Finset.univ.filter (fun l : J => l ∈ J_B) = J_B := by ext l; simp
    have hJC_f : Finset.univ.filter (fun l : J => l ∈ J_C) = J_C := by ext l; simp
    have huni : J_B ∪ J_C ∪ Finset.univ.filter (fun l : J => l ∉ J_B ∧ l ∉ J_C) = Finset.univ := by
      ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : l ∈ J_B; left; left; exact h1; by_cases h2 : l ∈ J_C; left; right; exact h2; right; exact ⟨h1, h2⟩
    have hdisj2 : Disjoint (J_B ∪ J_C) (Finset.univ.filter (fun l : J => l ∉ J_B ∧ l ∉ J_C)) :=
      Finset.disjoint_left.mpr fun l h1 h2 => by
        rcases Finset.mem_union.mp h1 with hB | hC
        · exact (Finset.mem_filter.mp h2).2.1 hB
        · exact (Finset.mem_filter.mp h2).2.2 hC
    have hc := Finset.card_union_of_disjoint hdisj2
    have hc1 := Finset.card_union_of_disjoint hJC_disj
    rw [huni, Finset.card_univ, hc1, hJB_card, hJC_card_eq, ← Fintype.card_subtype] at hc
    change Fintype.card J = u + v + Fintype.card J_rem at hc; omega
  omega

lemma pair_col_elim_false_ep [UpstreamW64Capacities K I] (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (μ : I → K) (i₀ : I) (hμ0 : μ i₀ ≠ 0)
    (hsum0 : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      (∑ i : I, μ i * (trace (alg.U i * A) * trace (alg.V i * B))) = 0) : False := by
  let I' := {i : I // i ≠ i₀}
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I' := {
    U := fun i => alg.U i.1, V := fun i => alg.V i.1
    W := fun i => alg.W i.1 - (μ i.1 * (μ i₀)⁻¹) • alg.W i₀
    exact_formula := fun A B => by
      have hsub : trace (alg.U i₀ * A) * trace (alg.V i₀ * B) =
          -∑ i : I', (μ i.1 * (μ i₀)⁻¹) * (trace (alg.U i.1 * A) * trace (alg.V i.1 * B)) := by
        have h0 := hsum0 A B
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h0
        have h1 := eq_neg_of_add_eq_zero_left h0
        calc trace (alg.U i₀ * A) * trace (alg.V i₀ * B)
            = (μ i₀)⁻¹ * (μ i₀ * (trace (alg.U i₀ * A) * trace (alg.V i₀ * B))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hμ0, one_mul]
          _ = -∑ i ∈ Finset.univ.erase i₀, (μ i * (μ i₀)⁻¹) * (trace (alg.U i * A) * trace (alg.V i * B)) := by
              rw [h1, mul_neg, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
          _ = -∑ i : I', (μ i.1 * (μ i₀)⁻¹) * (trace (alg.U i.1 * A) * trace (alg.V i.1 * B)) := by
              congr 1; exact Finset.sum_subtype (Finset.univ.erase i₀) (fun _ => by simp [I']) _
      have hf := alg.exact_formula A B
      change B * A = ∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i at hf
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hsub, neg_smul, Finset.sum_smul] at hf
      change B * A = ∑ i : I', (trace (alg.U i.1 * A) * trace (alg.V i.1 * B)) •
        (alg.W i.1 - (μ i.1 * (μ i₀)⁻¹) • alg.W i₀)
      rw [hf, Finset.sum_subtype (Finset.univ.erase i₀) (fun _ => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _)))
        (fun i => (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i), add_comm, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_sub, sub_eq_add_neg]; congr 2; rw [smul_smul]; congr 1; ring }
  have h21 : 21 ≤ Fintype.card I' :=
    UpstreamW64Capacities.sub_one_length_ge_twenty_one (K := K) (I := I) i₀ alg'
  have h20 : Fintype.card I' = 20 := by
    have hsp := Fintype.card_subtype_compl (fun i : I => i = i₀)
    have hu : Fintype.card {x : I // x = i₀} = 1 := Fintype.card_unique
    change Fintype.card I' = Fintype.card I - Fintype.card {x : I // x = i₀} at hsp
    rw [hl, hu] at hsp; exact hsp
  rw [h20] at h21
  omega

end SpectralDiagAndCrossBudgetsAux

end MMRank.ExactAlgorithm
