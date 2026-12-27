import Cap.PhysicalPlaneCapacitySeven
import Cap.WP1B_CommonRow8Exclusion

set_option autoImplicit false




set_option autoImplicit false

open MMRank Matrix Module
open scoped Classical BigOperators

namespace MMRank.ExactAlgorithm

universe uK

section CommonHelpersAndField1

variable {K I : Type*} [Field K] [Fintype I]

lemma trace_vecMulVec_mul_right_w7 {P Q : Type*} [Fintype P] [Fintype Q]
    (y : P → K) (f : Q → K) (M : Matrix Q P K) :
    trace (vecMulVec y f * M) = f ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma trace_mul_vecMulVec_w7 {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q K) (y : Q → K) (x₀ : P → K) :
    trace (M * vecMulVec y x₀) = x₀ ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma dotProduct_mulVec_eq_vecMul_w7 {P Q : Type*} [Fintype P] [Fintype Q]
    (x₀ : P → K) (M : Matrix P Q K) (y : Q → K) :
    x₀ ⬝ᵥ (M *ᵥ y) = (x₀ ᵥ* M) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma vecMulVec_mul_matrix_w7 {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S]
    (b : S → K) (x₀ : P → K) (C : Matrix P Q K) :
    vecMulVec b x₀ * C = vecMulVec b (x₀ ᵥ* C) := by
  ext s q
  simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Matrix.vecMul, dotProduct,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

lemma matrix_mul_vecMulVec_w7 {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S]
    (B : Matrix S Q K) (y : Q → K) (x₀ : P → K) :
    B * vecMulVec y x₀ = vecMulVec (B *ᵥ y) x₀ := by
  ext s p
  simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

lemma trace_vecMulVec_w7 {S : Type*} [Fintype S] (a b : S → K) :
    trace (vecMulVec a b) = a ⬝ᵥ b := by
  simp [Matrix.trace, vecMulVec, dotProduct]

lemma vecMul_vecMulVec_w7 {P Q : Type*} [Fintype P] [Fintype Q]
    (x₀ x : P → K) (f : Q → K) :
    x₀ ᵥ* vecMulVec x f = (x₀ ⬝ᵥ x) • f := by
  ext q
  simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma mulVec_vecMulVec_w7 {P Q : Type*} [Fintype P] [Fintype Q]
    (x : P → K) (f z : Q → K) :
    vecMulVec x f *ᵥ z = (f ⬝ᵥ z) • x := by
  ext p
  simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma trace_repr_fin3_w7
    (φ : Matrix (Fin 3) (Fin 3) K →ₗ[K] K) :
    ∃ M : Matrix (Fin 3) (Fin 3) K, ∀ X : Matrix (Fin 3) (Fin 3) K, trace (X * M) = φ X := by
  refine ⟨Matrix.of fun r c => φ (Matrix.single c r (1 : K)), fun X => ?_⟩
  have hX : X = ∑ c : Fin 3, ∑ r : Fin 3, X c r • Matrix.single c r (1 : K) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_three]
  conv_rhs => rw [hX, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]

lemma mem_of_trace_dual_annihilates_w7
    (U : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (M : Matrix (Fin 3) (Fin 3) K)
    (h : ∀ B : Matrix (Fin 3) (Fin 3) K, (∀ X ∈ U, trace (X * B) = 0) → trace (M * B) = 0) :
    M ∈ U := by
  by_contra hnot
  let qU := U.mkQ
  have hqM : qU M ≠ 0 := fun hz => hnot ((Submodule.Quotient.mk_eq_zero U).mp hz)
  have ⟨ψ, hψ⟩ : ∃ ψ : (Matrix (Fin 3) (Fin 3) K ⧸ U) →ₗ[K] K, ψ (qU M) ≠ 0 := by
    let f0 : Submodule.span K {qU M} →ₗ[K] K :=
      (LinearEquiv.toSpanNonzeroSingleton K _ (qU M) hqM).symm.toLinearMap
    obtain ⟨ψ, hψ_ext⟩ := f0.exists_extend
    refine ⟨ψ, fun hz => ?_⟩
    have h1 : ψ (qU M) = 1 := by
      have h0 := LinearMap.congr_fun hψ_ext ⟨qU M, Submodule.mem_span_singleton_self _⟩
      change ψ (qU M) = (LinearEquiv.toSpanNonzeroSingleton K _ (qU M) hqM).symm ⟨qU M, _⟩ at h0
      rw [h0]
      exact (LinearEquiv.toSpanNonzeroSingleton K _ (qU M) hqM).symm_apply_eq.mpr (by ext; simp)
    exact one_ne_zero (h1.symm.trans hz)
  let φ : Matrix (Fin 3) (Fin 3) K →ₗ[K] K := ψ.comp qU
  obtain ⟨B, hB⟩ := trace_repr_fin3_w7 φ
  have hBU : ∀ X ∈ U, trace (X * B) = 0 := fun X hX => by
    rw [hB]; change ψ (Submodule.Quotient.mk X) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hX, map_zero]
  have hMB := h B hBU
  rw [hB] at hMB
  exact hψ hMB

/-- **Field 1 (`RemainingEightPlaneExteriorSubleaves.common_row_excluded`)**:
    direct wrapper around `WP1B_CommonRow8Exclusion.eight_plane_common_row_excluded`. -/
theorem eight_plane_common_row_field [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hH1 : finrank K (alg.toCoefficients.supportedTestImage G) ≤ 1) :
    False := by
  have hT2 : finrank K (alg.toCoefficients.supportedTests G) = 2 :=
    alg.eight_plane_supported_tests_dimension_two hl F hF G hG8 hGF
  have hG_eq : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} = G := by
    ext i
    have h1 := Set.eq_of_subset_of_ncard_le (s := G)
      (t := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) hGF
      (by have := plane_card_le_eight_unconditional alg hl F hF; omega)
    exact Set.ext_iff.mp h1.symm i
  have hG8' : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 8 := by
    rw [hG_eq]; exact hG8
  have hT2' : finrank K (alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) = 2 := by
    rw [hG_eq]; exact hT2
  by_cases hH0 : alg.toCoefficients.supportedTestImage G = ⊥
  · have hT0 : alg.toCoefficients.supportedTests G = ⊥ := by
      rw [eq_bot_iff]; rintro C hC; ext r c
      have hr : C.vecMulLinear (Pi.single r (1 : K)) ∈ alg.toCoefficients.supportedTestImage G :=
        le_iSup (fun D : alg.toCoefficients.supportedTests G => D.val.vecMulLinear.range)
          ⟨C, hC⟩ ⟨Pi.single r 1, rfl⟩
      rw [hH0, Submodule.mem_bot] at hr
      have hc := congrFun hr c
      simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using hc
    rw [hT0, finrank_bot] at hT2; omega
  · obtain ⟨s, hs_mem, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH0
    have hH_eq1 : finrank K (alg.toCoefficients.supportedTestImage G) = 1 := by
      have hpos : 0 < finrank K (alg.toCoefficients.supportedTestImage G) :=
        Nat.pos_of_ne_zero fun hz => hH0 (Submodule.finrank_eq_zero.mp hz)
      omega
    have hH_span : alg.toCoefficients.supportedTestImage G = Submodule.span K {s} :=
      eq_span_singleton_of_mem_of_finrank_eq_one hH_eq1 hs_mem hs_ne
    let φF : F →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
      { toFun := fun v => vecMulVec v.1 s
        map_add' := fun u v => by ext a b; simp [vecMulVec, add_mul]
        map_smul' := fun c v => by ext a b; simp [vecMulVec, smul_eq_mul, mul_assoc] }
    have hφ_inj : Function.Injective φF := fun u v heq => by
      obtain ⟨c0, hc0⟩ := Function.ne_iff.mp hs_ne
      apply Subtype.ext; ext a
      exact mul_right_cancel₀ hc0 (by simpa [φF, vecMulVec] using congrFun (congrFun heq a) c0)
    have hT_le_rng : alg.toCoefficients.supportedTests G ≤ φF.range := by
      intro C hC
      have hC_cols : C.transpose ∈ matricesInto (S := Fin 3) F :=
        alg.supportedTests_columns F G hGF ⟨C, hC⟩
      have hC_rows : C ∈ matricesInto (S := Fin 3) (Submodule.span K {s}) := by
        rw [← hH_span, mem_matricesInto]
        rintro _ ⟨r, rfl⟩
        exact le_iSup (fun D : alg.toCoefficients.supportedTests G => D.val.vecMulLinear.range)
          ⟨C, hC⟩ ⟨r, rfl⟩
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hs_ne
      let u_fn : Fin 3 → K := fun a => C a c₀ * (s c₀)⁻¹
      have hC_eq : C = vecMulVec u_fn s := by
        ext a b
        have ha : C.vecMulLinear (Pi.single a 1) ∈ Submodule.span K ({s} : Set (Fin 3 → K)) :=
          (mem_matricesInto _ C).mp hC_rows ⟨Pi.single a 1, rfl⟩
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp ha
        have hrow_a : ∀ j : Fin 3, C a j = k * s j := fun j => by
          have hj := congrFun hk j
          simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul] using hj.symm
        calc C a b = k * s b := hrow_a b
          _ = (C a c₀ * (s c₀)⁻¹) * s b := by
              rw [hrow_a c₀, mul_inv_cancel_right₀ hc₀ k]
      have hu_mem : u_fn ∈ F := by
        have hcol0 : Pi.single c₀ (1 : K) ᵥ* C.transpose ∈ F :=
          (mem_matricesInto F C.transpose).mp hC_cols ⟨Pi.single c₀ 1, rfl⟩
        have heq_u : u_fn = (s c₀)⁻¹ • (Pi.single c₀ (1 : K) ᵥ* C.transpose) := by
          ext a
          simp [u_fn, Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.transpose_apply, smul_eq_mul, mul_comm]
        rw [heq_u]
        exact F.smul_mem _ hcol0
      exact ⟨⟨u_fn, hu_mem⟩, hC_eq.symm⟩
    have hrng_eq : alg.toCoefficients.supportedTests G = φF.range := by
      refine Submodule.eq_of_le_of_finrank_eq hT_le_rng ?_
      rw [hT2, LinearMap.finrank_range_of_inj hφ_inj, hF]
    have hT_cr : ∀ v ∈ F, vecMulVec v s ∈
        alg.toCoefficients.supportedTests {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} := by
      intro v hv
      rw [hG_eq, hrng_eq]
      exact ⟨⟨v, hv⟩, rfl⟩
    exact alg.eight_plane_common_row_excluded hl F hF s hs_ne hG8' hT2' hT_cr

end CommonHelpersAndField1

section SpectralSplitLocal

variable {K : Type uK} [Field K] [DecidableEq K]

private noncomputable def stepSepOpW7 {J : Type*}
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) : (J → K) →ₗ[K] (J → K) :=
  if hgh : g = h then LinearMap.id
  else
    let r := Classical.choose (Function.ne_iff.mp hgh)
    (g r - h r)⁻¹ • (sevenPlaneDiagOp α (Pi.single r (1 : K)) - h r • LinearMap.id)

private lemma stepSepOpW7_invariant {J : Type*}
    (α : J → (Fin 3 → K)) (S : Submodule K (J → K))
    (hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOp α y s ∈ S)
    (g h : Fin 3 → K) (s : J → K) (hs : s ∈ S) :
    stepSepOpW7 α g h s ∈ S := by
  unfold stepSepOpW7
  by_cases hgh : g = h
  · simp [hgh, hs]
  · simp only [hgh, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
    exact S.smul_mem _ (S.sub_mem (hinv _ s hs) (S.smul_mem _ hs))

private lemma stepSepOpW7_eq_self_at {J : Type*}
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J) (hj : α j = g) :
    stepSepOpW7 α g h c j = c j := by
  unfold stepSepOpW7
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

private lemma stepSepOpW7_eq_zero_at {J : Type*}
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J)
    (hj : α j = h) (hgh : g ≠ h) :
    stepSepOpW7 α g h c j = 0 := by
  unfold stepSepOpW7
  simp only [hgh, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  set r := Classical.choose (Function.ne_iff.mp hgh)
  have hdot : α j ⬝ᵥ (Pi.single r (1 : K) : Fin 3 → K) = h r := by
    rw [hj, dotProduct_comm, single_dotProduct, one_mul]
  change (g r - h r)⁻¹ * ((α j ⬝ᵥ Pi.single r (1 : K)) * c j - h r * c j) = 0
  rw [hdot, sub_self, mul_zero]

private lemma stepSepOpW7_preserves_zero {J : Type*}
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J) (hc : c j = 0) :
    stepSepOpW7 α g h c j = 0 := by
  unfold stepSepOpW7
  by_cases hgh : g = h
  · simp [hgh, hc]
  · simp [hgh, sevenPlaneDiagOp, hc]

private noncomputable def applyStepListW7 {J : Type*}
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) : List (Fin 3 → K) → (J → K) →ₗ[K] (J → K)
  | [] => LinearMap.id
  | h :: hs => (stepSepOpW7 α g h).comp (applyStepListW7 α g hs)

private lemma applyStepListW7_invariant {J : Type*}
    (α : J → (Fin 3 → K)) (S : Submodule K (J → K))
    (hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOp α y s ∈ S)
    (g : Fin 3 → K) : ∀ hs : List (Fin 3 → K), ∀ s ∈ S, applyStepListW7 α g hs s ∈ S
  | [], _s, hs => hs
  | h :: hs, s, hsS =>
      stepSepOpW7_invariant α S hinv g h _ (applyStepListW7_invariant α S hinv g hs s hsS)

private lemma applyStepListW7_eq_self_at {J : Type*}
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J) (hj : α j = g) :
    ∀ hs : List (Fin 3 → K), applyStepListW7 α g hs c j = c j
  | [] => rfl
  | h :: hs => by
      change stepSepOpW7 α g h (applyStepListW7 α g hs c) j = c j
      rw [stepSepOpW7_eq_self_at α g h _ j hj, applyStepListW7_eq_self_at α g c j hj hs]

private lemma applyStepListW7_eq_zero_at {J : Type*}
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J)
    (hneq : g ≠ α j) : ∀ hs : List (Fin 3 → K), α j ∈ hs → applyStepListW7 α g hs c j = 0
  | [], hmem => False.elim (List.not_mem_nil hmem)
  | h :: hs, hmem => by
      change stepSepOpW7 α g h (applyStepListW7 α g hs c) j = 0
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact stepSepOpW7_eq_zero_at α g (α j) _ j rfl hneq
      · exact stepSepOpW7_preserves_zero α g h _ j (applyStepListW7_eq_zero_at α g c j hneq hs htail)

private lemma applyStepListW7_preserves_zero {J : Type*}
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J) (hc : c j = 0) :
    ∀ hs : List (Fin 3 → K), applyStepListW7 α g hs c j = 0
  | [] => hc
  | h :: hs =>
      stepSepOpW7_preserves_zero α g h _ j (applyStepListW7_preserves_zero α g c j hc hs)

end SpectralSplitLocal

section ExteriorSpectralGroupingInfrastructure

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Reusable `13`-term exterior spectral grouping for ANY regular `8`-label column plane
    `G ⊆ F ⊗ Y*` (`finrank T_G = 2`, `finrank H_G = 2`, `finrank col_G = 2`). -/
structure EightPlaneRegularExtData
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (G : Set I) where
  x₀_orth : Fin 3 → K
  hx₀_orth_ne : x₀_orth ≠ 0
  hx₀_orth_mem : x₀_orth ∈ coordinateOrthogonal F
  y₀ : Fin 3 → K
  α : I → (Fin 3 → K)
  hy₀ : ∀ j ∈ Gᶜ, α j ⬝ᵥ y₀ = 1
  hα_eq : ∀ j ∈ Gᶜ, ∃ c : K, c ≠ 0 ∧ x₀_orth ᵥ* alg.U j = c • α j
  S : Submodule K ((Gᶜ : Set I) → K)
  hS_eq_B : S = (sevenPlaneMapB alg Gᶜ).ker
  hS_eq_E : S = (sevenPlaneExtMapE alg α Gᶜ).ker
  hS_dim4 : finrank K S = 4
  qMap_cod : oldOutSubspace x₀_orth →ₗ[K] S
  σ : S →ₗ[K] oldOutSubspace x₀_orth
  hqσ : qMap_cod.comp σ = LinearMap.id
  hq_eval : ∀ (C : oldOutSubspace x₀_orth) (j : (Gᶜ : Set I)),
    ((qMap_cod C).1 : (Gᶜ : Set I) → K) j =
      ((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y₀) * trace (alg.W j.1 * C.1)
  hker_q : qMap_cod.ker.map (oldOutSubspace x₀_orth).subtype = alg.toCoefficients.supportedTests G
  G_idx : Type uK
  [instFintype : Fintype G_idx]
  dirs : G_idx → Fin 3 → K
  hdirs_inj : Function.Injective dirs
  hdirs_cov : ∀ j : (Gᶜ : Set I), ∃ g : G_idx, α j.1 = dirs g
  hdirs_nonempty : ∀ g : G_idx, ∃ j : (Gᶜ : Set I), α j.1 = dirs g
  K_g : G_idx → Submodule K S
  proj : ∀ g : G_idx, S →ₗ[K] K_g g
  hsupp : ∀ (g : G_idx) (y : K_g g) (j : (Gᶜ : Set I)), α j.1 ≠ dirs g → (y.1 : (Gᶜ : Set I) → K) j = 0
  hproj_sum : ∀ s : S, (∑ g : G_idx, (proj g s : S)) = s
  hproj_self : ∀ (g : G_idx) (y : K_g g), proj g y.1 = y
  hproj_orth : ∀ (g h : G_idx), g ≠ h → ∀ (y : K_g h), proj g y.1 = 0
  B_g : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K)
  hBg_def : ∀ g : G_idx, B_g g =
    Submodule.span K (Set.range fun j : {j : (Gᶜ : Set I) // α j.1 = dirs g} => alg.V j.1.1)
  r : G_idx → ℕ
  hr_def : ∀ g : G_idx, r g = finrank K (B_g g)
  hr_le3 : ∀ g : G_idx, r g ≤ 3
  hB_direct : ∀ S_sub : Finset G_idx, (∑ g ∈ S_sub, r g) = finrank K ↥(⨆ g ∈ S_sub, B_g g)
  hB_top : (⨆ g : G_idx, B_g g) = ⊤
  hr_sum9 : (∑ g : G_idx, r g) = 9
  g_set : G_idx → Set I
  hg_def : ∀ g : G_idx, g_set g = {i : I | ∃ _ : i ∈ Gᶜ, α i = dirs g}
  hg_disj : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (g_set g₁) (g_set g₂)
  hg_size : ∀ g, (g_set g).ncard = r g + finrank K (K_g g)
  P_g : ∀ g : G_idx, Matrix (Fin 3) (Fin 3) K →ₗ[K] B_g g
  L_g : ∀ g : G_idx, (Fin 3 → K) →ₗ[K] B_g g
  hPg_self : ∀ (g : G_idx) (M : Matrix (Fin 3) (Fin 3) K) (hM : M ∈ B_g g), P_g g M = ⟨M, hM⟩
  hPg_orth : ∀ (g h : G_idx), g ≠ h → ∀ M ∈ B_g h, P_g g M = 0
  hPg_factor : ∀ (g : G_idx) (y f : Fin 3 → K),
    P_g g (vecMulVec y f) = (dirs g ⬝ᵥ y) • L_g g f
  hLg_surj : ∀ g : G_idx, Function.Surjective (L_g g)
  hRg3_orth : ∀ (G_full : G_idx), r G_full = 3 →
    ∀ j ∈ Gᶜ, α j ≠ dirs G_full →
      (alg.V j).transpose ∈ matricesInto (S := Fin 3) (coordinateHyperplane (dirs G_full))
  D_dual : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K)
  hD_dim : ∀ g : G_idx, finrank K (D_dual g) = r g
  hD_disj : ∀ S_sub : Finset G_idx, finrank K ↥(⨆ g : S_sub, D_dual g.1) = ∑ g : S_sub, finrank K (D_dual g.1)
  hD_orth : ∀ g₁ g₂ : G_idx, g₁ ≠ g₂ → ∀ M ∈ D_dual g₁, ∀ b ∈ B_g g₂, trace (M.transpose * b) = 0
  hD_in_L : ∀ (g : G_idx) (L_sub : Submodule K (Fin 3 → K)),
    dirs g ∈ L_sub → ∀ M ∈ D_dual g, M.transpose ∈ matricesInto (S := Fin 3) L_sub

attribute [instance] EightPlaneRegularExtData.instFintype

set_option maxHeartbeats 2000000 in
/-- Master builder for `EightPlaneRegularExtData` on any regular `8`-label plane over `[Infinite K]`. -/
noncomputable def buildEightPlaneRegularExtData [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    EightPlaneRegularExtData alg F G := by
  classical
  have hG_eq : G = {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} :=
    Set.eq_of_subset_of_ncard_le hGF ((plane_card_le_eight_unconditional alg hl F hF).trans hG8.symm.le)
  let J : Set I := Gᶜ
  have horthF : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  let hex_orth := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal F ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horthF; omega)
  let x₀_orth : Fin 3 → K := Classical.choose hex_orth
  have hx₀_orth_mem : x₀_orth ∈ coordinateOrthogonal F := (Classical.choose_spec hex_orth).1
  have hx₀_orth_ne : x₀_orth ≠ 0 := (Classical.choose_spec hex_orth).2
  have hx₀_U : ∀ i ∈ G, x₀_orth ᵥ* alg.U i = 0 := fun i hi => by
    ext c
    have hcol : Pi.single c (1 : K) ᵥ* (alg.U i).transpose ∈ F :=
      (mem_matricesInto F _).mp (hGF i hi) ⟨Pi.single c 1, rfl⟩
    have hd := hx₀_orth_mem _ hcol
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.transpose_apply, mul_comm] using hd
  have hα_raw_ne : ∀ j : J, x₀_orth ᵥ* alg.U j.1 ≠ 0 := fun j hz => by
    have hj_not : j.1 ∉ G := j.2
    rw [hG_eq] at hj_not
    apply hj_not
    change (alg.U j.1).transpose ∈ matricesInto (S := Fin 3) F
    rw [mem_matricesInto]
    rintro _ ⟨y, rfl⟩
    rw [← coordinateOrthogonal_involutive F]
    intro w hw
    rw [eq_span_singleton_of_mem_of_finrank_eq_one horthF hx₀_orth_mem hx₀_orth_ne] at hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change (c • x₀_orth) ⬝ᵥ ((alg.U j.1).transpose.vecMulLinear y) = 0
    have h0 : x₀_orth ⬝ᵥ ((alg.U j.1).transpose.vecMulLinear y) = (x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y := by
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.transpose_apply, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [smul_dotProduct, smul_eq_mul, h0, hz, zero_dotProduct, mul_zero]
  let evalForm : J → (Fin 3 → K) →ₗ[K] K := fun j =>
    { toFun := fun y => (x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y
      map_add' := dotProduct_add _
      map_smul' := fun r y => dotProduct_smul r _ y }
  let hex_y₀ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K (Fin 3 → K)) evalForm fun j => by
      obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (x₀_orth ᵥ* alg.U j.1) (hα_raw_ne j)
      exact ⟨y, Submodule.mem_top, by
        change (x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y ≠ 0; rw [dotProduct_comm, hy]; exact one_ne_zero⟩
  let y₀ : Fin 3 → K := Classical.choose hex_y₀
  have hy₀_nz : ∀ j : J, evalForm j y₀ ≠ 0 := (Classical.choose_spec hex_y₀).2
  let α : I → (Fin 3 → K) := fun i =>
    if i ∈ J then (((x₀_orth ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x₀_orth ᵥ* alg.U i) else 0
  have hy₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1 := fun j hj => by
    simp only [α, hj, ↓reduceIte, smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ (hy₀_nz ⟨j, hj⟩)
  have hα_eq : ∀ j ∈ J, ∃ c : K, c ≠ 0 ∧ x₀_orth ᵥ* alg.U j = c • α j := fun j hj => by
    have hnz : (x₀_orth ᵥ* alg.U j) ⬝ᵥ y₀ ≠ 0 := hy₀_nz ⟨j, hj⟩
    refine ⟨(x₀_orth ᵥ* alg.U j) ⬝ᵥ y₀, hnz, ?_⟩
    simp only [α, hj, ↓reduceIte, smul_smul, mul_inv_cancel₀ hnz, one_smul]
  have hB9 : finrank K (sevenPlaneMapB alg J).range = 9 := by
    have hcongr : ∀ S₁ S₂ : Set I, S₁ = S₂ →
        finrank K (sevenPlaneMapB alg S₁).range = finrank K (sevenPlaneMapB alg S₂).range :=
      fun _ _ h => by subst h; rfl
    exact (hcongr J {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}ᶜ (congrArg compl hG_eq)).trans
      (alg.seven_plane_mapB_range_eq_nine F hF)
  have hJ13 : Fintype.card J = 13 := by
    rw [Set.fintypeCard_eq_ncard]
    have hs := Set.ncard_add_ncard_compl G
    rw [hG8, Nat.card_eq_fintype_card, hl] at hs
    change 8 + J.ncard = 21 at hs; omega
  let S := (sevenPlaneMapB alg J).ker
  have hKB4 : finrank K S = 4 := by
    have hd := (sevenPlaneMapB alg J).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, hJ13, hB9] at hd
    change 9 + finrank K S = 13 at hd; omega
  have hT2 : finrank K (alg.toCoefficients.supportedTests G) = 2 :=
    alg.plane_supportedTests_dim_eq_two_of_card_eq_eight hl F hF G hG8 hGF
  obtain ⟨hCold6, hT_le_Cold⟩ : finrank K (oldOutSubspace x₀_orth) = 6 ∧
      alg.toCoefficients.supportedTests G ≤ oldOutSubspace x₀_orth := by
    have h := alg.seven_plane_old_output_subspace_le F x₀_orth hx₀_orth_ne hx₀_orth_mem
    rwa [← hG_eq] at h
  let qMap : oldOutSubspace x₀_orth →ₗ[K] (J → K) :=
    { toFun := fun C j => ((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y₀) * trace (alg.W j.1 * C.1)
      map_add' := fun _ _ => by ext j; simp [trace_add, mul_add]
      map_smul' := fun _ _ => by ext j; simp [trace_smul, smul_eq_mul]; ring }
  have hQ_le_E : qMap.range ≤ (sevenPlaneExtMapE alg α J).ker := by
    rintro _ ⟨C, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro y; ext r c
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.single c r (1 : K)
    have hBtr : ∀ M : Matrix (Fin 3) (Fin 3) K, trace (M * B) = M r c := fun M => by
      fin_cases r <;> fin_cases c <;>
        simp [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
    rw [← hBtr ((sevenPlaneExtMapE alg α J (qMap C)) y)]
    have he := congrArg (fun M => trace (M * C.1)) (alg.exact_formula (vecMulVec y x₀_orth) B)
    have hlhs0 : trace ((B * vecMulVec y x₀_orth) * C.1) = 0 := by
      have hm : (B * vecMulVec y x₀_orth) * C.1 = vecMulVec (B *ᵥ y) (x₀_orth ᵥ* C.1) := by
        rw [matrix_mul_vecMulVec_w7, vecMulVec_mul_matrix_w7]
      rw [hm, C.2]; simp [Matrix.trace, vecMulVec]
    rw [hlhs0, Coefficients.evaluate, Matrix.sum_mul, trace_sum] at he
    have hrest : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
        trace (((trace (alg.U i * vecMulVec y x₀_orth) * trace (alg.V i * B)) • alg.W i) * C.1)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiG : i ∈ G := not_not.mp (Finset.mem_filter.mp hi).2
        rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, hx₀_U i hiG, zero_dotProduct]
        simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J), hrest, add_zero] at he
    have hsumJ : (∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀_orth) * trace (alg.V j.1 * B)) *
        trace (alg.W j.1 * C.1)) = 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ J)) (p := fun i => i ∈ J) (fun _ => by simp)
        (fun i => (trace (alg.U i * vecMulVec y x₀_orth) * trace (alg.V i * B)) * trace (alg.W i * C.1))]
      simpa [Matrix.smul_mul, trace_smul, smul_eq_mul] using he.symm
    have hEeq : trace (((sevenPlaneExtMapE alg α J (qMap C)) y) * B) =
        ∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀_orth) * trace (alg.V j.1 * B)) *
          trace (alg.W j.1 * C.1) := by
      simp only [sevenPlaneExtMapE, Fintype.linearCombination_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, Finset.sum_apply, Matrix.sum_mul, trace_sum]
      refine Finset.sum_equiv (Equiv.refl J) (fun _ => by simp) fun j _ => ?_
      change trace ((qMap C j • ((α j.1 ⬝ᵥ y) • alg.V j.1)) * B) = _
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, qMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hαj : α j.1 = (((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) • (x₀_orth ᵥ* alg.U j.1) := if_pos j.2
      rw [hαj, smul_dotProduct, smul_eq_mul, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7]
      calc ((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y₀ * trace (alg.W j.1 * C.1)) *
            ((((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹ * ((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y)) * trace (alg.V j.1 * B))
          = (((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y₀) * ((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) *
              (((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1)) := by ring
        _ = ((x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1) := by
            have hnz : (x₀_orth ᵥ* alg.U j.1) ⬝ᵥ y₀ ≠ 0 := hy₀_nz j
            rw [mul_inv_cancel₀ hnz, one_mul]
    rw [hEeq, hsumJ]; simp
  have hker_q_raw : qMap.ker.map (oldOutSubspace x₀_orth).subtype = alg.toCoefficients.supportedTests G := by
    ext C; constructor
    · rintro ⟨⟨C, hCold⟩, hk, rfl⟩; rw [Coefficients.mem_supportedTests]; intro j hjG
      exact (mul_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hk) ⟨j, hjG⟩)).resolve_left (hy₀_nz ⟨j, hjG⟩)
    · intro hC; refine ⟨⟨C, hT_le_Cold hC⟩, ?_, rfl⟩; ext j
      exact mul_eq_zero_of_right _ ((Coefficients.mem_supportedTests _ _ _).mp hC j.1 j.2)
  have hQ4 : finrank K qMap.range = 4 := by
    have hd := qMap.finrank_range_add_finrank_ker
    rw [← (oldOutSubspace x₀_orth).finrank_map_subtype_eq qMap.ker, hker_q_raw, hT2, hCold6] at hd; omega
  have hker_le_B : (sevenPlaneExtMapE alg α J).ker ≤ S :=
    seven_plane_ext_kernel_le_B_kernel alg α J y₀ hy₀
  have hq_eq_S : qMap.range = S :=
    Submodule.eq_of_le_of_finrank_eq (hQ_le_E.trans hker_le_B) (hQ4.trans hKB4.symm)
  have hE_eq_S : (sevenPlaneExtMapE alg α J).ker = S :=
    Submodule.eq_of_le_of_finrank_eq hker_le_B (by
      have h1 := Submodule.finrank_mono hQ_le_E
      have h2 := Submodule.finrank_mono hker_le_B
      omega)
  have hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ S :=
    fun y s hs => (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J s).mp (hE_eq_S.symm ▸ hs) y
  let G_idx : Type uK := ↥(Finset.univ.image (fun j : J => α j.1))
  let dirs : G_idx → Fin 3 → K := Subtype.val
  let L_dirs : List (Fin 3 → K) := (Finset.univ.image (fun j : J => α j.1)).toList
  have hL_mem : ∀ j : J, α j.1 ∈ L_dirs := fun j =>
    Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let K_g : G_idx → Submodule K S := fun g =>
    { carrier := {s : S | ∀ j : J, α j.1 ≠ dirs g → (s.1 : J → K) j = 0}
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r a ha j hj => by simp [ha j hj] }
  let proj : ∀ g : G_idx, S →ₗ[K] K_g g := fun g =>
    { toFun := fun s => ⟨⟨applyStepListW7 (fun j : J => α j.1) g.1 L_dirs s.1,
        applyStepListW7_invariant (fun j : J => α j.1) S hinv g.1 L_dirs s.1 s.2⟩,
        fun j hj => applyStepListW7_eq_zero_at (fun j : J => α j.1) g.1 s.1 j hj.symm L_dirs (hL_mem j)⟩
      map_add' := fun s₁ s₂ => by
        apply Subtype.ext; apply Subtype.ext
        change applyStepListW7 (fun j : J => α j.1) g.1 L_dirs (s₁.1 + s₂.1) = _
        rw [map_add]; rfl
      map_smul' := fun r s => by
        apply Subtype.ext; apply Subtype.ext
        change applyStepListW7 (fun j : J => α j.1) g.1 L_dirs (r • s.1) = _
        rw [map_smul]; rfl }
  have hdirs_inj : Function.Injective dirs := Subtype.val_injective
  have hdirs_cov : ∀ j : J, ∃ g : G_idx, α j.1 = dirs g := fun j =>
    ⟨⟨α j.1, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩, rfl⟩
  have hdirs_nonempty : ∀ g : G_idx, ∃ j : J, α j.1 = dirs g := fun g => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp g.2
    exact ⟨j, hj⟩
  have hsupp : ∀ (g : G_idx) (y : K_g g) (j : J), α j.1 ≠ dirs g → (y.1 : J → K) j = 0 :=
    fun _ y j hj => y.2 j hj
  have hproj_sum : ∀ s : S, (∑ g : G_idx, (proj g s : S)) = s := fun s => by
    apply Subtype.ext; ext j
    simp only [Submodule.coe_sum, Finset.sum_apply]
    obtain ⟨g₀, hg₀⟩ := hdirs_cov j
    rw [Finset.sum_eq_single g₀]
    · exact applyStepListW7_eq_self_at (fun j : J => α j.1) g₀.1 s.1 j hg₀ L_dirs
    · intro g _ hne
      have hneq : g.1 ≠ α j.1 := fun h => hne (Subtype.ext (h.trans hg₀))
      exact applyStepListW7_eq_zero_at (fun j : J => α j.1) g.1 s.1 j hneq L_dirs (hL_mem j)
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hproj_self : ∀ (g : G_idx) (y : K_g g), proj g y.1 = y := fun g y => by
    apply Subtype.ext; apply Subtype.ext; ext j
    change applyStepListW7 (fun j : J => α j.1) g.1 L_dirs y.1.1 j = y.1.1 j
    by_cases hj : α j.1 = g.1
    · exact applyStepListW7_eq_self_at (fun j : J => α j.1) g.1 y.1.1 j hj L_dirs
    · rw [applyStepListW7_eq_zero_at (fun j : J => α j.1) g.1 y.1.1 j (Ne.symm hj) L_dirs (hL_mem j),
        y.2 j hj]
  have hproj_orth : ∀ (g h : G_idx), g ≠ h → ∀ (y : K_g h), proj g y.1 = 0 := fun g h hgh y => by
    apply Subtype.ext; apply Subtype.ext; ext j
    change applyStepListW7 (fun j : J => α j.1) g.1 L_dirs y.1.1 j = 0
    by_cases hj : α j.1 = h.1
    · have hneq : g.1 ≠ α j.1 := fun heq => hgh (Subtype.ext (heq.trans hj))
      exact applyStepListW7_eq_zero_at (fun j : J => α j.1) g.1 y.1.1 j hneq L_dirs (hL_mem j)
    · exact applyStepListW7_preserves_zero (fun j : J => α j.1) g.1 y.1.1 j (y.2 j hj) L_dirs
  let qMap_cod : oldOutSubspace x₀_orth →ₗ[K] S := qMap.codRestrict S fun C => hq_eq_S ▸ ⟨C, rfl⟩
  have hq_surj : Function.Surjective qMap_cod := fun s => by
    obtain ⟨C, hC⟩ := (hq_eq_S.symm ▸ s.2 : s.1 ∈ qMap.range); exact ⟨C, Subtype.ext hC⟩
  let bS := Module.finBasis K S
  let σ : S →ₗ[K] oldOutSubspace x₀_orth := bS.constr K (fun k => (hq_surj (bS k)).choose)
  have hqσ : qMap_cod.comp σ = LinearMap.id := bS.ext fun k => by
    simpa [σ] using (hq_surj (bS k)).choose_spec
  have hker_q : qMap_cod.ker.map (oldOutSubspace x₀_orth).subtype = alg.toCoefficients.supportedTests G := by
    rw [← hker_q_raw]
    congr 1; ext C; simp [qMap_cod, LinearMap.mem_ker, Subtype.ext_iff]
  let B_g : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K) := fun g =>
    Submodule.span K (Set.range fun j : {j : J // α j.1 = dirs g} => alg.V j.1.1)
  let r : G_idx → ℕ := fun g => finrank K (B_g g)
  let mapBg : ∀ g : G_idx, ({j : J // α j.1 = dirs g} → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K := fun g =>
    { toFun := fun x => ∑ j : {j : J // α j.1 = dirs g}, x j • alg.V j.1.1
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have hBg_rng : ∀ g, (mapBg g).range = B_g g := fun g => by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, by simp [mapBg]⟩
  have hKg_equiv : ∀ g : G_idx, (mapBg g).ker ≃ₗ[K] K_g g := fun g => by
    let fKg : (mapBg g).ker →ₗ[K] K_g g :=
      { toFun := fun x => ⟨⟨fun j => if hj : α j.1 = dirs g then x.1 ⟨j, hj⟩ else 0, by
            rw [LinearMap.mem_ker]; ext a b
            have hx0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M a b) (LinearMap.mem_ker.mp x.2)
            simp only [sevenPlaneMapB, Fintype.linearCombination_apply, mapBg, LinearMap.coe_mk,
              AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hx0 ⊢
            have hgoal : ∀ (f₁ : Fintype J) (f₂ : Fintype {j : J // α j.1 = dirs g}),
                (∑ j ∈ @Finset.univ J f₁, (if h : α j.1 = dirs g then x.1 ⟨j, h⟩ else 0) * alg.V j.1 a b) =
                ∑ y ∈ @Finset.univ {j : J // α j.1 = dirs g} f₂, x.1 y * alg.V y.1.1 a b := fun f₁ f₂ => by
              symm
              exact Finset.sum_of_injOn (fun y : {j : J // α j.1 = dirs g} => y.1)
                (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => @Finset.mem_univ J f₁ _)
                (fun j _ hj => by simp [show ¬ α j.1 = dirs g from fun h => hj ⟨⟨j, h⟩, @Finset.mem_univ _ f₂ _, rfl⟩])
                (fun y _ => by simp [y.2])
            exact (hgoal _ _).trans hx0⟩,
          fun j hj => by dsimp; simp [hj]⟩
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (funext fun _ => by dsimp; split_ifs <;> simp))
        map_smul' := fun _ _ => Subtype.ext (Subtype.ext (funext fun _ => by dsimp; split_ifs <;> simp)) }
    refine LinearEquiv.ofBijective fKg ⟨fun x₁ x₂ heq => Subtype.ext (funext fun j => by
        have h := congrFun (congrArg (fun z : K_g g => (z.1 : J → K)) heq) j.1
        dsimp [fKg] at h; simpa [j.2] using h),
      fun y => ⟨⟨fun j => (y.1 : J → K) j.1, by
        rw [LinearMap.mem_ker]; ext a b
        have hy0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M a b) (LinearMap.mem_ker.mp y.1.2)
        simp only [sevenPlaneMapB, Fintype.linearCombination_apply, mapBg, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hy0 ⊢
        rw [← Finset.sum_subtype (Finset.univ.filter (fun j : J => α j.1 = dirs g))
          (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
          (fun j => (y.1 : J → K) j * alg.V j.1 a b)]
        have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g),
            (y.1 : J → K) j * alg.V j.1 a b) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hsupp g y j (Finset.mem_filter.mp hj).2, zero_mul]
        have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g)
          (fun j : J => (y.1 : J → K) j * alg.V j.1 a b)).symm
        rw [h0_not, add_zero] at hsp
        exact hsp.symm.trans ((Finset.sum_equiv (Equiv.refl J) (fun _ => by simp) (fun _ _ => rfl)).trans hy0)⟩,
        Subtype.ext (Subtype.ext (funext fun j => by
          dsimp [fKg]; split_ifs with h <;> [rfl; exact (hsupp g y j h).symm]))⟩⟩
  let g_set : G_idx → Set I := fun g => {i : I | ∃ _ : i ∈ J, α i = dirs g}
  have hg_disj : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (g_set g₁) (g_set g₂) := fun g₁ g₂ hne =>
    Set.disjoint_left.mpr fun i ⟨_, h1⟩ ⟨_, h2⟩ => hne (hdirs_inj (h1.symm.trans h2))
  have hg_size : ∀ g, (g_set g).ncard = r g + finrank K (K_g g) := fun g => by
    have hd := (mapBg g).finrank_range_add_finrank_ker
    rw [hBg_rng g, (hKg_equiv g).finrank_eq, Module.finrank_fintype_fun_eq_card] at hd
    have hbij_set : g_set g = Subtype.val '' ({j : J | α j.1 = dirs g} : Set J) := by
      ext i; constructor
      · rintro ⟨hj, hα⟩; exact ⟨⟨i, hj⟩, hα, rfl⟩
      · rintro ⟨⟨i, hj⟩, hα, rfl⟩; exact ⟨hj, hα⟩
    rw [hbij_set, Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.fintypeCard_eq_ncard]
    exact hd.symm
  have hB_direct : ∀ S_sub : Finset G_idx,
      (∑ g ∈ S_sub, r g) = finrank K ↥(⨆ g ∈ S_sub, B_g g) := by
    intro S_sub
    induction S_sub using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      have hbot : (⨆ g ∈ (∅ : Finset G_idx), B_g g) = ⊥ := by simp
      rw [hbot, finrank_bot]
    | @insert g₀ s hnot ih =>
      have hbi_ins : (⨆ g ∈ insert g₀ s, B_g g) = B_g g₀ ⊔ ⨆ g ∈ s, B_g g := by
        apply le_antisymm
        · exact iSup₂_le fun g hg => by
            rcases Finset.mem_insert.mp hg with rfl | hgs
            · exact le_sup_left
            · exact le_trans (le_iSup₂_of_le g hgs le_rfl) le_sup_right
        · exact sup_le (le_iSup₂_of_le g₀ (Finset.mem_insert_self g₀ s) le_rfl)
            (iSup₂_le fun g hgs => le_iSup₂_of_le g (Finset.mem_insert_of_mem hgs) le_rfl)
      rw [Finset.sum_insert hnot, ih, hbi_ins]
      have hinf : B_g g₀ ⊓ (⨆ g ∈ s, B_g g) = ⊥ := by
        rw [eq_bot_iff]; rintro M ⟨hgM, hsM⟩
        obtain ⟨x₁, hx₁⟩ := (hBg_rng g₀).symm ▸ hgM
        have hex2 : ∃ x₂ : J → K, (∀ j : J, α j.1 = dirs g₀ → x₂ j = 0) ∧
            (∑ j : J, x₂ j • alg.V j.1) = M := by
          clear hgM hx₁
          have hsub_span : (⨆ g ∈ s, B_g g) ≤
              Submodule.span K (Set.range fun j : {j : J // α j.1 ≠ dirs g₀} => alg.V j.1.1) := by
            refine iSup₂_le fun g hgs => ?_
            dsimp [B_g]; rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            exact Submodule.subset_span ⟨⟨j.1, fun h0 => hnot (hdirs_inj (j.2.symm.trans h0) ▸ hgs)⟩, rfl⟩
          have hm' := hsub_span hsM
          clear hsM hsub_span
          induction hm' using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨j, rfl⟩ := h
            exact ⟨Pi.single j.1 1, fun i hi => by
              simp [Pi.single_apply, show i ≠ j.1 from fun he => j.2 (he ▸ hi)], by simp⟩
          | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
          | add _ _ _ _ ih₁ ih₂ =>
            obtain ⟨y₁, hy₁, hs₁⟩ := ih₁; obtain ⟨y₂, hy₂, hs₂⟩ := ih₂
            exact ⟨y₁ + y₂, fun j hj => by simp [hy₁ j hj, hy₂ j hj],
              by simp [add_smul, Finset.sum_add_distrib, hs₁, hs₂]⟩
          | smul c _ _ ih_s =>
            obtain ⟨y, hy, hs⟩ := ih_s
            exact ⟨c • y, fun j hj => by simp [hy j hj], by
              rw [← hs, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [smul_smul]⟩
        obtain ⟨x₂, hx₂_0, hx₂_sum⟩ := hex2
        let x_tot : J → K := fun j => (if h : α j.1 = dirs g₀ then x₁ ⟨j, h⟩ else 0) - x₂ j
        have hx_ker : x_tot ∈ S := by
          rw [LinearMap.mem_ker]
          simp only [sevenPlaneMapB, Fintype.linearCombination_apply, x_tot, sub_smul,
            Finset.sum_sub_distrib, hx₂_sum]
          have heq : (∑ j : J, (if h : α j.1 = dirs g₀ then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = M := by
            have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g₀)
              (fun j : J => (if h : α j.1 = dirs g₀ then x₁ ⟨j, h⟩ else 0) • alg.V j.1)).symm
            have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g₀),
                (if h : α j.1 = dirs g₀ then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = 0 :=
              Finset.sum_eq_zero fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2, zero_smul]
            rw [hsp, h0_not, add_zero, ← hx₁]
            exact Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
              (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          have hgoal : (∑ j : J, (if h : α j.1 = dirs g₀ then x₁ ⟨j, h⟩ else 0) • alg.V j.1) - (∑ j : J, x₂ j • alg.V j.1) = 0 := by
            rw [heq, hx₂_sum, sub_self]
          convert hgoal using 2 <;> exact Finset.sum_equiv (Equiv.refl J) (fun _ => by simp) (fun _ _ => rfl)
        have h0 : ∀ j : {j : J // α j.1 = dirs g₀},
            x₁ j = ((proj g₀ ⟨x_tot, hx_ker⟩).1 : J → K) j.1 := fun j => by
          have hp_sum := congrFun (congrArg Subtype.val (hproj_sum ⟨x_tot, hx_ker⟩)) j.1
          rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single g₀] at hp_sum
          · rw [hp_sum]; simp [x_tot, j.2, hx₂_0 j.1 j.2]
          · intro h _ hne; exact hsupp h (proj h ⟨x_tot, hx_ker⟩) j.1 (fun hh => hne (hdirs_inj (hh.symm.trans j.2)))
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hsum_V : (∑ j : J, ((proj g₀ ⟨x_tot, hx_ker⟩).1 : J → K) j • alg.V j.1) = 0 := by
          have hm := LinearMap.mem_ker.mp (proj g₀ ⟨x_tot, hx_ker⟩).1.2
          rw [sevenPlaneMapB, Fintype.linearCombination_apply] at hm
          exact (Finset.sum_equiv (Equiv.refl J) (fun _ => by simp) (fun _ _ => rfl)).trans hm
        rw [Submodule.mem_bot, ← hx₁]; change (∑ j, x₁ j • alg.V j.1.1) = 0; rw [← hsum_V]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g₀)]
        have hrest0 : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g₀),
            ((proj g₀ ⟨x_tot, hx_ker⟩).1 : J → K) j • alg.V j.1) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hsupp g₀ (proj g₀ ⟨x_tot, hx_ker⟩) j (Finset.mem_filter.mp hj).2, zero_smul]
        rw [hrest0, add_zero]
        exact (Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
          (fun j hj => by rw [← h0 ⟨j, (Finset.mem_filter.mp hj).2⟩])).symm
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (B_g g₀) (⨆ g ∈ s, B_g g)
      rw [hinf, finrank_bot, add_zero] at hsup
      exact hsup.symm
  have hB_top : (⨆ g : G_idx, B_g g) = ⊤ := by
    have htop_rng : (sevenPlaneMapB alg J).range = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hB9, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one])
    apply le_antisymm le_top
    rw [← htop_rng]
    rintro _ ⟨x, rfl⟩
    rw [sevenPlaneMapB, Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨g, hg⟩ := hdirs_cov j
    exact le_iSup B_g g (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hg⟩, rfl⟩))
  have hr_sum9 : (∑ g : G_idx, r g) = 9 := by
    have hbi_eq : (⨆ g ∈ (Finset.univ : Finset G_idx), B_g g) = ⨆ g : G_idx, B_g g := by
      apply le_antisymm
      · exact iSup₂_le fun g _ => le_iSup B_g g
      · exact iSup_le fun g => le_iSup₂_of_le g (Finset.mem_univ g) le_rfl
    rw [hB_direct Finset.univ, hbi_eq, hB_top, finrank_top, Module.finrank_matrix,
      Fintype.card_fin, finrank_self, mul_one]
  let B_notg : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K) := fun g =>
    Submodule.span K (Set.range fun j : {j : J // α j.1 ≠ dirs g} => alg.V j.1.1)
  have hB_notg_eq : ∀ g : G_idx, B_notg g = ⨆ h ∈ Finset.univ.erase g, B_g h := fun g => by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      obtain ⟨h, hh⟩ := hdirs_cov j.1
      have hne : h ≠ g := fun he => j.2 (hh.trans (congrArg dirs he))
      exact (show B_g h ≤ ⨆ h' ∈ Finset.univ.erase g, B_g h' from
        le_iSup₂_of_le h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) le_rfl)
        (Submodule.subset_span ⟨⟨j.1, hh⟩, rfl⟩)
    · refine iSup₂_le fun h hh => ?_
      have hne := (Finset.mem_erase.mp hh).1
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨j.1, fun eq0 => hne (hdirs_inj (j.2.symm.trans eq0))⟩, rfl⟩
  have hcpl_fun : ∀ g : G_idx, IsCompl (B_g g) (B_notg g) := fun g => by
    have hdir : B_g g ⊓ B_notg g = ⊥ := by
      have h1 := hB_direct (insert g (Finset.univ.erase g))
      have h2 := hB_direct (Finset.univ.erase g)
      have hbi1 : (⨆ h ∈ insert g (Finset.univ.erase g), B_g h) = B_g g ⊔ B_notg g := by
        rw [hB_notg_eq g]; apply le_antisymm
        · exact iSup₂_le fun h hh => by
            rcases Finset.mem_insert.mp hh with rfl | hmem
            · exact le_sup_left
            · exact le_trans (le_iSup₂_of_le h hmem le_rfl) le_sup_right
        · exact sup_le (le_iSup₂_of_le g (Finset.mem_insert_self g _) le_rfl)
            (iSup₂_le fun h hh => le_iSup₂_of_le h (Finset.mem_insert_of_mem hh) le_rfl)
      have hbi2 : (⨆ h ∈ Finset.univ.erase g, B_g h) = B_notg g := (hB_notg_eq g).symm
      rw [Finset.sum_insert (fun hg => (Finset.mem_erase.mp hg).1 rfl), hbi1] at h1
      rw [hbi2] at h2
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (B_g g) (B_notg g)
      rw [← h1, h2] at hsup
      dsimp only [r] at hsup
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hsup_top : B_g g ⊔ B_notg g = ⊤ := by
      apply le_antisymm le_top
      rw [← hB_top]
      refine iSup_le fun h => ?_
      by_cases hhg : h = g
      · rw [hhg]; exact le_sup_left
      · exact le_trans (le_trans (le_iSup₂_of_le h (Finset.mem_erase.mpr ⟨hhg, Finset.mem_univ _⟩) le_rfl)
          (hB_notg_eq g).ge) le_sup_right
    exact ⟨disjoint_iff.mpr hdir, codisjoint_iff.mpr hsup_top⟩
  let P_g : ∀ g : G_idx, Matrix (Fin 3) (Fin 3) K →ₗ[K] B_g g := fun g =>
    (B_g g).projectionOnto (B_notg g) (hcpl_fun g)
  have hPg_self : ∀ (g : G_idx) (M : Matrix (Fin 3) (Fin 3) K) (hM : M ∈ B_g g),
      P_g g M = ⟨M, hM⟩ := fun g M hM =>
    (B_g g).projectionOnto_apply_left (hcpl_fun g) ⟨M, hM⟩
  have hPg_orth : ∀ (g h : G_idx), g ≠ h → ∀ M ∈ B_g h, P_g g M = 0 := fun g h hne M hM => by
    have hnot : M ∈ B_notg g := (hB_notg_eq g).ge
      ((show B_g h ≤ ⨆ h' ∈ Finset.univ.erase g, B_g h' from
        le_iSup₂_of_le h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) le_rfl) hM)
    exact (B_g g).projectionOnto_apply_right (hcpl_fun g) ⟨M, hnot⟩
  have hPg_kill : ∀ (g : G_idx) (w : Fin 3 → K), dirs g ⬝ᵥ w = 0 → ∀ z : Fin 3 → K,
      P_g g (vecMulVec w z) = 0 := fun g w hw z => by
    have hmem_notg : vecMulVec w z ∈ B_notg g := by
      apply mem_of_trace_dual_annihilates_w7
      intro B_t hBt
      have hBt_notg : ∀ j : J, α j.1 ≠ dirs g → trace (alg.V j.1 * B_t) = 0 := fun j hj =>
        hBt _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      have hB_w0 : B_t * vecMulVec w x₀_orth = 0 := by
        rw [alg.exact_formula (vecMulVec w x₀_orth) B_t]
        apply Finset.sum_eq_zero; intro i _
        by_cases hiG : i ∈ G
        · rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, hx₀_U i hiG, zero_dotProduct, zero_mul, zero_smul]
        · by_cases hig : α i = dirs g
          · have hαi : α i = (((x₀_orth ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x₀_orth ᵥ* alg.U i) := if_pos hiG
            have hxU : x₀_orth ᵥ* alg.U i = ((x₀_orth ᵥ* alg.U i) ⬝ᵥ y₀) • dirs g := by
              have hnz : (x₀_orth ᵥ* alg.U i) ⬝ᵥ y₀ ≠ 0 := hy₀_nz ⟨i, hiG⟩
              rw [← hig, hαi, smul_smul, mul_inv_cancel₀ hnz, one_smul]
            rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, hxU, smul_dotProduct, smul_eq_mul, hw, mul_zero, zero_mul, zero_smul]
          · simp [hBt_notg ⟨i, hiG⟩ hig]
      have hBt_w : B_t *ᵥ w = 0 := by
        obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx₀_orth_ne; ext r₀
        have hrc := congrFun (congrFun hB_w0 r₀) c₀
        have hm : (B_t * vecMulVec w x₀_orth) r₀ c₀ = (B_t *ᵥ w) r₀ * x₀_orth c₀ := by
          simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hm] at hrc; exact (mul_eq_zero.mp hrc).resolve_right hc₀
      rw [trace_vecMulVec_mul_right_w7, hBt_w, dotProduct_zero]
    exact (B_g g).projectionOnto_apply_right (hcpl_fun g) ⟨vecMulVec w z, hmem_notg⟩
  let L_g : ∀ g : G_idx, (Fin 3 → K) →ₗ[K] B_g g := fun g =>
    { toFun := fun f => P_g g (vecMulVec y₀ f)
      map_add' := fun f₁ f₂ => by
        rw [show vecMulVec y₀ (f₁ + f₂) = vecMulVec y₀ f₁ + vecMulVec y₀ f₂ from by
          ext a b; simp [vecMulVec, mul_add], map_add]
      map_smul' := fun c f => by
        rw [show vecMulVec y₀ (c • f) = c • vecMulVec y₀ f from by
          ext a b; simp only [vecMulVec, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring, map_smul]; rfl }
  have hPg_factor : ∀ (g : G_idx) (y f : Fin 3 → K),
      P_g g (vecMulVec y f) = (dirs g ⬝ᵥ y) • L_g g f := fun g y f => by
    obtain ⟨j₀, hj₀⟩ := hdirs_nonempty g
    have hdg1 : dirs g ⬝ᵥ y₀ = 1 := by rw [← hj₀]; exact hy₀ j₀.1 j₀.2
    let w := y - (dirs g ⬝ᵥ y) • y₀
    have hw_dot : dirs g ⬝ᵥ w = 0 := by
      simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdg1]
    have hsplit : vecMulVec y f = vecMulVec w f + (dirs g ⬝ᵥ y) • vecMulVec y₀ f := by
      ext a b; simp [w, vecMulVec, sub_mul, add_mul]; ring
    rw [hsplit, map_add, map_smul, hPg_kill g w hw_dot, zero_add]
    rfl
  have hLg_surj : ∀ g : G_idx, Function.Surjective (L_g g) := fun g M => by
    have hM_dec : M.1 = ∑ a : Fin 3, ∑ b : Fin 3, M.1 a b • vecMulVec (Pi.single a 1) (Pi.single b 1) := by
      ext a b; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Pi.single_apply]
    have hPM : P_g g M.1 = M := hPg_self g M.1 M.2
    have hMr : P_g g M.1 ∈ (L_g g).range := by
      rw [hM_dec]; simp only [map_sum, map_smul]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
      rw [hPg_factor g (Pi.single a 1) (Pi.single b 1)]
      exact Submodule.smul_mem _ _ ⟨Pi.single b 1, rfl⟩
    rw [hPM] at hMr
    exact hMr
  have hRg3_orth : ∀ (G_full : G_idx), r G_full = 3 → ∀ j ∈ J, α j ≠ dirs G_full →
      (alg.V j).transpose ∈ matricesInto (S := Fin 3) (coordinateHyperplane (dirs G_full)) := by
    intro G_full h3 j hjJ hne
    have hL_inj : Function.Injective (L_g G_full) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; exact h3.symm)).mpr (hLg_surj G_full)
    let eL : (Fin 3 → K) ≃ₗ[K] B_g G_full := LinearEquiv.ofBijective (L_g G_full) ⟨hL_inj, hLg_surj G_full⟩
    have hlin : ∀ M : Matrix (Fin 3) (Fin 3) K, eL.symm (P_g G_full M) = dirs G_full ᵥ* M := fun M => by
      have hM_dec : M = ∑ a : Fin 3, ∑ b : Fin 3, M a b • vecMulVec (Pi.single a 1) (Pi.single b 1) := by
        ext a b; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Pi.single_apply]
      conv_lhs => rw [hM_dec, map_sum, map_sum]
      conv_rhs => rw [hM_dec]
      simp only [Matrix.vecMul_sum, Matrix.vecMul_smul, map_sum, map_smul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [hPg_factor G_full (Pi.single a 1) (Pi.single b 1), map_smul]
      change (dirs G_full ⬝ᵥ Pi.single a 1) • eL.symm (eL (Pi.single b 1)) = _
      rw [eL.symm_apply_apply, vecMul_vecMulVec_w7]
    have hP0 : P_g G_full (alg.V j) = 0 := by
      have hnot : alg.V j ∈ B_notg G_full := Submodule.subset_span ⟨⟨⟨j, hjJ⟩, hne⟩, rfl⟩
      exact (B_g G_full).projectionOnto_apply_right (hcpl_fun G_full) ⟨alg.V j, hnot⟩
    have hv0 : dirs G_full ᵥ* alg.V j = 0 := by
      rw [← hlin (alg.V j), hP0, map_zero]
    rw [mem_matricesInto]; rintro _ ⟨c, rfl⟩
    change dirs G_full ⬝ᵥ ((alg.V j).transpose.vecMulLinear c) = 0
    have hcalc : dirs G_full ⬝ᵥ ((alg.V j).transpose.vecMulLinear c) = (dirs G_full ᵥ* alg.V j) ⬝ᵥ c := by
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.transpose_apply, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hcalc, hv0, zero_dotProduct]
  let D_dual : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K) := fun g =>
    { carrier := {M | ∀ X ∈ B_notg g, trace (X * M.transpose) = 0}
      add_mem' := fun ha hb X hX => by
        simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.mul_add, trace_add] at ha hb ⊢
        rw [ha X hX, hb X hX, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c a ha X hX => by
        simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, Matrix.mul_smul, trace_smul, smul_eq_mul] at ha ⊢
        rw [ha X hX, mul_zero] }
  have hD_orth : ∀ g₁ g₂ : G_idx, g₁ ≠ g₂ → ∀ M ∈ D_dual g₁, ∀ b ∈ B_g g₂,
      trace (M.transpose * b) = 0 := fun g₁ g₂ hne M hM b hb => by
    rw [trace_mul_comm]
    exact hM b ((hB_notg_eq g₁).ge
      ((show B_g g₂ ≤ ⨆ h ∈ Finset.univ.erase g₁, B_g h from
        le_iSup₂_of_le g₂ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) le_rfl) hb))
  have hD_dim : ∀ g : G_idx, finrank K (D_dual g) = r g := fun g => by
    let evDg : D_dual g →ₗ[K] Module.Dual K (B_g g) :=
      { toFun := fun M =>
          { toFun := fun b => trace (b.1 * M.1.transpose)
            map_add' := fun b₁ b₂ => by simp [Matrix.add_mul, trace_add]
            map_smul' := fun c b => by simp [Matrix.smul_mul, trace_smul] }
        map_add' := fun M₁ M₂ => LinearMap.ext fun b => by
          change trace (b.1 * (M₁.1 + M₂.1).transpose) = _
          simp [Matrix.transpose_add, Matrix.mul_add, trace_add]
        map_smul' := fun c M => LinearMap.ext fun b => by
          change trace (b.1 * (c • M.1).transpose) = _
          simp [Matrix.transpose_smul, Matrix.mul_smul, trace_smul] }
    have hbij : Function.Bijective evDg := by
      refine ⟨fun M₁ M₂ heq => ?_, fun ψ => ?_⟩
      · apply Subtype.ext
        rw [← Matrix.transpose_transpose M₁.1, ← Matrix.transpose_transpose M₂.1]
        congr 1; apply Matrix.ext_iff_trace_mul_left.mpr; intro X
        obtain ⟨b, hb, bn, hbn, hX⟩ := (Submodule.mem_sup.mp ((hcpl_fun g).codisjoint.eq_top.symm ▸ Submodule.mem_top : X ∈ B_g g ⊔ B_notg g))
        rw [← hX, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add,
          M₁.2 bn hbn, M₂.2 bn hbn, add_zero, add_zero]
        exact LinearMap.congr_fun heq ⟨b, hb⟩
      · let φ_full : Matrix (Fin 3) (Fin 3) K →ₗ[K] K :=
          { toFun := fun X => ψ (P_g g X)
            map_add' := fun _ _ => by simp [map_add]
            map_smul' := fun _ _ => by simp [map_smul] }
        obtain ⟨Mt, hMt⟩ := trace_repr_fin3_w7 φ_full
        refine ⟨⟨Mt.transpose, fun X hX => ?_⟩, LinearMap.ext fun b => ?_⟩
        · rw [Matrix.transpose_transpose, hMt X]
          have h0 : P_g g X = 0 := (B_g g).projectionOnto_apply_right (hcpl_fun g) ⟨X, hX⟩
          change ψ (P_g g X) = 0
          rw [h0, map_zero]
        · change trace (b.1 * Mt.transpose.transpose) = ψ b
          rw [Matrix.transpose_transpose, hMt b.1]
          change ψ (P_g g b.1) = ψ b
          rw [hPg_self g b.1 b.2]
    rw [(LinearEquiv.ofBijective evDg hbij).finrank_eq, Subspace.dual_finrank_eq]
  have hD_disj : ∀ S_sub : Finset G_idx,
      finrank K ↥(⨆ g : S_sub, D_dual g.1) = ∑ g : S_sub, finrank K (D_dual g.1) := fun S_sub => by
    have hsup_le : ∀ (s : Finset G_idx),
        (∑ g ∈ s, finrank K (D_dual g)) = finrank K ↥(⨆ g ∈ s, D_dual g) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        have hbot : (⨆ g ∈ (∅ : Finset G_idx), D_dual g) = ⊥ := by simp
        rw [hbot, finrank_bot]
      | @insert g₀ s' hnot ih =>
        have hbi : (⨆ g ∈ insert g₀ s', D_dual g) = D_dual g₀ ⊔ ⨆ g ∈ s', D_dual g := by
          apply le_antisymm
          · exact iSup₂_le fun g hg => by
              rcases Finset.mem_insert.mp hg with rfl | hm
              · exact le_sup_left
              · exact le_trans (le_iSup₂_of_le g hm le_rfl) le_sup_right
          · exact sup_le (le_iSup₂_of_le g₀ (Finset.mem_insert_self g₀ s') le_rfl)
              (iSup₂_le fun g hm => le_iSup₂_of_le g (Finset.mem_insert_of_mem hm) le_rfl)
        rw [Finset.sum_insert hnot, ih, hbi]
        have hinf : D_dual g₀ ⊓ (⨆ g ∈ s', D_dual g) = ⊥ := by
          rw [eq_bot_iff]; rintro M ⟨hM0, hMs⟩
          have hM_not : ∀ g ∈ s', ∀ b ∈ B_g g, trace (b * M.transpose) = 0 := fun g hg b hb => by
            rw [trace_mul_comm]; exact hD_orth g₀ g (fun eq0 => hnot (eq0 ▸ hg)) M hM0 b hb
          have hM_s' : ∀ X ∈ B_notg g₀, trace (X * M.transpose) = 0 := hM0
          have hM_g0 : ∀ b ∈ B_g g₀, trace (b * M.transpose) = 0 := by
            have hle_ann : (⨆ g ∈ s', D_dual g) ≤
                { carrier := {N | ∀ b ∈ B_g g₀, trace (b * N.transpose) = 0}
                  add_mem' := fun ha hb b hb0 => by simp [Matrix.transpose_add, Matrix.mul_add, trace_add, ha b hb0, hb b hb0]
                  zero_mem' := by simp
                  smul_mem' := fun c a ha b hb0 => by simp [Matrix.transpose_smul, Matrix.mul_smul, trace_smul, ha b hb0] } := by
              refine iSup₂_le fun g hg N hN b hb0 => ?_
              rw [trace_mul_comm]; exact hD_orth g g₀ (fun eq0 => hnot (eq0.symm ▸ hg)) N hN b hb0
            exact hle_ann hMs
          have hMt0 : M.transpose = 0 := by
            apply (Matrix.ext_iff_trace_mul_left (A := M.transpose) (B := 0)).mpr; intro X
            simp only [Matrix.mul_zero, trace_zero]
            obtain ⟨b, hb, bn, hbn, hX⟩ := (Submodule.mem_sup.mp ((hcpl_fun g₀).codisjoint.eq_top.symm ▸ Submodule.mem_top : X ∈ B_g g₀ ⊔ B_notg g₀))
            rw [← hX, Matrix.add_mul, trace_add, hM_g0 b hb, hM_s' bn hbn, add_zero]
          simpa [Submodule.mem_bot] using congrArg Matrix.transpose hMt0
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (D_dual g₀) (⨆ g ∈ s', D_dual g)
        rw [hinf, finrank_bot, add_zero] at hsup; exact hsup.symm
    have hbi_eq : (⨆ g : S_sub, D_dual g.1) = ⨆ g ∈ S_sub, D_dual g := by
      apply le_antisymm
      · exact iSup_le fun g => le_iSup₂_of_le g.1 g.2 le_rfl
      · exact iSup₂_le fun g hg => le_iSup (fun x : S_sub => D_dual x.1) ⟨g, hg⟩
    rw [hbi_eq, ← hsup_le S_sub, Finset.univ_eq_attach]
    exact (Finset.sum_attach S_sub (fun g => finrank K (D_dual g))).symm
  have hD_in_L : ∀ (g : G_idx) (L_sub : Submodule K (Fin 3 → K)),
      dirs g ∈ L_sub → ∀ M ∈ D_dual g, M.transpose ∈ matricesInto (S := Fin 3) L_sub := by
    intro g L_sub hgL M hM
    rw [mem_matricesInto]; rintro _ ⟨c, rfl⟩
    rw [← coordinateOrthogonal_involutive L_sub]
    intro y hy
    have hdy : dirs g ⬝ᵥ y = 0 := hy (dirs g) hgL
    have hM_notg : ∀ j : J, α j.1 ≠ dirs g → trace (alg.V j.1 * M.transpose) = 0 := fun j hj =>
      hM _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    have hMy0 : M.transpose * vecMulVec y x₀_orth = 0 := by
      rw [alg.exact_formula (vecMulVec y x₀_orth) M.transpose]
      apply Finset.sum_eq_zero; intro i _
      by_cases hiG : i ∈ G
      · rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, hx₀_U i hiG, zero_dotProduct, zero_mul, zero_smul]
      · by_cases hig : α i = dirs g
        · have hαi : α i = (((x₀_orth ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x₀_orth ᵥ* alg.U i) := if_pos hiG
          have hxU : x₀_orth ᵥ* alg.U i = ((x₀_orth ᵥ* alg.U i) ⬝ᵥ y₀) • dirs g := by
            have hnz : (x₀_orth ᵥ* alg.U i) ⬝ᵥ y₀ ≠ 0 := hy₀_nz ⟨i, hiG⟩
            rw [← hig, hαi, smul_smul, mul_inv_cancel₀ hnz, one_smul]
          rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, hxU, smul_dotProduct, smul_eq_mul, hdy, mul_zero, zero_mul, zero_smul]
        · simp [hM_notg ⟨i, hiG⟩ hig]
    have hMty : M.transpose *ᵥ y = 0 := by
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx₀_orth_ne; ext r₀
      have hrc := congrFun (congrFun hMy0 r₀) c₀
      have hm : (M.transpose * vecMulVec y x₀_orth) r₀ c₀ = (M.transpose *ᵥ y) r₀ * x₀_orth c₀ := by
        simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hm] at hrc; exact (mul_eq_zero.mp hrc).resolve_right hc₀
    have hcalc : y ⬝ᵥ (M.transpose.vecMulLinear c) = c ⬝ᵥ (M.transpose *ᵥ y) := by
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    change y ⬝ᵥ (M.transpose.vecMulLinear c) = 0
    rw [hcalc, hMty, dotProduct_zero]
  have hr_le3 : ∀ g : G_idx, r g ≤ 3 := fun g => by
    have hle := LinearMap.finrank_range_le (L_g g)
    rw [LinearMap.range_eq_top.mpr (hLg_surj g), finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    exact hle
  exact ⟨x₀_orth, hx₀_orth_ne, hx₀_orth_mem, y₀, α, hy₀, hα_eq, S, rfl, hE_eq_S.symm, hKB4,
    qMap_cod, σ, hqσ, fun C j => rfl, hker_q, G_idx, dirs, hdirs_inj, hdirs_cov, hdirs_nonempty,
    K_g, proj, hsupp, hproj_sum, hproj_self, hproj_orth, B_g, fun _ => rfl, r, fun _ => rfl,
    hr_le3, hB_direct, hB_top, hr_sum9, g_set, fun _ => rfl, hg_disj, hg_size,
    P_g, L_g, hPg_self, hPg_orth, hPg_factor, hLg_surj, hRg3_orth,
    D_dual, hD_dim, hD_disj, hD_orth, hD_in_L⟩

/-- Core exterior slice inclusion for any `g : d.G_idx`, `y : d.K_g g`, and test matrix `C`
    whose `qMap_cod` image is `y.1` (`d.σ y.1` or normalized variant):
    if for all `i ∈ G`, every `w ∈ W_A` satisfies `(r_row ᵥ* alg.U i) ⬝ᵥ w = 0 ∨ alg.V i ∈ D_ext`,
    then **`vecMulVec w (r_row ᵥ* C.1) ∈ d.B_g g ⊔ D_ext`** for all `w ∈ W_A`. -/
theorem ext_row_slice_inclusion_w7
    {alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I}
    {F : Submodule K (Fin 3 → K)} {G : Set I}
    (d : EightPlaneRegularExtData alg F G)
    (g : d.G_idx) (y : d.K_g g) (C : oldOutSubspace d.x₀_orth)
    (hCy : d.qMap_cod C = y.1)
    (r_row : Fin 3 → K) (W_A : Submodule K (Fin 3 → K))
    (D_ext : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hG_cond : ∀ i ∈ G, ∀ w ∈ W_A, (r_row ᵥ* alg.U i) ⬝ᵥ w = 0 ∨ alg.V i ∈ D_ext)
    (w : Fin 3 → K) (hw : w ∈ W_A) :
    vecMulVec w (r_row ᵥ* C.1) ∈ d.B_g g ⊔ D_ext := by
  have hrot2 : vecMulVec w r_row * C.1 =
      ∑ i : I, (trace (alg.W i * C.1) * trace (alg.U i * vecMulVec w r_row)) • alg.V i :=
    alg.rotate.rotate.exact_formula C.1 (vecMulVec w r_row)
  rw [vecMulVec_mul_matrix_w7] at hrot2
  rw [hrot2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ G)]
  apply Submodule.add_mem
  · refine Submodule.mem_sup_right (Submodule.sum_mem _ fun i hi => ?_)
    have hiG : i ∈ G := (Finset.mem_filter.mp hi).2
    rcases hG_cond i hiG w hw with h0 | hVi
    · have htr : trace (alg.U i * vecMulVec w r_row) = 0 := by
        rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, h0]
      rw [htr, mul_zero, zero_smul]; exact D_ext.zero_mem
    · exact D_ext.smul_mem _ hVi
  · refine Submodule.mem_sup_left (Submodule.sum_mem _ fun i hi => ?_)
    have hj : i ∈ Gᶜ := (Finset.mem_filter.mp hi).2
    by_cases hig : d.α i = d.dirs g
    · exact Submodule.smul_mem _ _ (d.hBg_def g ▸ Submodule.subset_span ⟨⟨⟨i, hj⟩, hig⟩, rfl⟩)
    · have hy0 : ((y.1 : d.S) : (Gᶜ : Set I) → K) ⟨i, hj⟩ = 0 := d.hsupp g y ⟨i, hj⟩ hig
      rw [← hCy, d.hq_eval C ⟨i, hj⟩] at hy0
      obtain ⟨c, hc0, hce⟩ := d.hα_eq i hj
      have hdot_nz : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ ≠ 0 := by
        rw [hce, smul_dotProduct, smul_eq_mul, d.hy₀ i hj, mul_one]; exact hc0
      have hw0 : trace (alg.W i * C.1) = 0 := (mul_eq_zero.mp hy0).resolve_left hdot_nz
      rw [hw0, zero_mul, zero_smul]; exact (d.B_g g).zero_mem

/-- Canonical normalized test representatives `C_norm s` (`s : d.S`) with `x'₀ ᵥ* C_norm ∈ z₀^⊥`
    and `x'₁ ᵥ* C_norm ∈ z₁^⊥`, giving a bijection `d.S ≃ₗ (z₀^⊥ × z₁^⊥)`. -/
noncomputable def extNormMatrix
    {alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I}
    {F : Submodule K (Fin 3 → K)} {G : Set I}
    (d : EightPlaneRegularExtData alg F G)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ : Fin 3 → K)
    (hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G) :
    d.S →ₗ[K] oldOutSubspace d.x₀_orth :=
  { toFun := fun s =>
      let C0 := (d.σ s).1
      ⟨C0 - ((x'₀ ᵥ* C0) ⬝ᵥ z₀) • vecMulVec x₀ f₀ - ((x'₁ ᵥ* C0) ⬝ᵥ z₁) • vecMulVec x₁ f₁, by
        have hmem_old : ∀ M ∈ alg.toCoefficients.supportedTests G, M ∈ oldOutSubspace d.x₀_orth := by
          intro M hM
          have : M ∈ d.qMap_cod.ker.map (oldOutSubspace d.x₀_orth).subtype := d.hker_q.symm ▸ hM
          obtain ⟨⟨_, hCold⟩, _, rfl⟩ := this; exact hCold
        have h0_mem : vecMulVec x₀ f₀ ∈ oldOutSubspace d.x₀_orth :=
          hmem_old _ (hT_sub (Submodule.subset_span (by simp)))
        have h1_mem : vecMulVec x₁ f₁ ∈ oldOutSubspace d.x₀_orth :=
          hmem_old _ (hT_sub (Submodule.subset_span (by simp)))
        exact (oldOutSubspace d.x₀_orth).sub_mem
          ((oldOutSubspace d.x₀_orth).sub_mem (d.σ s).2 ((oldOutSubspace d.x₀_orth).smul_mem _ h0_mem))
          ((oldOutSubspace d.x₀_orth).smul_mem _ h1_mem)⟩
    map_add' := fun s₁ s₂ => Subtype.ext (by
      simp only [map_add, Submodule.coe_add, Matrix.vecMul_add, add_dotProduct, add_smul]
      abel)
    map_smul' := fun c s => Subtype.ext (by
      simp only [map_smul, Submodule.coe_smul, Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, mul_smul,
        RingHom.id_apply, smul_sub]) }

lemma extNormMatrix_props
    {alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I}
    {F : Submodule K (Fin 3 → K)} {G : Set I}
    (d : EightPlaneRegularExtData alg F G)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ : Fin 3 → K)
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G) :
    (∀ s : d.S, d.qMap_cod (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s) = s) ∧
    (∀ s : d.S, (x'₀ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1) ∈ coordinateHyperplane z₀) ∧
    (∀ s : d.S, (x'₁ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1) ∈ coordinateHyperplane z₁) ∧
    Function.Injective (fun s : d.S =>
      (x'₀ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1,
       x'₁ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1)) := by
  have hx₀_orth : ∀ s, d.x₀_orth ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1 = 0 :=
    fun s => (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).2
  have hmem_ker : ∀ M ∈ alg.toCoefficients.supportedTests G, ∀ hM : M ∈ oldOutSubspace d.x₀_orth,
      d.qMap_cod ⟨M, hM⟩ = 0 := fun M hM hM_old => by
    have : M ∈ d.qMap_cod.ker.map (oldOutSubspace d.x₀_orth).subtype := d.hker_q.symm ▸ hM
    obtain ⟨⟨M', hM'⟩, hk, heq⟩ := this
    have : (⟨M, hM_old⟩ : oldOutSubspace d.x₀_orth) = ⟨M', hM'⟩ := Subtype.ext heq.symm
    rw [this]; exact hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have h0_old : vecMulVec x₀ f₀ ∈ oldOutSubspace d.x₀_orth := by
      have : vecMulVec x₀ f₀ ∈ d.qMap_cod.ker.map (oldOutSubspace d.x₀_orth).subtype :=
        d.hker_q.symm ▸ hT_sub (Submodule.subset_span (by simp))
      obtain ⟨⟨_, hC⟩, _, heq⟩ := this; exact heq ▸ hC
    have h1_old : vecMulVec x₁ f₁ ∈ oldOutSubspace d.x₀_orth := by
      have : vecMulVec x₁ f₁ ∈ d.qMap_cod.ker.map (oldOutSubspace d.x₀_orth).subtype :=
        d.hker_q.symm ▸ hT_sub (Submodule.subset_span (by simp))
      obtain ⟨⟨_, hC⟩, _, heq⟩ := this; exact heq ▸ hC
    have hde : extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s =
        d.σ s - ((x'₀ ᵥ* (d.σ s).1) ⬝ᵥ z₀) • ⟨vecMulVec x₀ f₀, h0_old⟩ -
          ((x'₁ ᵥ* (d.σ s).1) ⬝ᵥ z₁) • ⟨vecMulVec x₁ f₁, h1_old⟩ := by
      apply Subtype.ext; rfl
    rw [hde, map_sub, map_sub, map_smul, map_smul,
      hmem_ker _ (hT_sub (Submodule.subset_span (by simp))) h0_old,
      hmem_ker _ (hT_sub (Submodule.subset_span (by simp))) h1_old,
      smul_zero, smul_zero, sub_zero, sub_zero]
    exact LinearMap.congr_fun d.hqσ s
  · intro s
    have hvec_sub : ∀ (x : Fin 3 → K) (A B : Matrix (Fin 3) (Fin 3) K), x ᵥ* (A - B) = x ᵥ* A - x ᵥ* B := by
      intro x A B; ext q; simp [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
    change z₀ ⬝ᵥ (x'₀ ᵥ* ((d.σ s).1 - ((x'₀ ᵥ* (d.σ s).1) ⬝ᵥ z₀) • vecMulVec x₀ f₀ -
      ((x'₁ ᵥ* (d.σ s).1) ⬝ᵥ z₁) • vecMulVec x₁ f₁)) = 0
    rw [hvec_sub, hvec_sub, Matrix.vecMul_smul, Matrix.vecMul_smul,
      vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h00, h01, one_smul, zero_smul, smul_zero, sub_zero,
      dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_eq_mul, hf00, mul_one, sub_self]
  · intro s
    have hvec_sub : ∀ (x : Fin 3 → K) (A B : Matrix (Fin 3) (Fin 3) K), x ᵥ* (A - B) = x ᵥ* A - x ᵥ* B := by
      intro x A B; ext q; simp [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
    change z₁ ⬝ᵥ (x'₁ ᵥ* ((d.σ s).1 - ((x'₀ ᵥ* (d.σ s).1) ⬝ᵥ z₀) • vecMulVec x₀ f₀ -
      ((x'₁ ᵥ* (d.σ s).1) ⬝ᵥ z₁) • vecMulVec x₁ f₁)) = 0
    rw [hvec_sub, hvec_sub, Matrix.vecMul_smul, Matrix.vecMul_smul,
      vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h10, h11, zero_smul, one_smul, smul_zero, sub_zero,
      dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_eq_mul, hf11, mul_one, sub_self]
  · have hlin_pair : Function.Injective (fun s : d.S =>
        (x'₀ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1,
         x'₁ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1)) := by
      let f_lin : d.S →ₗ[K] (Fin 3 → K) × (Fin 3 → K) :=
        { toFun := fun s =>
            (x'₀ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1,
             x'₁ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1)
          map_add' := fun s₁ s₂ => by
            ext <;> simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
          map_smul' := fun c s => by
            ext <;> simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
      change Function.Injective f_lin
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro s hs
      have h0 : x'₀ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1 = 0 :=
        congrArg Prod.fst (LinearMap.mem_ker.mp hs)
      have h1 : x'₁ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1 = 0 :=
        congrArg Prod.snd (LinearMap.mem_ker.mp hs)
      have hC0 : (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1 = 0 := by
        have h0_old : vecMulVec x₀ f₀ ∈ oldOutSubspace d.x₀_orth := by
          have : vecMulVec x₀ f₀ ∈ d.qMap_cod.ker.map (oldOutSubspace d.x₀_orth).subtype :=
            d.hker_q.symm ▸ hT_sub (Submodule.subset_span (by simp))
          obtain ⟨⟨_, hC⟩, _, heq⟩ := this; exact heq ▸ hC
        have h1_old : vecMulVec x₁ f₁ ∈ oldOutSubspace d.x₀_orth := by
          have : vecMulVec x₁ f₁ ∈ d.qMap_cod.ker.map (oldOutSubspace d.x₀_orth).subtype :=
            d.hker_q.symm ▸ hT_sub (Submodule.subset_span (by simp))
          obtain ⟨⟨_, hC⟩, _, heq⟩ := this; exact heq ▸ hC
        have horth_x0 : d.x₀_orth ⬝ᵥ x₀ = 0 := by
          have hv := congrArg (fun v : Fin 3 → K => v ⬝ᵥ z₀) h0_old
          change (d.x₀_orth ᵥ* vecMulVec x₀ f₀) ⬝ᵥ z₀ = 0 ⬝ᵥ z₀ at hv
          rw [vecMul_vecMulVec_w7, smul_dotProduct, smul_eq_mul, hf00, mul_one, zero_dotProduct] at hv
          exact hv
        have horth_x1 : d.x₀_orth ⬝ᵥ x₁ = 0 := by
          have hv := congrArg (fun v : Fin 3 → K => v ⬝ᵥ z₁) h1_old
          change (d.x₀_orth ᵥ* vecMulVec x₁ f₁) ⬝ᵥ z₁ = 0 ⬝ᵥ z₁ at hv
          rw [vecMul_vecMulVec_w7, smul_dotProduct, smul_eq_mul, hf11, mul_one, zero_dotProduct] at hv
          exact hv
        have hli3 : LinearIndependent K ![x'₀, x'₁, d.x₀_orth] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hc0 : c 0 = 0 := by
            have hd := congrArg (fun v : Fin 3 → K => v ⬝ᵥ x₀) hc
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, add_dotProduct, smul_dotProduct, smul_eq_mul,
              h00, h10, horth_x0, zero_dotProduct] at hd
            simpa [horth_x0] using hd
          have hc1 : c 1 = 0 := by
            have hd := congrArg (fun v : Fin 3 → K => v ⬝ᵥ x₁) hc
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, add_dotProduct, smul_dotProduct, smul_eq_mul,
              h01, h11, horth_x1, zero_dotProduct] at hd
            simpa [horth_x1] using hd
          have hc2 : c 2 = 0 := by
            have hc' : c 2 • d.x₀_orth = 0 := by
              simpa [Fin.sum_univ_three, hc0, hc1] using hc
            exact (smul_eq_zero.mp hc').resolve_right d.hx₀_orth_ne
          intro i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]
        have htop3 : Submodule.span K (Set.range ![x'₀, x'₁, d.x₀_orth]) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            rw [finrank_span_eq_card hli3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
        ext a b
        have ha_mem : Pi.single a (1 : K) ∈ Submodule.span K (Set.range ![x'₀, x'₁, d.x₀_orth]) :=
          htop3 ▸ Submodule.mem_top
        have hkill : ∀ v ∈ Submodule.span K (Set.range ![x'₀, x'₁, d.x₀_orth]),
            v ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1 = 0 := by
          intro v hv
          induction hv using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨i, rfl⟩ := h
            fin_cases i
            · exact h0
            · exact h1
            · exact hx₀_orth s
          | zero => simp
          | add u v _ _ ihu ihv => rw [Matrix.add_vecMul, ihu, ihv, add_zero]
          | smul r v _ ih => rw [Matrix.smul_vecMul, ih, smul_zero]
        have hres := congrFun (hkill (Pi.single a 1) ha_mem) b
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hres
      have hs0 : d.qMap_cod (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s) = 0 := by
        rw [show extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s = 0 from Subtype.ext hC0, map_zero]
      have hq_id : d.qMap_cod (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s) = s := by
        have h0_old : vecMulVec x₀ f₀ ∈ oldOutSubspace d.x₀_orth := by
          have : vecMulVec x₀ f₀ ∈ d.qMap_cod.ker.map (oldOutSubspace d.x₀_orth).subtype :=
            d.hker_q.symm ▸ hT_sub (Submodule.subset_span (by simp))
          obtain ⟨⟨_, hC⟩, _, heq⟩ := this; exact heq ▸ hC
        have h1_old : vecMulVec x₁ f₁ ∈ oldOutSubspace d.x₀_orth := by
          have : vecMulVec x₁ f₁ ∈ d.qMap_cod.ker.map (oldOutSubspace d.x₀_orth).subtype :=
            d.hker_q.symm ▸ hT_sub (Submodule.subset_span (by simp))
          obtain ⟨⟨_, hC⟩, _, heq⟩ := this; exact heq ▸ hC
        have hde : extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s =
            d.σ s - ((x'₀ ᵥ* (d.σ s).1) ⬝ᵥ z₀) • ⟨vecMulVec x₀ f₀, h0_old⟩ -
              ((x'₁ ᵥ* (d.σ s).1) ⬝ᵥ z₁) • ⟨vecMulVec x₁ f₁, h1_old⟩ := Subtype.ext rfl
        rw [hde, map_sub, map_sub, map_smul, map_smul,
          hmem_ker _ (hT_sub (Submodule.subset_span (by simp))) h0_old,
          hmem_ker _ (hT_sub (Submodule.subset_span (by simp))) h1_old,
          smul_zero, smul_zero, sub_zero, sub_zero]
        exact LinearMap.congr_fun d.hqσ s
      exact hq_id.symm.trans hs0
    exact hlin_pair

/-- Linear equivalence `d.S ≃ₗ[K] (coordinateHyperplane z₀ × coordinateHyperplane z₁)` induced by
    `extNormMatrix`, yielding automatic `2`-dimensional surjectivity on both rows `x'₀, x'₁`. -/
noncomputable def extNormPairEquiv
    {alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I}
    {F : Submodule K (Fin 3 → K)} {G : Set I}
    (d : EightPlaneRegularExtData alg F G)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ : Fin 3 → K)
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G) :
    d.S ≃ₗ[K] (coordinateHyperplane z₀ × coordinateHyperplane z₁) := by
  have hprops := extNormMatrix_props d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let φ : d.S →ₗ[K] (coordinateHyperplane z₀ × coordinateHyperplane z₁) :=
    { toFun := fun s =>
        (⟨x'₀ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1, hprops.2.1 s⟩,
         ⟨x'₁ ᵥ* (extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub s).1, hprops.2.2.1 s⟩)
      map_add' := fun s₁ s₂ => by
        ext <;> simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
      map_smul' := fun c s => by
        ext <;> simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
  have hinj : Function.Injective φ := fun s₁ s₂ heq => hprops.2.2.2 (by
    ext i <;> [exact congrFun (congrArg Subtype.val (congrArg Prod.fst heq)) i;
               exact congrFun (congrArg Subtype.val (congrArg Prod.snd heq)) i])
  have hdim_cod : finrank K (coordinateHyperplane z₀ × coordinateHyperplane z₁) = 4 := by
    have hdz0 : finrank K (coordinateHyperplane z₀) = 2 := by
      have hh := finrank_coordinateHyperplane_add_one z₀ hz₀
      rw [Fintype.card_fin] at hh; omega
    have hdz1 : finrank K (coordinateHyperplane z₁) = 2 := by
      have hh := finrank_coordinateHyperplane_add_one z₁ hz₁
      rw [Fintype.card_fin] at hh; omega
    rw [Module.finrank_prod, hdz0, hdz1]
  exact LinearEquiv.ofBijective φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (d.hS_dim4.trans hdim_cod.symm)).mp hinj⟩

/-- Universal elimination of any full exterior group `(r G_full = 3, finrank (K_g G_full) = 2)`
    on a regular `8`-label plane (`G.ncard = 8`, basis `{x₀ ⊗ f₀, x₁ ⊗ f₁}`) over `[IsAlgClosed K]`:
    all `8` labels outside `G_full` lie in `alg.rotate`'s `2`-D plane `ker (d.dirs G_full)`, whose
    supported tests annihilate `alg.U '' G = F ⊗ Y*` and therefore have `dim (supportedTestImage) ≤ 1`,
    contradicting `eight_plane_common_row_field`! Covers BOTH Leaf 3 (`p ≤ 6`) and Leaf 2 `(2,4,1)`. -/
theorem ext_full_group_d2_impossible [IsAlgClosed K]
    {alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I}
    (hl : Fintype.card I = 21)
    {F : Submodule K (Fin 3 → K)} (hF : finrank K F = 2)
    {G : Set I} (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (d : EightPlaneRegularExtData alg F G)
    (x₀ x₁ f₀ f₁ z₀ z₁ : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hξ₀ : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁ : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (G_full : d.G_idx) (hr3 : d.r G_full = 3) (hd2 : finrank K (d.K_g G_full) = 2) :
    False := by
  let J_out : Set I := Gᶜ \ d.g_set G_full
  have hg_sub : d.g_set G_full ⊆ Gᶜ := fun i hi => by
    have hi' : i ∈ {i : I | ∃ _ : i ∈ Gᶜ, d.α i = d.dirs G_full} := by
      rw [← d.hg_def G_full]; exact hi
    exact hi'.1
  have hg_card5 : (d.g_set G_full).ncard = 5 := by
    rw [d.hg_size G_full, hr3, hd2]
  have hGc_card13 : (Gᶜ : Set I).ncard = 13 := by
    have hs := Set.ncard_add_ncard_compl G
    rw [hG8, Nat.card_eq_fintype_card, hl] at hs; omega
  have hJout_card8 : J_out.ncard = 8 := by
    rw [Set.ncard_sdiff hg_sub, hGc_card13, hg_card5]
  have hdir_ne : d.dirs G_full ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := d.hdirs_nonempty G_full
    intro hz
    have := d.hy₀ j₀.1 j₀.2
    rw [hj₀, hz, zero_dotProduct] at this
    exact one_ne_zero this.symm
  let F' : Submodule K (Fin 3 → K) := coordinateHyperplane (d.dirs G_full)
  have hF'2 : finrank K F' = 2 := by
    have hh := finrank_coordinateHyperplane_add_one (d.dirs G_full) hdir_ne
    change finrank K F' + 1 = Fintype.card (Fin 3) at hh
    rw [Fintype.card_fin] at hh; omega
  have hJout_in : ∀ j ∈ J_out, (alg.rotate.U j).transpose ∈ matricesInto (S := Fin 3) F' := by
    intro j hj
    have hj_not : d.α j ≠ d.dirs G_full := fun heq => hj.2 (d.hg_def G_full ▸ ⟨hj.1, heq⟩)
    exact d.hRg3_orth G_full hr3 j hj.1 hj_not
  have hU_G_span : ∀ u₀ u₁ : Fin 3 → K,
      vecMulVec x₀ u₀ + vecMulVec x₁ u₁ ∈ Submodule.span K (alg.U '' G) := by
    intro u₀ u₁
    let C_reg := vecMulVec x₀ f₀ + vecMulVec x₁ f₁
    have hC_T : C_reg ∈ alg.toCoefficients.supportedTests G := (alg.toCoefficients.supportedTests G).add_mem hξ₀ hξ₁
    let B_in := vecMulVec z₀ u₀ + vecMulVec z₁ u₁
    have hprod : C_reg * B_in = vecMulVec x₀ u₀ + vecMulVec x₁ u₁ := by
      ext r c
      simp only [C_reg, B_in, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.mul_apply,
        vecMulVec, Matrix.of_apply]
      have hexp : ∀ (a b : Fin 3 → K) (p q : K),
          (∑ k : Fin 3, p * a k * (b k * q)) = p * (a ⬝ᵥ b) * q := fun a b p q => by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [add_mul, mul_add, Finset.sum_add_distrib, hexp, hf00, hf10, hf01, hf11]
      ring
    have hrot := alg.rotate.exact_formula B_in C_reg
    change C_reg * B_in = ∑ i : I, (trace (alg.V i * B_in) * trace (alg.W i * C_reg)) • alg.U i at hrot
    rw [hprod] at hrot
    rw [hrot]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hiG : i ∈ G
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiG, rfl⟩)
    · have h0 : trace (alg.W i * C_reg) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hC_T i hiG
      rw [h0, mul_zero, zero_smul]; exact Submodule.zero_mem _
  have hH'_le1 : finrank K (alg.rotate.toCoefficients.supportedTestImage J_out) ≤ 1 := by
    have hle_span : alg.rotate.toCoefficients.supportedTestImage J_out ≤ Submodule.span K {d.x₀_orth} := by
      refine iSup_le fun C => ?_
      rw [range_vecMulLinear, Submodule.span_le]
      rintro _ ⟨r₀, rfl⟩
      rw [← coordinateOrthogonal_involutive (Submodule.span K {d.x₀_orth})]
      have hC_kill_G : ∀ i ∈ G, trace (alg.U i * C.1) = 0 := fun i hi =>
        (Coefficients.mem_supportedTests _ _ _).mp C.2 i (fun hiJ => hiJ.1 hi)
      have hC_kill_F : ∀ x ∈ F, C.1 *ᵥ x = 0 := fun x hx => by
        rw [hF_span] at hx
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
        ext q
        have hmem := hU_G_span (a • Pi.single q (1 : K)) (b • Pi.single q (1 : K))
        have htr0 : ∀ M ∈ Submodule.span K (alg.U '' G), trace (M * C.1) = 0 := fun M hM => by
          induction hM using Submodule.span_induction with
          | mem _ h => obtain ⟨i, hi, rfl⟩ := h; exact hC_kill_G i hi
          | zero => simp
          | add _ _ _ _ ih1 ih2 => rw [Matrix.add_mul, trace_add, ih1, ih2, add_zero]
          | smul c _ _ ih => rw [Matrix.smul_mul, trace_smul, ih, smul_zero]
        have h0 := htr0 _ hmem
        rw [Matrix.add_mul, trace_add, trace_vecMulVec_mul_right_w7, trace_vecMulVec_mul_right_w7,
          smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h0
        have hq_dot : ∀ v : Fin 3 → K, Pi.single q (1 : K) ⬝ᵥ v = v q := fun v => by
          simp [dotProduct, Pi.single_apply]
        simp only [hq_dot] at h0
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h0
      intro x hx
      have hxF : x ∈ F := by
        rw [← coordinateOrthogonal_involutive F]
        intro w hw
        have hwm : w ∈ Submodule.span K ({d.x₀_orth} : Set (Fin 3 → K)) := by
          have horthF : finrank K (coordinateOrthogonal F) = 1 := by
            rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
          rw [← eq_span_singleton_of_mem_of_finrank_eq_one horthF d.hx₀_orth_mem d.hx₀_orth_ne]
          exact hw
        exact hx w hwm
      have hCx := hC_kill_F x hxF
      change x ⬝ᵥ C.1.row r₀ = 0
      rw [dotProduct_comm]
      exact congrFun hCx r₀
    exact (Submodule.finrank_mono hle_span).trans ((finrank_span_le_card (R := K) _).trans (by simp))
  exact eight_plane_common_row_field alg.rotate hl F' hF'2 J_out hJout_card8 hJout_in hH'_le1

end ExteriorSpectralGroupingInfrastructure

end MMRank.ExactAlgorithm
