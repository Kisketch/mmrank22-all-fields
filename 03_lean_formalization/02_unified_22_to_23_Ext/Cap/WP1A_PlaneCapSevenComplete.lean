import Cap.WP1A_Leaf2SevenVisible

set_option autoImplicit false




set_option autoImplicit false

open MMRank Matrix Module
open scoped Classical BigOperators

namespace MMRank.ExactAlgorithm

universe u v uK

private theorem capacity_three_targets
    (k X A B C : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup A] [Module k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    [AddCommGroup C] [Module k C] [Module.Finite k C]
    (p : X →ₗ[k] A × B × C) (hp : Function.Injective p) :
    finrank k X ≤ finrank k A + (finrank k B + finrank k C) := by
  have h := LinearMap.finrank_le_finrank_of_injective hp
  rwa [Module.finrank_prod,Module.finrank_prod] at h

section Leaf1AndCompletePlaneCap7

variable {K I : Type*} [Field K] [Fintype I]

private lemma exists_dotProduct_eq_one_w7 {n : ℕ} (u : Fin n → K) (hu : u ≠ 0) :
    ∃ v : Fin n → K, v ⬝ᵥ u = 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
  exact ⟨Pi.single k (u k)⁻¹, by simp [dotProduct, Pi.single_apply, inv_mul_cancel₀ hk]⟩

private lemma exists_vecMul_eq_w7 {m n : ℕ} (f : Fin m → K) (hf : f ≠ 0) (q : Fin n → K) :
    ∃ B : Matrix (Fin m) (Fin n) K, f ᵥ* B = q := by
  obtain ⟨f', hf'⟩ := exists_dotProduct_eq_one_w7 f hf
  refine ⟨vecMulVec f' q, ?_⟩
  ext j; simp only [Matrix.vecMul, dotProduct, vecMulVec_apply]
  calc ∑ k, f k * (f' k * q j) = (∑ k, f' k * f k) * q j := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = q j := by rw [show (∑ k, f' k * f k) = f' ⬝ᵥ f from rfl, hf', one_mul]

private lemma vecMul_add_w7 (v : Fin 3 → K) (A B : Matrix (Fin 3) (Fin 3) K) :
    v ᵥ* (A + B) = v ᵥ* A + v ᵥ* B := by
  ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]

private lemma vecMul_vecMulVec_mul_w7 (a b c : Fin 3 → K) (B : Matrix (Fin 3) (Fin 3) K) :
    a ᵥ* (vecMulVec b c * B) = (a ⬝ᵥ b) • (c ᵥ* B) := by
  ext j; simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma trace_vecMulVec_mul_vecMulVec_w7 (a b c d : Fin 3 → K) :
    trace (vecMulVec a b * vecMulVec c d) = (d ⬝ᵥ a) * (b ⬝ᵥ c) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Helper packaging already-proved Leaves 2 & 3: on an `8`-label column plane `G ⊆ F ⊗ Y*`
    over `[IsAlgClosed K]`, any length-`21` algorithm with `(alg'.visibleTestLabels G).ncard ≤ 7`
    reaches `False` (without using Leaf 1). -/
theorem eight_plane_p_le_seven_excluded [IsAlgClosed K]
    (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF' : ∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv_le7 : (alg'.visibleTestLabels G).ncard ≤ 7) :
    False := by
  classical
  haveI : UpstreamW64Capacities K I :=
    { cross_le_seven := fun alg' hl' x₀ z₁ hx₀ hz₁ =>
        (Set.ncard_le_ncard (s := {i : I | alg'.W i ∈ crossSubspaceEp x₀ z₁})
          (t := {i : I | alg'.W i ∈ crossSubspace x₀ z₁})
          (fun _ ⟨f, g, hfg⟩ => ⟨f, g, hfg⟩) (Set.toFinite _)).trans
          (alg'.cross_subspace_capacity_le_seven hl' x₀ z₁ hx₀ hz₁)
      plane_le_eight := fun alg' hl' F' hF' =>
        plane_card_le_eight_unconditional alg' hl' F' hF'
      sub_one_length_ge_twenty_one := fun _ _ alg' =>
        alg'.length_bound_twenty_one rfl rfl rfl }
  by_cases hv6 : (alg'.visibleTestLabels G).ncard ≤ 6
  · exact eight_plane_p6_exterior_excluded_core alg' hl F hF G hG8 hGF' hv6
  · have hv7 : (alg'.visibleTestLabels G).ncard = 7 := by omega
    obtain ⟨_, hH_le2, _, _, _, hcol_le2, _⟩ := alg'.eight_labels_actual_tests_and_axis hl F hF G hG8 hGF'
    have hcol2 : finrank K (matrixColumnSpan (alg'.toCoefficients.supportedTests G)) = 2 := by
      by_contra hne2
      exact alg'.eight_plane_shared_image_excluded hl F hF G hG8 hGF' (by omega)
    by_cases hH1 : finrank K (alg'.toCoefficients.supportedTestImage G) ≤ 1
    · exact eight_plane_common_row_field alg' hl F hF G hG8 hGF' hH1
    · have hH2 : finrank K (alg'.toCoefficients.supportedTestImage G) = 2 := by omega
      by_cases hδ_all_pos : ∀ z_star : Fin 3 → K, z_star ≠ 0 →
          (∀ C ∈ alg'.toCoefficients.supportedTests G, C *ᵥ z_star = 0) →
          1 ≤ finrank K (Submodule.span K
            (Set.range fun i : alg'.visibleTestLabels G => alg'.V i.1 *ᵥ z_star))
      · exact alg'.eight_plane_p7_delta_pos_excluded hl F hF G hG8 hGF' hv7 hH2 hδ_all_pos
      · have hδ0 : ∀ z_star : Fin 3 → K, z_star ≠ 0 →
            (∀ C ∈ alg'.toCoefficients.supportedTests G, C *ᵥ z_star = 0) →
            ∀ i ∈ alg'.visibleTestLabels G, alg'.V i *ᵥ z_star = 0 := by
          obtain ⟨z₀_star, hz₀_ne, hz₀_ker, hnot1⟩ :
              ∃ z_star : Fin 3 → K, z_star ≠ 0 ∧
                (∀ C ∈ alg'.toCoefficients.supportedTests G, C *ᵥ z_star = 0) ∧
                ¬ 1 ≤ finrank K (Submodule.span K
                  (Set.range fun i : alg'.visibleTestLabels G => alg'.V i.1 *ᵥ z_star)) := by
            by_contra hall
            apply hδ_all_pos
            intro z hz hker
            exact Classical.not_not.mp fun hn => hall ⟨z, hz, hker, hn⟩
          have hbot0 : Submodule.span K
              (Set.range fun i : alg'.visibleTestLabels G => alg'.V i.1 *ᵥ z₀_star) = ⊥ :=
            Submodule.finrank_eq_zero.mp (by omega)
          have hzero0 : ∀ i ∈ alg'.visibleTestLabels G, alg'.V i *ᵥ z₀_star = 0 := fun i hi =>
            (Submodule.mem_bot K).mp (hbot0 ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
          have horth1 : finrank K (coordinateOrthogonal (alg'.toCoefficients.supportedTestImage G)) = 1 := by
            rw [finrank_coordinateOrthogonal, Fintype.card_fin, hH2]
          have hz₀_orth : z₀_star ∈ coordinateOrthogonal (alg'.toCoefficients.supportedTestImage G) := by
            intro w hw
            let H₀ : Submodule K (Fin 3 → K) :=
              { carrier := {v : Fin 3 → K | v ⬝ᵥ z₀_star = 0}
                add_mem' := fun ha hb => by change _ ⬝ᵥ z₀_star = 0; rw [add_dotProduct, ha, hb, add_zero]
                zero_mem' := by change (0 : Fin 3 → K) ⬝ᵥ z₀_star = 0; exact zero_dotProduct _
                smul_mem' := fun c _ ha => by change _ ⬝ᵥ z₀_star = 0; rw [smul_dotProduct, ha, smul_zero] }
            have hle : alg'.toCoefficients.supportedTestImage G ≤ H₀ := by
              dsimp [Coefficients.supportedTestImage]
              refine iSup_le fun C => ?_
              rw [range_vecMulLinear, Submodule.span_le]
              rintro _ ⟨r, rfl⟩
              have hCz := congrFun (hz₀_ker C.1 C.2) r
              change (C.1 r) ⬝ᵥ z₀_star = 0
              simpa [Matrix.mulVec, dotProduct] using hCz
            exact hle hw
          intro z_star _ hker_z
          have hz_orth : z_star ∈ coordinateOrthogonal (alg'.toCoefficients.supportedTestImage G) := by
            intro w hw
            let Hz : Submodule K (Fin 3 → K) :=
              { carrier := {v : Fin 3 → K | v ⬝ᵥ z_star = 0}
                add_mem' := fun ha hb => by change _ ⬝ᵥ z_star = 0; rw [add_dotProduct, ha, hb, add_zero]
                zero_mem' := by change (0 : Fin 3 → K) ⬝ᵥ z_star = 0; exact zero_dotProduct _
                smul_mem' := fun c _ ha => by change _ ⬝ᵥ z_star = 0; rw [smul_dotProduct, ha, smul_zero] }
            have hle : alg'.toCoefficients.supportedTestImage G ≤ Hz := by
              dsimp [Coefficients.supportedTestImage]
              refine iSup_le fun C => ?_
              rw [range_vecMulLinear, Submodule.span_le]
              rintro _ ⟨r, rfl⟩
              have hCz := congrFun (hker_z C.1 C.2) r
              change (C.1 r) ⬝ᵥ z_star = 0
              simpa [Matrix.mulVec, dotProduct] using hCz
            exact hle hw
          rw [eq_span_singleton_of_mem_of_finrank_eq_one horth1 hz₀_orth hz₀_ne] at hz_orth
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_orth
          intro i hi
          rw [Matrix.mulVec_smul, hzero0 i hi, smul_zero]
        exact eight_plane_p7_exterior_excluded_core alg' hl F hF G hG8 hGF' hv7 hH2 hcol2 hδ0

/-- If a nontrivial linear combination of `(U i, V i)` bilinear scalar forms vanishes identically
    on `A, B : Matrix (Fin 3) (Fin 3) K`, replacing `W` cancels one nonzero term and contradicts
    `U_ne_zero_at_twenty_one alg'.rotate.rotate`. -/
private lemma zero_bilinear_term_impossible_l1 [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (k_star : I) (f_coeff : I → K) (hf_nz : f_coeff k_star ≠ 0)
    (hzero : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      ∑ i : I, f_coeff i * (trace (alg.U i * A) * trace (alg.V i * B)) = 0) :
    False := by
  classical
  let W' : I → Matrix (Fin 3) (Fin 3) K := fun i =>
    if i = k_star then 0 else alg.W i - (f_coeff i * (f_coeff k_star)⁻¹) • alg.W k_star
  have hex : Coefficients.IsExact ⟨alg.U, alg.V, W'⟩ := fun A B => by
    rw [alg.exact_formula A B]
    change (∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i) =
      ∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • W' i
    let c : I → K := fun i => trace (alg.U i * A) * trace (alg.V i * B)
    have hsplit : ∀ g : I → Matrix (Fin 3) (Fin 3) K,
        (∑ i : I, g i) = g k_star + ∑ i ∈ Finset.univ.erase k_star, g i := fun g =>
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ k_star)).symm
    have hc_sum : ∑ i : I, f_coeff i * c i = 0 := hzero A B
    have hc_k : c k_star = - ∑ i ∈ Finset.univ.erase k_star, (f_coeff i * (f_coeff k_star)⁻¹) * c i := by
      have hs := (Finset.add_sum_erase Finset.univ (fun i => f_coeff i * c i) (Finset.mem_univ k_star)).symm
      rw [hs] at hc_sum
      have hmul := congrArg (fun t => t * (f_coeff k_star)⁻¹) hc_sum
      simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
      have hfirst : f_coeff k_star * c k_star * (f_coeff k_star)⁻¹ = c k_star := by
        calc f_coeff k_star * c k_star * (f_coeff k_star)⁻¹
            = (f_coeff k_star * (f_coeff k_star)⁻¹) * c k_star := by ring
          _ = 1 * c k_star := by rw [mul_inv_cancel₀ hf_nz]
          _ = c k_star := one_mul _
      rw [hfirst] at hmul
      have h2 := eq_neg_of_add_eq_zero_left hmul
      rw [h2]; congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit (fun i => c i • alg.W i), hsplit (fun i => c i • W' i)]
    have h0 : c k_star • W' k_star = 0 := by simp [W']
    rw [h0, zero_add]
    have hrhs : ∑ i ∈ Finset.univ.erase k_star, c i • W' i =
        ∑ i ∈ Finset.univ.erase k_star,
          (c i • alg.W i - ((f_coeff i * (f_coeff k_star)⁻¹) * c i) • alg.W k_star) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ k_star := (Finset.mem_erase.mp hi).1
      simp only [W', hne, ↓reduceIte, smul_sub, smul_smul]
      congr 1; congr 1; ring
    rw [hrhs, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_add_neg, ← neg_smul, ← hc_k]
    abel
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := ⟨⟨alg.U, alg.V, W'⟩, hex⟩
  have hW0 : alg'.rotate.rotate.U k_star = 0 := by
    change W' k_star = 0; simp [W']
  haveI : UpstreamW64Capacities K I :=
    { cross_le_seven := fun alg' hl' x₀ z₁ hx₀ hz₁ =>
        (Set.ncard_le_ncard (s := {i : I | alg'.W i ∈ crossSubspaceEp x₀ z₁})
          (t := {i : I | alg'.W i ∈ crossSubspace x₀ z₁})
          (fun _ ⟨f, g, hfg⟩ => ⟨f, g, hfg⟩) (Set.toFinite _)).trans
          (alg'.cross_subspace_capacity_le_seven hl' x₀ z₁ hx₀ hz₁)
      plane_le_eight := fun alg' hl' F' hF' =>
        plane_card_le_eight_unconditional alg' hl' F' hF'
      sub_one_length_ge_twenty_one := fun _ _ alg' =>
        alg'.length_bound_twenty_one rfl rfl rfl }
  exact U_ne_zero_at_twenty_one alg'.rotate.rotate hl k_star hW0

/-- Two distinct labels with proportional `U` and proportional `V` contradict length-`21` minimality. -/
private lemma two_term_proportional_UV_impossible_l1 [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (i₁ i₂ : I) (hne : i₁ ≠ i₂) (c d : K)
    (hV : alg.V i₂ = c • alg.V i₁) (hU : alg.U i₂ = d • alg.U i₁) :
    False := by
  let f : I → K := fun i => if i = i₂ then 1 else if i = i₁ then -(c * d) else 0
  refine zero_bilinear_term_impossible_l1 alg hl i₂ f (by simp [f]) fun A B => ?_
  have hs : (∑ i : I, f i * (trace (alg.U i * A) * trace (alg.V i * B))) =
      f i₂ * (trace (alg.U i₂ * A) * trace (alg.V i₂ * B)) +
      f i₁ * (trace (alg.U i₁ * A) * trace (alg.V i₁ * B)) +
      ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i * (trace (alg.U i * A) * trace (alg.V i * B)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₂),
      ← Finset.add_sum_erase (Finset.univ.erase i₂) _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
    abel
  rw [hs]
  have hrest : ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i * (trace (alg.U i * A) * trace (alg.V i * B)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [f, h1, h2]
  rw [hrest, add_zero]
  simp only [f, ↓reduceIte, hne, one_mul]
  rw [hU, hV, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Concrete tensor representation `U ⊗ V ∈ Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K`. -/
private def pairTensorL1 (U V : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  Matrix.of fun p q => U p.1 p.2 * V q.1 q.2

private lemma pairTensorL1_add_left (U₁ U₂ V : Matrix (Fin 3) (Fin 3) K) :
    pairTensorL1 (U₁ + U₂) V = pairTensorL1 U₁ V + pairTensorL1 U₂ V := by
  ext p q; simp [pairTensorL1, add_mul]

private lemma pairTensorL1_smul_left (c : K) (U V : Matrix (Fin 3) (Fin 3) K) :
    pairTensorL1 (c • U) V = c • pairTensorL1 U V := by
  ext p q; simp [pairTensorL1, mul_assoc]

private lemma pairTensorL1_add_right (U V₁ V₂ : Matrix (Fin 3) (Fin 3) K) :
    pairTensorL1 U (V₁ + V₂) = pairTensorL1 U V₁ + pairTensorL1 U V₂ := by
  ext p q; simp [pairTensorL1, mul_add]

private lemma pairTensorL1_smul_right (c : K) (U V : Matrix (Fin 3) (Fin 3) K) :
    pairTensorL1 U (c • V) = c • pairTensorL1 U V := by
  ext p q; simp [pairTensorL1]; ring

private lemma trace_pair_eq_sum_pairTensorL1 (U V A B : Matrix (Fin 3) (Fin 3) K) :
    trace (U * A) * trace (V * B) =
      ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, pairTensorL1 U V p q * A p.2 p.1 * B q.2 q.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pairTensorL1, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun c₁ _ =>
    Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun c₂ _ => by ring

private lemma pairTensorL1_linear_dep_impossible [Infinite K]
    {m : ℕ} (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (idx : Fin m → I) (hidx_inj : Function.Injective idx)
    (hdep : ¬ LinearIndependent K (fun k : Fin m => pairTensorL1 (alg.U (idx k)) (alg.V (idx k)))) :
    False := by
  classical
  rw [Fintype.linearIndependent_iff] at hdep
  have hex_c : ∃ c : Fin m → K,
      (∑ k : Fin m, c k • pairTensorL1 (alg.U (idx k)) (alg.V (idx k)) = 0) ∧
      ∃ k₀ : Fin m, c k₀ ≠ 0 := by
    by_contra hall
    apply hdep
    intro c hc k₀
    exact Classical.not_not.mp fun hne => hall ⟨c, hc, k₀, hne⟩
  obtain ⟨c, hc, k₀, hk₀⟩ := hex_c
  let f : I → K := fun i => if h : ∃ k, idx k = i then c h.choose else 0
  have hf_k : ∀ k : Fin m, f (idx k) = c k := fun k => by
    have hk : ∃ r, idx r = idx k := ⟨k, rfl⟩
    have heq : hk.choose = k := hidx_inj hk.choose_spec
    simp [f, hk, heq]
  refine zero_bilinear_term_impossible_l1 alg hl (idx k₀) f (by rw [hf_k]; exact hk₀) fun A B => ?_
  let S : Finset I := Finset.univ.image idx
  have hs := Finset.sum_sdiff (Finset.subset_univ S)
    (f := fun i => f i * (trace (alg.U i * A) * trace (alg.V i * B)))
  rw [← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
  have hout : ∑ i ∈ Finset.univ \ S, f i * (trace (alg.U i * A) * trace (alg.V i * B)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hnot : ¬ ∃ k, idx k = i := fun ⟨k, hk⟩ =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      simp [f, hnot]
  rw [hout, zero_add]
  calc ∑ k : Fin m, f (idx k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B))
      = ∑ k : Fin m, c k * (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          pairTensorL1 (alg.U (idx k)) (alg.V (idx k)) p q * A p.2 p.1 * B q.2 q.1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hf_k k, trace_pair_eq_sum_pairTensorL1]
    _ = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          (∑ k : Fin m, c k * pairTensorL1 (alg.U (idx k)) (alg.V (idx k)) p q) * A p.2 p.1 * B q.2 q.1 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
        have h0 := congrFun (congrFun hc p) q
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h0
        rw [h0, zero_mul, zero_mul]

/-- Given two linearly independent vectors `μ₀, μ₁ : Fin 4 → K`, completes `![μ₀, μ₁]`
    with two distinct standard basis vectors `Pi.single k₁ 1, Pi.single k₂ 1` into an invertible
    matrix `M : (Matrix (Fin 4) (Fin 4) K)ˣ`. -/
private lemma exists_unit_matrix_fin4_l1
    (μ₀ μ₁ : Fin 4 → K) (hli : LinearIndependent K ![μ₀, μ₁]) :
    ∃ (k₁ k₂ : Fin 4) (M : (Matrix (Fin 4) (Fin 4) K)ˣ),
      k₁ ≠ k₂ ∧
      (↑M : Matrix (Fin 4) (Fin 4) K) 0 = μ₀ ∧
      (↑M : Matrix (Fin 4) (Fin 4) K) 1 = μ₁ ∧
      (↑M : Matrix (Fin 4) (Fin 4) K) 2 = Pi.single k₁ (1 : K) ∧
      (↑M : Matrix (Fin 4) (Fin 4) K) 3 = Pi.single k₂ (1 : K) := by
  let S₂ : Submodule K (Fin 4 → K) := Submodule.span K (Set.range ![μ₀, μ₁])
  have hS₂ : finrank K S₂ = 2 := by simpa [S₂] using finrank_span_eq_card hli
  have hex1 : ∃ k₁ : Fin 4, Pi.single k₁ (1 : K) ∉ S₂ := by
    by_contra hall
    have hall' : ∀ k : Fin 4, Pi.single k (1 : K) ∈ S₂ := fun k =>
      Classical.not_not.mp fun hk => hall ⟨k, hk⟩
    have htop : S₂ = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ k : Fin 4, v k • Pi.single k (1 : K) := by
        ext k; simp [Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem S₂ fun k _ => Submodule.smul_mem S₂ (v k) (hall' k)
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hS₂
    omega
  obtain ⟨k₁, hk₁_not⟩ := hex1
  have hli3 : LinearIndependent K ![μ₀, μ₁, Pi.single k₁ (1 : K)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • μ₀ + c 1 • μ₁ + c 2 • Pi.single k₁ (1 : K) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra hc2_ne
      apply hk₁_not
      have heq : Pi.single k₁ (1 : K) = (-(c 2)⁻¹ * c 0) • μ₀ + (-(c 2)⁻¹ * c 1) • μ₁ := by
        ext j
        have hj := congrFun hc' j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        have hj' : c 2 * (Pi.single k₁ (1 : K) : Fin 4 → K) j = -(c 0 * μ₀ j + c 1 * μ₁ j) := by
          linear_combination hj
        calc (Pi.single k₁ (1 : K) : Fin 4 → K) j =
              (c 2)⁻¹ * (c 2 * (Pi.single k₁ (1 : K) : Fin 4 → K) j) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc2_ne, one_mul]
          _ = (c 2)⁻¹ * (-(c 0 * μ₀ j + c 1 * μ₁ j)) := by rw [hj']
          _ = (-(c 2)⁻¹ * c 0) * μ₀ j + (-(c 2)⁻¹ * c 1) * μ₁ j := by ring
      rw [heq]
      exact Submodule.add_mem S₂
        (Submodule.smul_mem S₂ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem S₂ _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [hc2, zero_smul, add_zero] at hc'
    have h01 := Fintype.linearIndependent_iff.mp hli ![c 0, c 1] (by simpa [Fin.sum_univ_two] using hc')
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hc2
  let S₃ : Submodule K (Fin 4 → K) := Submodule.span K (Set.range ![μ₀, μ₁, Pi.single k₁ (1 : K)])
  have hS₃ : finrank K S₃ = 3 := by simpa [S₃] using finrank_span_eq_card hli3
  have hex2 : ∃ k₂ : Fin 4, Pi.single k₂ (1 : K) ∉ S₃ := by
    by_contra hall
    have hall' : ∀ k : Fin 4, Pi.single k (1 : K) ∈ S₃ := fun k =>
      Classical.not_not.mp fun hk => hall ⟨k, hk⟩
    have htop : S₃ = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ k : Fin 4, v k • Pi.single k (1 : K) := by
        ext k; simp [Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem S₃ fun k _ => Submodule.smul_mem S₃ (v k) (hall' k)
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hS₃
    omega
  obtain ⟨k₂, hk₂_not⟩ := hex2
  have hne12 : k₁ ≠ k₂ := fun h => hk₂_not (h ▸ Submodule.subset_span ⟨2, rfl⟩)
  let rows : Fin 4 → (Fin 4 → K) := ![μ₀, μ₁, Pi.single k₁ (1 : K), Pi.single k₂ (1 : K)]
  have hli4 : LinearIndependent K rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • μ₀ + c 1 • μ₁ + c 2 • Pi.single k₁ (1 : K) + c 3 • Pi.single k₂ (1 : K) = 0 := by
      simpa [rows, Fin.sum_univ_four, add_assoc] using hc
    have hc3 : c 3 = 0 := by
      by_contra hc3_ne
      apply hk₂_not
      have heq : Pi.single k₂ (1 : K) =
          (-(c 3)⁻¹ * c 0) • μ₀ + (-(c 3)⁻¹ * c 1) • μ₁ + (-(c 3)⁻¹ * c 2) • Pi.single k₁ (1 : K) := by
        ext j
        have hj := congrFun hc' j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        have hj' : c 3 * (Pi.single k₂ (1 : K) : Fin 4 → K) j =
            -(c 0 * μ₀ j + c 1 * μ₁ j + c 2 * (Pi.single k₁ (1 : K) : Fin 4 → K) j) := by
          linear_combination hj
        calc (Pi.single k₂ (1 : K) : Fin 4 → K) j =
              (c 3)⁻¹ * (c 3 * (Pi.single k₂ (1 : K) : Fin 4 → K) j) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc3_ne, one_mul]
          _ = (c 3)⁻¹ * (-(c 0 * μ₀ j + c 1 * μ₁ j + c 2 * (Pi.single k₁ (1 : K) : Fin 4 → K) j)) := by rw [hj']
          _ = (-(c 3)⁻¹ * c 0) * μ₀ j + (-(c 3)⁻¹ * c 1) * μ₁ j +
                (-(c 3)⁻¹ * c 2) * (Pi.single k₁ (1 : K) : Fin 4 → K) j := by ring
      rw [heq]
      exact Submodule.add_mem S₃
        (Submodule.add_mem S₃
          (Submodule.smul_mem S₃ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem S₃ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem S₃ _ (Submodule.subset_span ⟨2, rfl⟩))
    rw [hc3, zero_smul, add_zero] at hc'
    have h012 := Fintype.linearIndependent_iff.mp hli3 ![c 0, c 1, c 2]
      (by simpa [Fin.sum_univ_three, add_assoc] using hc')
    intro i; fin_cases i
    · exact h012 0
    · exact h012 1
    · exact h012 2
    · exact hc3
  let M_mat : Matrix (Fin 4) (Fin 4) K := Matrix.of rows
  have hker : M_mat.vecMulLinear.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ i : Fin 4, c i • rows i = 0 := by
      ext j
      simpa [M_mat, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using congrFun hc j
    ext i
    exact Fintype.linearIndependent_iff.mp hli4 c hsum i
  have hinj : Function.Injective M_mat.vecMulLinear := LinearMap.ker_eq_bot.mp hker
  have hbij : Function.Bijective M_mat.vecMulLinear :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let e_lin : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) := LinearEquiv.ofBijective M_mat.vecMulLinear hbij
  let N_mat : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i => e_lin.symm (Pi.single i (1 : K))
  have hNM : N_mat * M_mat = 1 := by
    ext i j
    have hi : M_mat.vecMulLinear (e_lin.symm (Pi.single i (1 : K))) = Pi.single i (1 : K) :=
      e_lin.apply_symm_apply (Pi.single i (1 : K))
    simpa [N_mat, M_mat, Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun hi j
  have hMN : M_mat * N_mat = 1 := mul_eq_one_comm.mp hNM
  refine ⟨k₁, k₂, ⟨M_mat, N_mat, hMN, hNM⟩, hne12, rfl, rfl, rfl, rfl⟩

/-- `4`-term invertible `4 × 4` pair-column basis change on `ExactAlgorithm`, dropping
    `(visibleTestLabels G).ncard` by `≥ 2` when `idx 2` and `idx 3` are annihilated on `T`. -/
private theorem exactAlgorithm_four_term_pair_basis_change_l1
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (F : Submodule K (Fin 3 → K))
    (idx : Fin 4 → I) (hidx_inj : Function.Injective idx) (hidx_G : ∀ k, idx k ∈ G)
    (hidx_vis : ∀ k, idx k ∈ alg.visibleTestLabels G)
    (M : (Matrix (Fin 4) (Fin 4) K)ˣ) (U' V' : Fin 4 → Matrix (Fin 3) (Fin 3) K)
    (hU'F : ∀ k, (U' k).transpose ∈ matricesInto (S := Fin 3) F)
    (hpairs : ∀ (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 4),
      trace (U' r * A) * trace (V' r * B) = ∑ k : Fin 4, (↑M : Matrix (Fin 4) (Fin 4) K) r k *
        (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)))
    (hzero2 : ∀ C ∈ alg.toCoefficients.supportedTests G,
      trace ((∑ k : Fin 4, (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k 2 • alg.W (idx k)) * C) = 0)
    (hzero3 : ∀ C ∈ alg.toCoefficients.supportedTests G,
      trace ((∑ k : Fin 4, (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k 3 • alg.W (idx k)) * C) = 0) :
    ∃ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F →
        (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F) ∧
      alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G ∧
      alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G \ {idx 2, idx 3} ∧
      (alg'.visibleTestLabels G).ncard + 2 ≤ (alg.visibleTestLabels G).ncard := by
  classical
  let W' : Fin 4 → Matrix (Fin 3) (Fin 3) K :=
    fun r => ∑ k : Fin 4, (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k r • alg.W (idx k)
  let U_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then U' h.choose else alg.U i
  let V_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then V' h.choose else alg.V i
  let W_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then W' h.choose else alg.W i
  have hUV : ∀ k : Fin 4, U_new (idx k) = U' k ∧ V_new (idx k) = V' k ∧ W_new (idx k) = W' k := fun k => by
    have hk : ∃ r, idx r = idx k := ⟨k, rfl⟩
    have heq : hk.choose = k := hidx_inj hk.choose_spec
    simp [U_new, V_new, W_new, hk, heq]
  have hex : Coefficients.IsExact ⟨U_new, V_new, W_new⟩ := fun A B => by
    rw [alg.exact_formula A B]; change (∑ i : I, _) = ∑ i : I, _
    let S := Finset.univ.image idx
    have hsplit : ∀ (f : I → Matrix (Fin 3) (Fin 3) K), (∑ i : I, f i) =
        (∑ k : Fin 4, f (idx k)) + ∑ i ∈ Finset.univ \ S, f i := fun f => by
      have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := f)
      rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
    rw [hsplit (fun i => (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i),
      hsplit (fun i => (trace (U_new i * A) * trace (V_new i * B)) • W_new i)]
    congr 1
    · let f : Fin 4 → K := fun k => trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)
      have h3 : (∑ r : Fin 4, (trace (U_new (idx r) * A) * trace (V_new (idx r) * B)) • W_new (idx r)) =
          ∑ k : Fin 4, f k • alg.W (idx k) := by
        have hstep1 : (∑ r : Fin 4, (trace (U_new (idx r) * A) * trace (V_new (idx r) * B)) • W_new (idx r)) =
            ∑ r : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4,
              ((↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) j r * (↑M : Matrix (Fin 4) (Fin 4) K) r k * f k) • alg.W (idx j) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [(hUV r).1, (hUV r).2.1, (hUV r).2.2, hpairs A B]
          simp only [f, W', Finset.smul_sum, smul_smul, Finset.sum_mul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by congr 1; ring
        rw [hstep1, Finset.sum_comm]
        have hstep2 : (∑ k : Fin 4, ∑ r : Fin 4, ∑ j : Fin 4,
              ((↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) j r * (↑M : Matrix (Fin 4) (Fin 4) K) r k * f k) • alg.W (idx j)) =
            ∑ k : Fin 4, ∑ j : Fin 4,
              ((∑ r : Fin 4, (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) j r * (↑M : Matrix (Fin 4) (Fin 4) K) r k) * f k) • alg.W (idx j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_smul, Finset.sum_mul]
        rw [hstep2]; refine Finset.sum_congr rfl fun k _ => ?_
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
  have hvis_sub : alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G \ {idx 2, idx 3} := by
    intro i hi; rcases hi with ⟨C, hC, hneC⟩; rw [hsup] at hC
    have hne2 : i ≠ idx 2 := fun h2 => by
      subst h2; apply hneC; change trace (W_new (idx 2) * C) = 0
      rw [(hUV 2).2.2]; exact hzero2 C hC
    have hne3 : i ≠ idx 3 := fun h3 => by
      subst h3; apply hneC; change trace (W_new (idx 3) * C) = 0
      rw [(hUV 3).2.2]; exact hzero3 C hC
    refine ⟨?_, ?_⟩
    · by_cases hexk : ∃ k, idx k = i
      · obtain ⟨k, rfl⟩ := hexk; exact hidx_vis k
      · refine ⟨C, hC, ?_⟩; change trace (alg.W i * C) ≠ 0
        have hneC' : trace (W_new i * C) ≠ 0 := hneC
        simp only [W_new, hexk, ↓reduceDIte] at hneC'; exact hneC'
    · rintro (rfl | h3)
      · exact hne2 rfl
      · exact hne3 (Set.mem_singleton_iff.mp h3)
  have hsub2 : ({idx 2, idx 3} : Set I) ⊆ alg.visibleTestLabels G := by
    rintro x (rfl | hx)
    · exact hidx_vis 2
    · rw [Set.mem_singleton_iff.mp hx]; exact hidx_vis 3
  have hnc := Set.ncard_le_ncard hvis_sub (Set.toFinite _)
  rw [Set.ncard_sdiff hsub2 (Set.toFinite _)] at hnc
  have hpair2 : ({idx 2, idx 3} : Set I).ncard = 2 :=
    Set.ncard_pair (fun h => by have := hidx_inj h; omega)
  rw [hpair2] at hnc
  have hge2 : 2 ≤ (alg.visibleTestLabels G).ncard := by
    simpa [hpair2] using Set.ncard_le_ncard hsub2 (Set.toFinite _)
  refine ⟨alg', fun i hiG hiU => ?_, hsup, hvis_sub, by omega⟩
  by_cases hexk : ∃ k, idx k = i
  · obtain ⟨k, rfl⟩ := hexk; simpa [alg', (hUV k).1] using hU'F k
  · simpa [alg', U_new, hexk] using hiU

set_option maxHeartbeats 800000 in
/-- Symmetric helper for two-row `(n₀, n₁, m) = (3, 2, 3)` (`I₁.ncard = 2`): unconditionally
    reaches `False` via `3`-term rank-`1` basis change (`eight_plane_p_le_seven_excluded`) or
    zero-term bilinear dependence (`V'₁ = 0` impossible since `I₁.ncard = 2 < 3`). -/
private theorem leaf1_two_row_323_excluded [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hvG : alg.visibleTestLabels G = G)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ u₀ u₁ : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (hξ₀_supp : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0)
    (hξ₁_supp : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (hT_span : alg.toCoefficients.supportedTests G =
      Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)))
    (I₀ I₁ : Set I) (hI₀_sub : I₀ ⊆ G) (hI₁_sub : I₁ ⊆ G)
    (hI₁_card : I₁.ncard = 2)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ ∧
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0)
    (idx : Fin 3 → I) (hidx_inj : Function.Injective idx)
    (hidx_G : ∀ k, idx k ∈ G)
    (hidx_not0 : ∀ k, idx k ∉ I₀) (hidx_not1 : ∀ k, idx k ∉ I₁)
    (hG_cov : ∀ i ∈ G, i ∈ I₀ ∨ i ∈ I₁ ∨ ∃ k, idx k = i)
    (lam0 lam1 : Fin 3 → K)
    (hlam0_ne : ∀ k, lam0 k ≠ 0) (hlam1_ne : ∀ k, lam1 k ≠ 0)
    (hγ0_ne : ∀ k, alg.toCoefficients.gamma (vecMulVec x₀ f₀) (idx k) ≠ 0)
    (hγ1_ne : ∀ k, alg.toCoefficients.gamma (vecMulVec x₁ f₁) (idx k) ≠ 0)
    (hU_mix : ∀ k : Fin 3, alg.U (idx k) = vecMulVec x₀ (lam0 k • u₀) + vecMulVec x₁ (lam1 k • u₁)) :
    False := by
  classical
  have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf00; exact one_ne_zero hf00.symm
  have hf₁_ne : f₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf11; exact one_ne_zero hf11.symm
  have hrest_hid : ∀ i ∈ G, i ∉ I₀ → i ∉ I₁ → (∀ k, idx k ≠ i) →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 := fun i hiG hi0 hi1 hni => by
    exfalso
    rcases hG_cov i hiG with h | h | ⟨k, hk⟩
    · exact hi0 h
    · exact hi1 h
    · exact hni k hk
  let ξ₀ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₀ f₀
  let ξ₁ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₁ f₁
  have hoff0 : (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) • alg.V (idx k)) = 0 :=
    rt_p02_off_row_vanishing alg G I₀ x₀ x₁ x'₁ f₀ u₀ u₁ h10 h11 hu₁ hξ₀_supp
      idx hidx_inj hidx_G hidx_not0 hI₀_sub (fun i hi => (hI₀_pure i hi).1)
      (fun i hiG hi0 hni => by
        by_cases hi1 : i ∈ I₁
        · exact (hI₁_pure i hi1).2
        · exact (hrest_hid i hiG hi0 hi1 hni).1)
      lam0 lam1 hU_mix
  have hoff1 : (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) • alg.V (idx k)) = 0 :=
    rt_p02_off_row_vanishing alg G I₁ x₁ x₀ x'₀ f₁ u₁ u₀ h01 h00 hu₀ hξ₁_supp
      idx hidx_inj hidx_G hidx_not1 hI₁_sub (fun i hi => (hI₁_pure i hi).1)
      (fun i hiG hi1 hni => by
        by_cases hi0 : i ∈ I₀
        · exact (hI₀_pure i hi0).2
        · exact (hrest_hid i hiG hi0 hi1 hni).2)
      lam1 lam0 (fun k => by rw [hU_mix k, add_comm])
  let V'₀ : Matrix (Fin 3) (Fin 3) K := ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) • alg.V (idx k)
  let V'₁ : Matrix (Fin 3) (Fin 3) K := ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) • alg.V (idx k)
  -- First prove `V'₁ ≠ 0` from `I₁.ncard = 2 < 3`:
  have hV1_ne : V'₁ ≠ 0 := by
    intro hV1
    have htop : (⊤ : Submodule K (Fin 3 → K)) ≤ Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁) := by
      intro q _
      obtain ⟨B, hB⟩ := exists_vecMul_eq_w7 f₁ hf₁_ne q
      have hex := congrArg (fun M => x'₁ ᵥ* M) (alg.rotate.exact_formula B ξ₁)
      have hlhs : x'₁ ᵥ* (ξ₁ * B) = q := by
        dsimp [ξ₁]; rw [vecMul_vecMulVec_mul_w7, h11, one_smul, hB]
      rw [hlhs] at hex
      change q = x'₁ ᵥ* ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i at hex
      let S_mix : Finset I := Finset.univ.image idx
      have hvec_sum :
          x'₁ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i) =
          (∑ k : Fin 3, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k)) • (x'₁ ᵥ* alg.U (idx k))) +
          ∑ i ∈ Finset.univ \ S_mix,
            (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i) := by
        have hlin :
            x'₁ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i) =
            ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i) := by
          ext j
          simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin]
        have hs := Finset.sum_sdiff (Finset.subset_univ S_mix)
          (f := fun i => (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i))
        rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
      rw [hvec_sum] at hex
      have hmix0 : (∑ k : Fin 3, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k)) •
            (x'₁ ᵥ* alg.U (idx k))) = 0 := by
        have heq_u : ∀ k : Fin 3, x'₁ ᵥ* alg.U (idx k) = lam1 k • u₁ := fun k => by
          rw [hU_mix k, vecMul_add_w7, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7,
            h10, h11, zero_smul, one_smul, zero_add]
        simp_rw [heq_u, smul_smul]
        rw [← Finset.sum_smul]
        have htr1 : (∑ k : Fin 3, trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) =
            trace (V'₁ * B) := by
          simp only [V'₁, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [htr1, hV1, Matrix.zero_mul, trace_zero, zero_smul]
      rw [hmix0, zero_add] at hex; rw [hex]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hnot_idx : ∀ k, idx k ≠ i := fun k hk =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      by_cases hi1 : i ∈ I₁
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
      · have hγ1 : alg.toCoefficients.gamma ξ₁ i = 0 := by
          by_cases hiG : i ∈ G
          · by_cases hi0 : i ∈ I₀
            · exact (hI₀_pure i hi0).2
            · exact (hrest_hid i hiG hi0 hi1 hnot_idx).2
          · exact hξ₁_supp i hiG
        rw [hγ1, mul_zero, zero_smul]; exact Submodule.zero_mem _
    have hdim3 : 3 ≤ finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) := by
      have hm := Submodule.finrank_mono htop
      simpa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hm
    have hdim2 : finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) ≤ 2 := by
      have hle : finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) ≤
          ((fun i => x'₁ ᵥ* alg.U i) '' I₁).ncard := by
        simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
          (finrank_span_le_card (R := K) ((fun i => x'₁ ᵥ* alg.U i) '' I₁))
      exact (hle.trans Set.ncard_image_le).trans hI₁_card.le
    omega
  -- Check whether `V'₀ ≠ 0`:
  by_cases hV0_ne : V'₀ ≠ 0
  · let U'₀ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₀ u₀
    let U'₁ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₁ u₁
    have hpair0 : ∀ A B : Matrix (Fin 3) (Fin 3) K, trace (U'₀ * A) * trace (V'₀ * B) =
        ∑ k : Fin 3, alg.toCoefficients.gamma ξ₀ (idx k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B => by
      have hUsum : ∀ k, trace (alg.U (idx k) * A) = lam0 k * trace (U'₀ * A) + lam1 k * trace (U'₁ * A) := fun k => by
        rw [hU_mix k, Matrix.add_mul, trace_add]
        simp only [U'₀, U'₁, vecMulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hUsum]
      have hrhs : (∑ k : Fin 3, alg.toCoefficients.gamma ξ₀ (idx k) *
          ((lam0 k * trace (U'₀ * A) + lam1 k * trace (U'₁ * A)) * trace (alg.V (idx k) * B))) =
          trace (U'₀ * A) * ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) * trace (alg.V (idx k) * B) +
          trace (U'₁ * A) * ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) * trace (alg.V (idx k) * B) := by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrhs]
      have htr0 : (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) * trace (alg.V (idx k) * B)) = trace (V'₀ * B) := by
        simp only [V'₀, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
      have hoff0_tr : (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) * trace (alg.V (idx k) * B)) = 0 := by
        have ht := congrArg (fun M => trace (M * B)) hoff0
        simpa [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul] using ht
      rw [htr0, hoff0_tr, mul_zero, add_zero]
    have hpair1 : ∀ A B : Matrix (Fin 3) (Fin 3) K, trace (U'₁ * A) * trace (V'₁ * B) =
        ∑ k : Fin 3, alg.toCoefficients.gamma ξ₁ (idx k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B => by
      have hUsum' : ∀ k, trace (alg.U (idx k) * A) = lam0 k * trace (U'₀ * A) + lam1 k * trace (U'₁ * A) := fun k => by
        rw [hU_mix k, Matrix.add_mul, trace_add]
        simp only [U'₀, U'₁, vecMulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hUsum']
      have hrhs : (∑ k : Fin 3, alg.toCoefficients.gamma ξ₁ (idx k) *
          ((lam0 k * trace (U'₀ * A) + lam1 k * trace (U'₁ * A)) * trace (alg.V (idx k) * B))) =
          trace (U'₀ * A) * ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) * trace (alg.V (idx k) * B) +
          trace (U'₁ * A) * ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) * trace (alg.V (idx k) * B) := by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrhs]
      have htr1 : (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) * trace (alg.V (idx k) * B)) = trace (V'₁ * B) := by
        simp only [V'₁, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
      have hoff1_tr : (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) * trace (alg.V (idx k) * B)) = 0 := by
        have ht := congrArg (fun M => trace (M * B)) hoff1
        simpa [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul] using ht
      rw [htr1, hoff1_tr, mul_zero, zero_add]
    let μ₀ : Fin 3 → K := fun k => alg.toCoefficients.gamma ξ₀ (idx k)
    let μ₁ : Fin 3 → K := fun k => alg.toCoefficients.gamma ξ₁ (idx k)
    have hli_μ : LinearIndependent K ![μ₀, μ₁] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : c 0 • μ₀ + c 1 • μ₁ = 0 := by simpa [Fin.sum_univ_two] using hc
      have hcomb : ∀ A B : Matrix (Fin 3) (Fin 3) K,
          c 0 * (trace (U'₀ * A) * trace (V'₀ * B)) + c 1 * (trace (U'₁ * A) * trace (V'₁ * B)) = 0 := fun A B => by
        rw [hpair0 A B, hpair1 A B, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk := congrFun hc' k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, μ₀, μ₁] at hk
        calc c 0 * (μ₀ k * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B))) +
              c 1 * (μ₁ k * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)))
            = (c 0 * μ₀ k + c 1 * μ₁ k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := by ring
          _ = 0 := by rw [hk, zero_mul]
      obtain ⟨u'₀, hu'₀⟩ := exists_dotProduct_eq_one_w7 u₀ hu₀
      obtain ⟨u'₁, hu'₁⟩ := exists_dotProduct_eq_one_w7 u₁ hu₁
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hV0_ne
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hr₀
      obtain ⟨r₁, hr₁⟩ := Function.ne_iff.mp hV1_ne
      obtain ⟨c₁, hc₁⟩ := Function.ne_iff.mp hr₁
      have htr_single : ∀ (M : Matrix (Fin 3) (Fin 3) K) (r c : Fin 3),
          trace (M * Matrix.single c r (1 : K)) = M r c := fun M r c => by
        fin_cases r <;> fin_cases c <;>
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
      have hc0_eq : c 0 = 0 := by
        have h := hcomb (vecMulVec u'₀ x'₀) (Matrix.single c₀ r₀ (1 : K))
        rw [trace_vecMulVec_mul_vecMulVec_w7, trace_vecMulVec_mul_vecMulVec_w7,
          dotProduct_comm u₀ u'₀, h00, h01, hu'₀, htr_single V'₀ r₀ c₀] at h
        simp only [one_mul, zero_mul, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right hc₀
      have hc1_eq : c 1 = 0 := by
        have h := hcomb (vecMulVec u'₁ x'₁) (Matrix.single c₁ r₁ (1 : K))
        rw [trace_vecMulVec_mul_vecMulVec_w7, trace_vecMulVec_mul_vecMulVec_w7,
          dotProduct_comm u₁ u'₁, h10, h11, hu'₁, htr_single V'₁ r₁ c₁] at h
        simp only [one_mul, zero_mul, mul_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_right hc₁
      intro i; fin_cases i <;> assumption
    obtain ⟨k_star, M, hM0, hM1, hM2⟩ := exists_unit_matrix_with_standard_third_row μ₀ μ₁ hli_μ
    let U' : Fin 3 → Matrix (Fin 3) (Fin 3) K := ![U'₀, U'₁, alg.U (idx k_star)]
    let V' : Fin 3 → Matrix (Fin 3) (Fin 3) K := ![V'₀, V'₁, alg.V (idx k_star)]
    have hUF_vec : ∀ (x : Fin 3 → K) (hx : x ∈ F) (u : Fin 3 → K),
        (vecMulVec x u).transpose ∈ matricesInto (S := Fin 3) F := fun x hx u =>
      ⟨fun s => ⟨u s • x, Submodule.smul_mem F (u s) hx⟩, by ext s j; exact mul_comm _ _⟩
    have hU'F : ∀ r : Fin 3, (U' r).transpose ∈ matricesInto (S := Fin 3) F := fun r => by
      fin_cases r
      · exact hUF_vec x₀ hx₀F u₀
      · exact hUF_vec x₁ hx₁F u₁
      · exact hGF (idx k_star) (hidx_G k_star)
    have hpairs : ∀ (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 3),
        trace (U' r * A) * trace (V' r * B) = ∑ k : Fin 3, (↑M : Matrix (Fin 3) (Fin 3) K) r k *
          (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B r => by
      fin_cases r
      · simpa [U', V', hM0, μ₀] using hpair0 A B
      · simpa [U', V', hM1, μ₁] using hpair1 A B
      · simp [U', V', hM2, Pi.single_apply]
    have hW2_ann : ∀ (ξ : Matrix (Fin 3) (Fin 3) K) (μ : Fin 3 → K),
        (∀ k, μ k = alg.toCoefficients.gamma ξ (idx k)) →
        (∃ r : Fin 3, r.1 < 2 ∧ (↑M : Matrix (Fin 3) (Fin 3) K) r = μ) →
        trace ((∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)) * ξ) = 0 := by
      intro ξ μ hμ ⟨r, hr_lt, hr⟩
      have heq : (∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)) * ξ =
          ∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • (alg.W (idx k) * ξ) := by
        simp [Matrix.sum_mul, Matrix.smul_mul]
      rw [heq, trace_sum]
      have htr : (∑ k : Fin 3, trace ((↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • (alg.W (idx k) * ξ))) =
          ∑ k : Fin 3, (↑M : Matrix (Fin 3) (Fin 3) K) r k * (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [trace_smul, smul_eq_mul, ← show alg.toCoefficients.gamma ξ (idx k) = trace (alg.W (idx k) * ξ) from rfl,
          ← hμ k, ← hr, mul_comm]
      rw [htr]
      have hM_mul : (∑ k : Fin 3, (↑M : Matrix (Fin 3) (Fin 3) K) r k * (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2) =
          (if r.1 = 2 then (1 : K) else 0) := by
        have h1 := congrFun (congrFun (Units.mul_inv M) r) 2
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h1
      rw [hM_mul]
      have hne2 : r.1 ≠ 2 := by omega
      simp [hne2]
    have hzero2 : ∀ C ∈ alg.toCoefficients.supportedTests G,
        trace ((∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)) * C) = 0 := by
      intro C hC; rw [hT_span] at hC
      induction hC using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | hx1
        · exact hW2_ann ξ₀ μ₀ (fun _ => rfl) ⟨0, by decide, hM0⟩
        · rw [Set.mem_singleton_iff.mp hx1]; exact hW2_ann ξ₁ μ₁ (fun _ => rfl) ⟨1, by decide, hM1⟩
      | zero => simp
      | add x y _ _ ihx ihy => rw [Matrix.mul_add, trace_add, ihx, ihy, add_zero]
      | smul c x _ ihx => rw [Matrix.mul_smul, trace_smul, ihx, smul_zero]
    obtain ⟨alg', hGF'_imp, _, _, hdrop⟩ :=
      exactAlgorithm_three_term_pair_basis_change alg G F idx hidx_inj hidx_G
        (fun k => by rw [hvG]; exact hidx_G k) M U' V' hU'F hpairs hzero2
    have hGF' : ∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F :=
      fun i hi => hGF'_imp i hi (hGF i hi)
    have hv_alg8 : (alg.visibleTestLabels G).ncard = 8 := by rw [hvG, hG8]
    exact eight_plane_p_le_seven_excluded alg' hl F hF G hG8 hGF' (by omega)
  · -- `V'₀ = 0`:
    have hV0_0 : V'₀ = 0 := not_not.mp hV0_ne
    -- Case split: are `(lam0, lam1)` proportional on `Fin 3`?
    by_cases hprop : ∃ c : K, ∀ k : Fin 3, lam0 k = c * lam1 k
    · obtain ⟨c, hc⟩ := hprop
      have hc_ne : c ≠ 0 := fun hz => hlam0_ne 0 (by rw [hc 0, hz, zero_mul])
      -- Wait: `lam0 k = c * lam1 k` makes `V'₁`... wait: check `hoff1` (`∑ k, γ₁ k * lam0 k • V k = 0`):
      have hV1_0 : V'₁ = 0 := by
        calc V'₁ = c⁻¹ • (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * (c * lam1 k)) • alg.V (idx k)) := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [smul_smul]; congr 1; symm
              calc c⁻¹ * (alg.toCoefficients.gamma ξ₁ (idx k) * (c * lam1 k))
                  = (c⁻¹ * c) * (alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) := by ring
                _ = alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k := by rw [inv_mul_cancel₀ hc_ne, one_mul]
          _ = c⁻¹ • (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) • alg.V (idx k)) := by
              congr 1; exact Finset.sum_congr rfl fun k _ => by rw [hc k]
          _ = 0 := by rw [hoff1, smul_zero]
      exact hV1_ne hV1_0
    · -- Non-proportional `(lam0, lam1)`: `∃ k₁ k₂, lam0 k₁ * lam1 k₂ - lam0 k₂ * lam1 k₁ ≠ 0`:
      have hex_det : ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ lam0 k₁ * lam1 k₂ - lam0 k₂ * lam1 k₁ ≠ 0 := by
        by_contra hall; apply hprop
        refine ⟨lam0 0 * (lam1 0)⁻¹, fun k => ?_⟩
        by_cases hk0 : k = 0
        · rw [hk0]; field_simp [hlam1_ne 0]
        · have hdet : lam0 0 * lam1 k - lam0 k * lam1 0 = 0 :=
            Classical.not_not.mp fun hnz => hall ⟨0, k, Ne.symm hk0, hnz⟩
          have h1 : lam0 k * lam1 0 = lam0 0 * lam1 k := eq_of_sub_eq_zero hdet |>.symm
          calc lam0 k = (lam0 k * lam1 0) * (lam1 0)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (hlam1_ne 0), mul_one]
            _ = (lam0 0 * lam1 k) * (lam1 0)⁻¹ := by rw [h1]
            _ = lam0 0 * (lam1 0)⁻¹ * lam1 k := by ring
      obtain ⟨k₁, k₂, hne12, hdet_ne⟩ := hex_det
      -- Let `k₀` be the remaining index in `Fin 3` (`k₀ ≠ k₁, k₀ ≠ k₂`):
      have hex_k0 : ∃ k₀ : Fin 3, k₀ ≠ k₁ ∧ k₀ ≠ k₂ := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | contradiction | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
      obtain ⟨k₀, hne01, hne02⟩ := hex_k0
      -- Express `V (idx k₁)` and `V (idx k₂)` as scalar multiples of `V (idx k₀)`:
      have hsum_lam0 : ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) • alg.V (idx k) = 0 := hV0_0
      have hsum_lam1 : ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) • alg.V (idx k) = 0 := hoff0
      have hsplit3 : ∀ g : Fin 3 → Matrix (Fin 3) (Fin 3) K,
          (∑ k : Fin 3, g k) = g k₀ + g k₁ + g k₂ := fun g => by
        have hu : (Finset.univ : Finset (Fin 3)) = {k₀, k₁, k₂} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          omega
        rw [hu, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, add_assoc]





      rw [hsplit3] at hsum_lam0 hsum_lam1
      let W0 : Matrix (Fin 3) (Fin 3) K := alg.toCoefficients.gamma ξ₀ (idx k₀) • alg.V (idx k₀)
      let W1 : Matrix (Fin 3) (Fin 3) K := alg.toCoefficients.gamma ξ₀ (idx k₁) • alg.V (idx k₁)
      let W2 : Matrix (Fin 3) (Fin 3) K := alg.toCoefficients.gamma ξ₀ (idx k₂) • alg.V (idx k₂)
      have hE0 : lam0 k₀ • W0 + lam0 k₁ • W1 + lam0 k₂ • W2 = 0 := by
        simpa [W0, W1, W2, smul_smul, mul_comm] using hsum_lam0
      have hE1 : lam1 k₀ • W0 + lam1 k₁ • W1 + lam1 k₂ • W2 = 0 := by
        simpa [W0, W1, W2, smul_smul, mul_comm] using hsum_lam1
      -- Eliminate `W2` for `W1` and `W1` for `W2`:
      have hcomb1 : (lam0 k₁ * lam1 k₂ - lam0 k₂ * lam1 k₁) • W1 =
          (-(lam0 k₀ * lam1 k₂ - lam0 k₂ * lam1 k₀)) • W0 := by
        ext r c
        have hr0 := congrFun (congrFun hE0 r) c
        have hr1 := congrFun (congrFun hE1 r) c
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hr0 hr1 ⊢
        linear_combination lam1 k₂ * hr0 - lam0 k₂ * hr1
      have hcomb2 : (lam0 k₁ * lam1 k₂ - lam0 k₂ * lam1 k₁) • W2 =
          (-(lam0 k₁ * lam1 k₀ - lam0 k₀ * lam1 k₁)) • W0 := by
        ext r c
        have hr0 := congrFun (congrFun hE0 r) c
        have hr1 := congrFun (congrFun hE1 r) c
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hr0 hr1 ⊢
        linear_combination -lam1 k₁ * hr0 + lam0 k₁ * hr1
      have helim (D g h v w a : K) (hd : D ≠ 0) (hg : g ≠ 0)
          (he : D * (g * v) = -a * (h * w)) :
          v = g⁻¹ * h * (-a * D⁻¹) * w := by
        calc
          v = g⁻¹ * (D⁻¹ * (D * (g * v))) := by rw [inv_mul_cancel_left₀ hd, inv_mul_cancel_left₀ hg]
          _ = _ := by rw [he]; ring
      let d_V : Fin 3 → K := fun k =>
        if k = k₀ then 1
        else if k = k₁ then
          (alg.toCoefficients.gamma ξ₀ (idx k₁))⁻¹ * (alg.toCoefficients.gamma ξ₀ (idx k₀)) *
            (-(lam0 k₀ * lam1 k₂ - lam0 k₂ * lam1 k₀) * (lam0 k₁ * lam1 k₂ - lam0 k₂ * lam1 k₁)⁻¹)
        else
          (alg.toCoefficients.gamma ξ₀ (idx k₂))⁻¹ * (alg.toCoefficients.gamma ξ₀ (idx k₀)) *
            (-(lam0 k₁ * lam1 k₀ - lam0 k₀ * lam1 k₁) * (lam0 k₁ * lam1 k₂ - lam0 k₂ * lam1 k₁)⁻¹)
      have hV_col : ∀ k : Fin 3, alg.V (idx k) = d_V k • alg.V (idx k₀) := fun k => by
        by_cases hk0 : k = k₀
        · subst hk0; simp [d_V]
        · by_cases hk1 : k = k₁
          · subst hk1; simp only [d_V, hk0, ↓reduceIte]
            ext r c
            have hc1 := congrFun (congrFun hcomb1 r) c
            simp only [Matrix.smul_apply, smul_eq_mul, W0, W1] at hc1 ⊢
            have hdet := hdet_ne
            have hγ : alg.toCoefficients.gamma ξ₀ (idx k) ≠ 0 := hγ0_ne k
            exact helim _ _ _ _ _ _ hdet hγ hc1

          · have hk2 : k = k₂ := by omega
            subst hk2; simp only [d_V, hk0, hk1, ↓reduceIte]
            ext r c
            have hc2 := congrFun (congrFun hcomb2 r) c
            simp only [Matrix.smul_apply, smul_eq_mul, W0, W2] at hc2 ⊢
            have hdet := hdet_ne
            have hγ : alg.toCoefficients.gamma ξ₀ (idx k) ≠ 0 := hγ0_ne k
            exact helim _ _ _ _ _ _ hdet hγ hc2

      -- Now all `3` tensors `pairTensorL1 (alg.U (idx k)) (alg.V (idx k))` lie in a `2`-D submodule!
      let T₀ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K := pairTensorL1 (vecMulVec x₀ u₀) (alg.V (idx k₀))
      let T₁ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K := pairTensorL1 (vecMulVec x₁ u₁) (alg.V (idx k₀))
      let L2 : Submodule K (Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) := Submodule.span K ({T₀, T₁} : Set _)
      have hdim_le2 : finrank K L2 ≤ 2 := by
        refine (finrank_span_le_card (R := K) ({T₀, T₁} : Set _)).trans ?_
        rw [← Set.ncard_eq_toFinset_card']
        exact (Set.ncard_insert_le _ _).trans (by simp)
      have hmemL2 : ∀ k : Fin 3, pairTensorL1 (alg.U (idx k)) (alg.V (idx k)) ∈ L2 := fun k => by
        rw [hU_mix k, hV_col k, pairTensorL1_smul_right, pairTensorL1_add_left]
        have hsm0 : pairTensorL1 (vecMulVec x₀ (lam0 k • u₀)) (alg.V (idx k₀)) = lam0 k • T₀ := by
          rw [show vecMulVec x₀ (lam0 k • u₀) = lam0 k • vecMulVec x₀ u₀ from by ext a b; simp [vecMulVec, mul_comm, mul_left_comm],
            pairTensorL1_smul_left]
        have hsm1 : pairTensorL1 (vecMulVec x₁ (lam1 k • u₁)) (alg.V (idx k₀)) = lam1 k • T₁ := by
          rw [show vecMulVec x₁ (lam1 k • u₁) = lam1 k • vecMulVec x₁ u₁ from by ext a b; simp [vecMulVec, mul_comm, mul_left_comm],
            pairTensorL1_smul_left]
        rw [hsm0, hsm1]
        exact Submodule.smul_mem L2 _ (Submodule.add_mem L2
          (Submodule.smul_mem L2 _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem L2 _ (Submodule.subset_span (Or.inr rfl))))
      have hnot_li : ¬ LinearIndependent K (fun k : Fin 3 => pairTensorL1 (alg.U (idx k)) (alg.V (idx k))) := fun hli => by
        let P_sp : Submodule K (Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :=
          Submodule.span K (Set.range fun k : Fin 3 => pairTensorL1 (alg.U (idx k)) (alg.V (idx k)))
        have h3 : finrank K P_sp = 3 := by simpa [P_sp] using finrank_span_eq_card hli
        have hle : P_sp ≤ L2 := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hmemL2 k)
        have hfm := Submodule.finrank_mono hle
        omega
      exact pairTensorL1_linear_dep_impossible alg hl idx hidx_inj hnot_li

set_option maxHeartbeats 4500000 in
/-- **Leaf 1 (`p = 8`) Unconditional Exterior Exclusion (`[IsAlgClosed K]`)**:
    Discharges `RemainingEightPlaneExteriorSubleaves.p8_delta_pos_exterior_excluded` across
    `δ = 0`, `S₀ = 0` (`δ ≥ 2` or `(8, 1)` pure `(4, 4)`), and `(δ = 1, finrank K S₀.range = 1)`
    (single-row `m = 2`, two-row `m = 2`, two-row `m = 3`, two-row `m = 4`). -/
theorem eight_plane_p8_exterior_excluded_core [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv8 : (alg.visibleTestLabels G).ncard = 8)
    (hrow2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2)
    (hcol2 : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2) :
    False := by
  classical
  haveI : UpstreamW64Capacities K I :=
    { cross_le_seven := fun alg' hl' x₀ z₁ hx₀ hz₁ =>
        (Set.ncard_le_ncard (s := {i : I | alg'.W i ∈ crossSubspaceEp x₀ z₁})
          (t := {i : I | alg'.W i ∈ crossSubspace x₀ z₁})
          (fun _ ⟨f, g, hfg⟩ => ⟨f, g, hfg⟩) (Set.toFinite _)).trans
          (alg'.cross_subspace_capacity_le_seven hl' x₀ z₁ hx₀ hz₁)
      plane_le_eight := fun alg' hl' F' hF' =>
        plane_card_le_eight_unconditional alg' hl' F' hF'
      sub_one_length_ge_twenty_one := fun _ _ alg' =>
        alg'.length_bound_twenty_one rfl rfl rfl }
  have hvG : alg.visibleTestLabels G = G :=
    Set.eq_of_subset_of_ncard_le (alg.visibleTestLabels_subset G) (by rw [hG8, hv8])
  obtain ⟨x₀, x₁, x'₀, x'₁, f₀, f₁, z₀, z₁, z_star, hx₀F, hx₁F, _, hF_span,
      h00, h01, h10, h11, _, _, hf00, hf01, hf10, hf11, hz_ne, hf0z, hf1z, _,
      hξ₀_T, hξ₁_T, hT_span⟩ :=
    alg.eight_plane_regular_rank_one_basis_of_row_dim_two hl F hF G hG8 hGF hrow2
  have hex_c : ∃ c_reg : K, c_reg ≠ 0 ∧
      ∀ i : G, alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 ≠ 0 := by
    let bad : Finset K := insert 0 (Finset.univ.image fun i : G =>
      -(alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1) *
        (alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1)⁻¹)
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
    have hc_ne : c ≠ 0 := fun h => hc (h ▸ Finset.mem_insert_self 0 _)
    refine ⟨c, hc_ne, fun i h0 => ?_⟩
    have hlin : alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 +
        c * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 = 0 := by
      simpa [Coefficients.gamma, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul] using h0
    by_cases h1 : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 = 0
    · rw [h1, mul_zero, add_zero] at hlin
      obtain ⟨C, hCT, hCg⟩ := (hvG.symm ▸ i.2 : i.1 ∈ alg.visibleTestLabels G)
      rw [hT_span] at hCT; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hCT
      apply hCg
      simp only [Coefficients.gamma] at hlin h1 ⊢
      simp [map_add, map_smul, hlin, h1]
    · apply hc; refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      field_simp [h1]; linear_combination -hlin
  obtain ⟨c_reg, hc_reg, hcG⟩ := hex_c
  have hvan_out : ∀ i ∈ G, i ∉ G →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 := fun _ hi hn => False.elim (hn hi)
  obtain ⟨S₀, hbound, hS0_cols, hm1, hm2⟩ :=
    regular_basis_m1_excluded_and_m2_same_V alg G G x₀ x₁ f₀ f₁ z₀ z₁ z_star
      hf00 hf01 hf10 hf11 hf0z hf1z hz_ne hξ₀_T hξ₁_T hvan_out c_reg hc_reg hcG x'₀ x'₁ h00 h01 h10 h11
  rw [hG8] at hbound
  let δ := finrank K (Submodule.span K (Set.range fun i : G => alg.V i.1 *ᵥ z_star))
  change finrank K S₀.range + 6 + δ ≤ 8 at hbound
  by_cases hδ0 : δ = 0
  · have hbot : Submodule.span K (Set.range fun i : G => alg.V i.1 *ᵥ z_star) = ⊥ :=
      Submodule.finrank_eq_zero.mp hδ0
    have hVz0 : ∀ i ∈ G, alg.V i *ᵥ z_star = 0 := fun i hi =>
      (Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    exact eight_plane_p8_delta_zero_excluded alg hl F hF G hG8 hGF z_star hz_ne hVz0
  · by_cases hS0_0 : finrank K S₀.range = 0
    · -- `S₀.range = 0` → pure `(4, 4)` → `ext_four_four_pure_excluded`:
      let liftG : (alg.visibleTestLabels G → K) →ₗ[K] (G → K) :=
        { toFun := fun w i => w ⟨i.1, hvG.symm ▸ i.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let S₀' : (alg.visibleTestLabels G → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K :=
        S₀.comp liftG
      have hS0'_rk0 : finrank K S₀'.range = 0 := by
        have hle : S₀'.range ≤ S₀.range := by
          rintro _ ⟨w, rfl⟩; exact ⟨liftG w, rfl⟩
        have hm := Submodule.finrank_mono hle
        omega
      have hS0'_cols : ∀ (i : alg.visibleTestLabels G) (j : Fin 3),
          let d_i := alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 /
            alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1
          (S₀' (Pi.single i 1)) j 0 = d_i * (x'₀ ᵥ* alg.U i.1) j ∧
          (S₀' (Pi.single i 1)) j 1 = ((d_i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j := fun i j => by
        have hpi : liftG (Pi.single i (1 : K)) = Pi.single (⟨i.1, alg.visibleTestLabels_subset G i.2⟩ : G) (1 : K) := by
          ext k
          change (Pi.single i (1 : K) : alg.visibleTestLabels G → K) ⟨k.1, hvG.symm ▸ k.2⟩ = (Pi.single (⟨i.1, alg.visibleTestLabels_subset G i.2⟩ : G) (1 : K) : G → K) k
          by_cases hk : k.1 = i.1
          · have h1 : (⟨k.1, hvG.symm ▸ k.2⟩ : alg.visibleTestLabels G) = i := Subtype.ext hk
            have h2 : k = (⟨i.1, alg.visibleTestLabels_subset G i.2⟩ : G) := Subtype.ext hk
            rw [h1, h2]; simp
          · have h1 : (⟨k.1, hvG.symm ▸ k.2⟩ : alg.visibleTestLabels G) ≠ i := fun h => hk (congrArg Subtype.val h)
            have h2 : k ≠ (⟨i.1, alg.visibleTestLabels_subset G i.2⟩ : G) := fun h => hk (congrArg Subtype.val h)
            simp [h1, h2]
        change (S₀ (liftG (Pi.single i 1))) j 0 = _ ∧
          (S₀ (liftG (Pi.single i 1))) j 1 = _
        rw [hpi]
        simpa using hS0_cols ⟨i.1, alg.visibleTestLabels_subset G i.2⟩ j
      obtain ⟨I₀, I₁, hG_split, hdisj, hI₀_4, hI₁_4, hI₀_pure, hI₁_pure⟩ :=
        eight_plane_p8_S0_zero_forces_four_four_pure alg hl F hF G hG8 hGF hv8
          x₀ x₁ x'₀ x'₁ f₀ f₁ hF_span h00 h01 h10 h11 c_reg hc_reg (fun i => hcG ⟨i.1, alg.visibleTestLabels_subset G i.2⟩) S₀' hS0'_rk0 hS0'_cols
      exact ext_four_four_pure_excluded alg hl F hF G I₀ I₁ hG8 hGF
        x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hx₀F hx₁F hF_span h00 h01 h10 h11 hf00 hf01 hf10 hf11
        hξ₀_T hξ₁_T hG_split hdisj (fun i hi => (hI₀_pure i hi).1) (fun i hi => (hI₁_pure i hi).1)
    · -- Remaining case: `δ = 1` and `finrank K S₀.range = 1`:
      have hS0_rk1 : finrank K S₀.range = 1 := by omega
      have hx₀_ne : x₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h00; exact one_ne_zero h00.symm
      have hx₁_ne : x₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h11; exact one_ne_zero h11.symm
      have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf00; exact one_ne_zero hf00.symm
      have hf₁_ne : f₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf11; exact one_ne_zero hf11.symm





      have hξ₀_supp : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 :=
        (Coefficients.mem_supportedTests _ _ _).mp hξ₀_T
      have hξ₁_supp : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 :=
        (Coefficients.mem_supportedTests _ _ _).mp hξ₁_T
      have hS0_ex : ∃ i₀ : G, S₀ (Pi.single i₀ (1 : K)) ≠ 0 := by
        by_contra! hall0
        have h0S : S₀ = 0 := LinearMap.ext fun w => by
          have hw : w = ∑ i : G, w i • Pi.single i (1 : K) := by
            ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
          rw [hw, map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hall0 i, smul_zero]
        rw [h0S, LinearMap.range_zero, finrank_bot] at hS0_rk1; omega
      obtain ⟨i₀, hi₀_ne⟩ := hS0_ex
      let H := S₀ (Pi.single i₀ (1 : K))
      have hH_ne : H ≠ 0 := hi₀_ne
      let u₀ : Fin 3 → K := fun j => H j 0
      let u₁ : Fin 3 → K := fun j => H j 1
      have hcoeff_H : ∀ i : G, ∃ r : K, S₀ (Pi.single i (1 : K)) = r • H := fun i =>
        (Submodule.mem_span_singleton.mp
          ((eq_span_singleton_of_mem_of_finrank_eq_one hS0_rk1 (LinearMap.mem_range_self S₀ (Pi.single i₀ 1)) hi₀_ne) ▸
            LinearMap.mem_range_self S₀ (Pi.single i 1))).imp (fun _ h => h.symm)
      let d : G → K := fun i => alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 /
        alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1
      have cols (i : G) (j : Fin 3) :
          S₀ (Pi.single i 1) j 0 = d i * (x'₀ ᵥ* alg.U i.1) j ∧
          S₀ (Pi.single i 1) j 1 = (d i - c_reg⁻¹) * c_reg⁻¹ * (x'₁ ᵥ* alg.U i.1) j :=
        hS0_cols i j
      let S_fin : Finset G := Finset.univ.filter fun i : G => S₀ (Pi.single i 1) ≠ 0
      have hS_ge2 : 2 ≤ S_fin.card := by
        have hS_pos : 1 ≤ S_fin.card := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_ne⟩⟩
        have hS_ne1 : S_fin.card ≠ 1 := fun hc1 => by
          obtain ⟨i_only, hi_eq⟩ := Finset.card_eq_one.mp hc1
          have him : i_only ∈ S_fin := by rw [hi_eq]; simp
          refine hm1 i_only (V_ne_zero_at_twenty_one alg hl i_only.1) (Finset.mem_filter.mp him).2 fun j hj => ?_
          exact not_not.mp fun hnz => hj (Finset.mem_singleton.mp (hi_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩))
        omega
      have hd_iff_0 : ∀ i : G, alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 = 0 ↔ d i = 0 := fun i => by
        dsimp [d]
        exact ⟨fun h0 => by rw [h0, zero_div], fun h0 => (div_eq_zero_iff.mp h0).elim id (fun hc0 => absurd hc0 (hcG i))⟩
      have hd_iff_c : ∀ i : G, alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 = 0 ↔ d i = c_reg⁻¹ := fun i => by
        dsimp [d]; constructor
        · intro h0
          have hlin : alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 =
              c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 := by
            simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, zero_add]
          have h1_nz : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 ≠ 0 := fun h1_0 =>
            hcG i (by rw [hlin, h1_0, mul_zero])
          rw [hlin]; field_simp [hc_reg, h1_nz]
        · intro hdc
          have h3 := (div_eq_iff (hcG i)).mp hdc
          have h4 : c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 =
              alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 := by
            rw [h3, ← mul_assoc, mul_inv_cancel₀ hc_reg, one_mul]
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4
          linear_combination -h4
      -- Case split: `u₀ ≠ 0 ∧ u₁ ≠ 0` (Two-row defect) vs `u₀ = 0 ∨ u₁ = 0` (Single-row defect):
      by_cases hboth_u : u₀ ≠ 0 ∧ u₁ ≠ 0
      · have hS_supp_mix : ∀ i ∈ S_fin, d i ≠ 0 ∧ d i ≠ c_reg⁻¹ := fun i hi => by
          have hne0 := (Finset.mem_filter.mp hi).2
          obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
          have hr_ne : r_i ≠ 0 := fun hz => hne0 (by rw [hr_eq, hz, zero_smul])
          refine ⟨fun hd0 => hboth_u.1 (by
            ext j; have h0 := (cols i j).1; rw [hd0, zero_mul, hr_eq, Matrix.smul_apply, smul_eq_mul] at h0
            exact (mul_eq_zero.mp h0).resolve_left hr_ne), fun hdc => hboth_u.2 (by
            ext j; have h1 := (cols i j).2; rw [hdc, sub_self, zero_mul, zero_mul, hr_eq, Matrix.smul_apply, smul_eq_mul] at h1
            exact (mul_eq_zero.mp h1).resolve_left hr_ne)⟩
        let I₀ : Set I := {i ∈ G | ∃ hi : i ∈ G, S₀ (Pi.single ⟨i, hi⟩ 1) = 0 ∧ d ⟨i, hi⟩ = 0}
        let I₁ : Set I := {i ∈ G | ∃ hi : i ∈ G, S₀ (Pi.single ⟨i, hi⟩ 1) = 0 ∧ d ⟨i, hi⟩ = c_reg⁻¹}
        let S_set : Set I := {i ∈ G | ∃ hi : i ∈ G, S₀ (Pi.single ⟨i, hi⟩ 1) ≠ 0}
        have hI₀_sub : I₀ ⊆ G := fun _ h => h.1
        have hI₁_sub : I₁ ⊆ G := fun _ h => h.1
        have hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ ∧
            alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 := by
          rintro i ⟨hiG, _, hS0_i, hd0⟩
          have hu1 : x'₁ ᵥ* alg.U i = 0 := by
            ext j; have h1 := (cols ⟨i, hiG⟩ j).2
            rw [hS0_i, Matrix.zero_apply, hd0, zero_sub] at h1
            exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc_reg)) (inv_ne_zero hc_reg))
          have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i hiG)
          rw [hu1] at hU; have h0v : vecMulVec x₁ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
          rw [h0v, add_zero] at hU
          exact ⟨⟨x'₀ ᵥ* alg.U i, hU.symm⟩, (hd_iff_0 ⟨i, hiG⟩).mpr hd0⟩
        have hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ ∧
            alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 := by
          rintro i ⟨hiG, _, hS0_i, hdc⟩
          have hu0 : x'₀ ᵥ* alg.U i = 0 := by
            ext j; have h0 := (cols ⟨i, hiG⟩ j).1
            rw [hS0_i, Matrix.zero_apply, hdc] at h0
            exact (mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero hc_reg)
          have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i hiG)
          rw [hu0] at hU; have h0v : vecMulVec x₀ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
          rw [h0v, zero_add] at hU
          exact ⟨⟨x'₁ ᵥ* alg.U i, hU.symm⟩, (hd_iff_c ⟨i, hiG⟩).mpr hdc⟩
        have hS_mix_U : ∀ i : G, i ∈ S_fin → ∃ r_i : K, r_i ≠ 0 ∧
            x'₀ ᵥ* alg.U i.1 = (r_i * (d i)⁻¹) • u₀ ∧
            x'₁ ᵥ* alg.U i.1 = (r_i * ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹) • u₁ := fun i hi => by
          obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
          have hr_ne : r_i ≠ 0 := fun hz => (Finset.mem_filter.mp hi).2 (by rw [hr_eq, hz, zero_smul])
          obtain ⟨hd0, hdc⟩ := hS_supp_mix i hi
          refine ⟨r_i, hr_ne, ?_, ?_⟩
          · ext j; have h0 := (hS0_cols i j).1; rw [hr_eq] at h0
            have he : r_i * u₀ j = d i * (x'₀ ᵥ* alg.U i.1) j := h0
            calc (x'₀ ᵥ* alg.U i.1) j = (d i)⁻¹ * (d i * (x'₀ ᵥ* alg.U i.1) j) := by field_simp [hd0]
              _ = (d i)⁻¹ * (r_i * u₀ j) := by rw [← he]
              _ = (r_i * (d i)⁻¹) * u₀ j := by ring
          · ext j; have h1 := (hS0_cols i j).2; rw [hr_eq] at h1
            have hfac : (d i - c_reg⁻¹) * c_reg⁻¹ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hdc) (inv_ne_zero hc_reg)
            have he : r_i * u₁ j = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j := h1
            calc (x'₁ ᵥ* alg.U i.1) j = ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹ * (((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) := by rw [inv_mul_cancel_left₀ hfac]
              _ = ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹ * (r_i * u₁ j) := by rw [← he]
              _ = (r_i * ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹) * u₁ j := by ring
        have hn0_ge2 : 2 ≤ I₀.ncard := by
          let W_0 : Submodule K (Fin 3 → K) := Submodule.span K (insert u₀ ((fun i => x'₀ ᵥ* alg.U i) '' I₀))
          have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_0 := fun w _ => by
            have hex := congrArg (fun M => x'₀ ᵥ* M) (alg.rotate.exact_formula (vecMulVec z₀ w) (vecMulVec x₀ f₀))
            have hlhs : x'₀ ᵥ* (vecMulVec x₀ f₀ * vecMulVec z₀ w) = w := by
              rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hf00, one_smul, vecMul_vecMulVec_w7, h00, one_smul]
            rw [hlhs] at hex
            have hlin : x'₀ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec z₀ w) * trace (alg.W i * vecMulVec x₀ f₀)) • alg.U i) =
                ∑ i : I, (trace (alg.V i * vecMulVec z₀ w) * trace (alg.W i * vecMulVec x₀ f₀)) • (x'₀ ᵥ* alg.U i) := by
              ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            have hsum := hex.trans hlin; rw [hsum]; refine Submodule.sum_mem _ fun i _ => ?_
            by_cases hiG : i ∈ G
            · by_cases hiS : (⟨i, hiG⟩ : G) ∈ S_fin
              · obtain ⟨r_i, _, hU0, _⟩ := hS_mix_U ⟨i, hiG⟩ hiS
                rw [hU0, smul_smul]; exact W_0.smul_mem _ (Submodule.subset_span (Set.mem_insert u₀ _))
              · have hS0_i : S₀ (Pi.single ⟨i, hiG⟩ 1) = 0 := not_not.mp fun hne => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                by_cases hd0 : d ⟨i, hiG⟩ = 0
                · exact W_0.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u₀ ⟨i, ⟨hiG, hiG, hS0_i, hd0⟩, rfl⟩))
                · have hdc : d ⟨i, hiG⟩ = c_reg⁻¹ := by
                    by_contra hne_c
                    have hu0 : x'₀ ᵥ* alg.U i = 0 := by
                      ext j; have h0 := (hS0_cols ⟨i, hiG⟩ j).1; rw [hS0_i, Matrix.zero_apply] at h0
                      exact (mul_eq_zero.mp h0.symm).resolve_left hd0
                    have hu1 : x'₁ ᵥ* alg.U i = 0 := by
                      ext j; have h1 := (hS0_cols ⟨i, hiG⟩ j).2; rw [hS0_i, Matrix.zero_apply] at h1
                      exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne_c) (inv_ne_zero hc_reg))
                    have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i hiG)
                    rw [hu0, hu1] at hU; exact U_ne_zero_at_twenty_one alg hl i (by rw [hU]; ext a b; simp [vecMulVec])
                  rw [show trace (alg.W i * vecMulVec x₀ f₀) = 0 from (hd_iff_c ⟨i, hiG⟩).mpr hdc, mul_zero, zero_smul]; exact W_0.zero_mem
            · rw [show trace (alg.W i * vecMulVec x₀ f₀) = 0 from hξ₀_supp i hiG, mul_zero, zero_smul]; exact W_0.zero_mem
          have h3 : 3 ≤ finrank K W_0 := by
            have hm := Submodule.finrank_mono htop_le
            rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
          have hle : finrank K W_0 ≤ I₀.ncard + 1 := by
            refine (finrank_span_le_card (R := K) (insert u₀ ((fun i => x'₀ ᵥ* alg.U i) '' I₀))).trans ?_
            rw [← Set.ncard_eq_toFinset_card']
            exact ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite I₀)) 1))
          omega
        have hn1_ge2 : 2 ≤ I₁.ncard := by
          let W_1 : Submodule K (Fin 3 → K) := Submodule.span K (insert u₁ ((fun i => x'₁ ᵥ* alg.U i) '' I₁))
          have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_1 := fun w _ => by
            have hex := congrArg (fun M => x'₁ ᵥ* M) (alg.rotate.exact_formula (vecMulVec z₁ w) (vecMulVec x₁ f₁))
            have hlhs : x'₁ ᵥ* (vecMulVec x₁ f₁ * vecMulVec z₁ w) = w := by
              rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hf11, one_smul, vecMul_vecMulVec_w7, h11, one_smul]
            rw [hlhs] at hex
            have hlin : x'₁ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec z₁ w) * trace (alg.W i * vecMulVec x₁ f₁)) • alg.U i) =
                ∑ i : I, (trace (alg.V i * vecMulVec z₁ w) * trace (alg.W i * vecMulVec x₁ f₁)) • (x'₁ ᵥ* alg.U i) := by
              ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            have hsum := hex.trans hlin; rw [hsum]; refine Submodule.sum_mem _ fun i _ => ?_
            by_cases hiG : i ∈ G
            · by_cases hiS : (⟨i, hiG⟩ : G) ∈ S_fin
              · obtain ⟨r_i, _, _, hU1⟩ := hS_mix_U ⟨i, hiG⟩ hiS
                rw [hU1, smul_smul]; exact W_1.smul_mem _ (Submodule.subset_span (Set.mem_insert u₁ _))
              · have hS0_i : S₀ (Pi.single ⟨i, hiG⟩ 1) = 0 := not_not.mp fun hne => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                by_cases hdc : d ⟨i, hiG⟩ = c_reg⁻¹
                · exact W_1.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u₁ ⟨i, ⟨hiG, hiG, hS0_i, hdc⟩, rfl⟩))
                · have hd0 : d ⟨i, hiG⟩ = 0 := by
                    by_contra hne_0
                    have hu0 : x'₀ ᵥ* alg.U i = 0 := by
                      ext j; have h0 := (hS0_cols ⟨i, hiG⟩ j).1; rw [hS0_i, Matrix.zero_apply] at h0
                      exact (mul_eq_zero.mp h0.symm).resolve_left hne_0
                    have hu1 : x'₁ ᵥ* alg.U i = 0 := by
                      ext j; have h1 := (hS0_cols ⟨i, hiG⟩ j).2; rw [hS0_i, Matrix.zero_apply] at h1
                      exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr hdc) (inv_ne_zero hc_reg))
                    have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i hiG)
                    rw [hu0, hu1] at hU; exact U_ne_zero_at_twenty_one alg hl i (by rw [hU]; ext a b; simp [vecMulVec])
                  rw [show trace (alg.W i * vecMulVec x₁ f₁) = 0 from (hd_iff_0 ⟨i, hiG⟩).mpr hd0, mul_zero, zero_smul]; exact W_1.zero_mem
            · rw [show trace (alg.W i * vecMulVec x₁ f₁) = 0 from hξ₁_supp i hiG, mul_zero, zero_smul]; exact W_1.zero_mem
          have h3 : 3 ≤ finrank K W_1 := by
            have hm := Submodule.finrank_mono htop_le
            rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
          have hle : finrank K W_1 ≤ I₁.ncard + 1 := by
            refine (finrank_span_le_card (R := K) (insert u₁ ((fun i => x'₁ ᵥ* alg.U i) '' I₁))).trans ?_
            rw [← Set.ncard_eq_toFinset_card']
            exact ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite I₁)) 1))
          omega
        have hdisj01 : Disjoint I₀ I₁ := by
          rw [Set.disjoint_left]
          rintro i ⟨hi, hi0, _, hd0⟩ ⟨_, hi1, _, hdc⟩
          exact inv_ne_zero hc_reg (hdc.symm.trans hd0)
        have hdisj0S : Disjoint I₀ S_set := by
          rw [Set.disjoint_left]
          rintro i ⟨_, hi0, h0, _⟩ ⟨_, hiS, hne⟩
          exact hne h0
        have hdisj1S : Disjoint I₁ S_set := by
          rw [Set.disjoint_left]
          rintro i ⟨_, hi1, h0, _⟩ ⟨_, hiS, hne⟩
          exact hne h0



        have hG_part : G = I₀ ∪ I₁ ∪ S_set := by
          ext i; constructor
          · intro hiG
            by_cases h0 : S₀ (Pi.single ⟨i, hiG⟩ 1) = 0
            · by_cases hd0 : d ⟨i, hiG⟩ = 0
              · exact Or.inl (Or.inl ⟨hiG, hiG, h0, hd0⟩)
              · by_cases hdc : d ⟨i, hiG⟩ = c_reg⁻¹
                · exact Or.inl (Or.inr ⟨hiG, hiG, h0, hdc⟩)
                · exfalso
                  have hu0 : x'₀ ᵥ* alg.U i = 0 := by
                    ext j; have hx := (hS0_cols ⟨i, hiG⟩ j).1; rw [h0, Matrix.zero_apply] at hx
                    exact (mul_eq_zero.mp hx.symm).resolve_left hd0
                  have hu1 : x'₁ ᵥ* alg.U i = 0 := by
                    ext j; have hx := (hS0_cols ⟨i, hiG⟩ j).2; rw [h0, Matrix.zero_apply] at hx
                    exact (mul_eq_zero.mp hx.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr hdc) (inv_ne_zero hc_reg))
                  have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i hiG)
                  rw [hu0, hu1] at hU; exact U_ne_zero_at_twenty_one alg hl i (by rw [hU]; ext a b; simp [vecMulVec])
            · exact Or.inr ⟨hiG, hiG, h0⟩
          · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
        have hS_ncard : S_set.ncard = S_fin.card := by
          let S_fin_I : Finset I := S_fin.image Subtype.val
          have hS_eq_coe : S_set = (S_fin_I : Set I) := by
            ext i; simp only [S_set, S_fin_I, S_fin, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
            constructor
            · rintro ⟨hiG, _, hne⟩; exact ⟨⟨i, hiG⟩, hne, rfl⟩
            · rintro ⟨⟨j, hjG⟩, hne, rfl⟩; exact ⟨hjG, hjG, hne⟩
          rw [hS_eq_coe, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.coe_injective]
        have hsum8 : I₀.ncard + I₁.ncard + S_fin.card = 8 := by
          have h1 := Set.ncard_union_eq (Disjoint.union_left hdisj0S hdisj1S) (Set.toFinite (I₀ ∪ I₁)) (Set.toFinite S_set)
          have h2 := Set.ncard_union_eq hdisj01 (Set.toFinite I₀) (Set.toFinite I₁)
          rw [← hG_part, hG8] at h1; rw [h2, hS_ncard] at h1; exact h1.symm
        have hS234 : S_fin.card = 2 ∨ (S_fin.card = 3 ∧ ((I₀.ncard = 3 ∧ I₁.ncard = 2) ∨ (I₀.ncard = 2 ∧ I₁.ncard = 3))) ∨
            (S_fin.card = 4 ∧ I₀.ncard = 2 ∧ I₁.ncard = 2) := by omega
        rcases hS234 with hm2_card | ⟨hm3_card, hm3_quotas⟩ | ⟨hm4_card, hn0_2, hn1_2⟩
        · -- `m = 2`: `exactAlgorithm_two_term_same_V_basis_change`:
          obtain ⟨i₁, i₂, hne12_sub, hS_pair⟩ := Finset.card_eq_two.mp hm2_card
          have hi₁_mem : i₁ ∈ S_fin := hS_pair ▸ Finset.mem_insert_self i₁ {i₂}
          have hi₂_mem : i₂ ∈ S_fin := by rw [hS_pair]; simp
          obtain ⟨r₁, hr₁_eq⟩ := hcoeff_H i₁
          obtain ⟨r₂, hr₂_eq⟩ := hcoeff_H i₂
          have hr₁_ne : r₁ ≠ 0 := fun hz => (Finset.mem_filter.mp hi₁_mem).2 (by rw [hr₁_eq, hz, zero_smul])
          have hr₂_ne : r₂ ≠ 0 := fun hz => (Finset.mem_filter.mp hi₂_mem).2 (by rw [hr₂_eq, hz, zero_smul])
          have hr_div : r₂ / r₁ ≠ 0 := div_ne_zero hr₂_ne hr₁_ne
          have hS_opp : S₀ (Pi.single i₂ 1) = (-(-(r₂ / r₁))) • S₀ (Pi.single i₁ 1) := by
            rw [hr₁_eq, hr₂_eq, neg_neg, smul_smul, div_mul_cancel₀ _ hr₁_ne]
          have hrest0 : ∀ i : G, i ≠ i₁ → i ≠ i₂ → S₀ (Pi.single i 1) = 0 := fun i h1 h2 =>
            not_not.mp fun hne => by
              have him : i ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
              rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at him
              exact him.elim h1 h2
          obtain ⟨c, _, hV_prop⟩ := hm2 i₁ i₂ (-(r₂ / r₁)) hne12_sub (neg_ne_zero.mpr hr_div)
            (Finset.mem_filter.mp hi₁_mem).2 hS_opp hrest0
          obtain ⟨r₁', _, h1U0, h1U1⟩ := hS_mix_U i₁ hi₁_mem
          obtain ⟨r₂', _, h2U0, h2U1⟩ := hS_mix_U i₂ hi₂_mem
          have vecMulVec_smul_right_w7 (x u : Fin 3 → K) (a : K) :
              vecMulVec x (a • u) = a • vecMulVec x u := by
            ext r c
            simp [vecMulVec, mul_left_comm]
          have hU1_eq : alg.U i₁.1 = (r₁' * (d i₁)⁻¹) • vecMulVec x₀ u₀ +
              (r₁' * ((d i₁ - c_reg⁻¹) * c_reg⁻¹)⁻¹) • vecMulVec x₁ u₁ := by
            have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i₁.1) (hGF i₁.1 i₁.2)
            rw [h1U0, h1U1] at hU
            simpa only [vecMulVec_smul_right_w7] using hU
          have hU2_eq : alg.U i₂.1 = (r₂' * (d i₂)⁻¹) • vecMulVec x₀ u₀ +
              (r₂' * ((d i₂ - c_reg⁻¹) * c_reg⁻¹)⁻¹) • vecMulVec x₁ u₁ := by
            have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i₂.1) (hGF i₂.1 i₂.2)
            rw [h2U0, h2U1] at hU
            simpa only [vecMulVec_smul_right_w7] using hU
          have hUF_vec : ∀ (x : Fin 3 → K) (hx : x ∈ F) (u : Fin 3 → K),
              (vecMulVec x u).transpose ∈ matricesInto (S := Fin 3) F := fun x hx u =>
            ⟨fun s => ⟨u s • x, Submodule.smul_mem F (u s) hx⟩, by ext s j; exact mul_comm _ _⟩
          have hne12 : i₁.1 ≠ i₂.1 := fun h => hne12_sub (Subtype.ext h)
          obtain ⟨alg', hU'1, hU'2, _, _, hother, hGF'_imp, hT_eq, _, hvis_cases⟩ :=
            exactAlgorithm_two_term_same_V_basis_change alg G F i₁.1 i₂.1 hne12 i₁.2 i₂.2
              (hvG.symm ▸ i₁.2) (hvG.symm ▸ i₂.2) c hV_prop (vecMulVec x₀ u₀) (vecMulVec x₁ u₁)
              (hUF_vec x₀ hx₀F u₀) (hUF_vec x₁ hx₁F u₁) _ _ _ _ hU1_eq hU2_eq
          have hGF' : ∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F :=
            fun i hi => hGF'_imp i hi (hGF i hi)
          rcases hvis_cases with _ | hdrop
          · -- Same visibility `(alg'.visibleTestLabels G).ncard = 8`, pure `(I'₀, I'₁)`:
            let I'₀ : Set I := insert i₁.1 I₀
            let I'₁ : Set I := insert i₂.1 I₁
            have h1_not0 : i₁.1 ∉ I₀ := fun h => Set.disjoint_left.mp hdisj0S h ⟨i₁.2, i₁.2, (Finset.mem_filter.mp hi₁_mem).2⟩
            have h1_not1 : i₁.1 ∉ I₁ := fun h => Set.disjoint_left.mp hdisj1S h ⟨i₁.2, i₁.2, (Finset.mem_filter.mp hi₁_mem).2⟩
            have h2_not0 : i₂.1 ∉ I₀ := fun h => Set.disjoint_left.mp hdisj0S h ⟨i₂.2, i₂.2, (Finset.mem_filter.mp hi₂_mem).2⟩
            have h2_not1 : i₂.1 ∉ I₁ := fun h => Set.disjoint_left.mp hdisj1S h ⟨i₂.2, i₂.2, (Finset.mem_filter.mp hi₂_mem).2⟩
            have hdisj' : Disjoint I'₀ I'₁ := by
              rw [Set.disjoint_left]; intro i hi0 hi1
              rcases hi0 with rfl | hi0
              · rcases hi1 with heq | hi1
                · exact hne12 heq
                · exact h1_not1 hi1
              · rcases hi1 with rfl | hi1
                · exact h2_not0 hi0
                · exact Set.disjoint_left.mp hdisj01 hi0 hi1
            have hG_part' : G = I'₀ ∪ I'₁ := by
              ext i; constructor
              · intro hiG
                have hm := hG_part ▸ hiG
                rcases hm with (hi0 | hi1) | ⟨hiR, _, hne⟩
                · exact Or.inl (Or.inr hi0)
                · exact Or.inr (Or.inr hi1)
                · have him : (⟨i, hiR⟩ : G) ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
                  rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at him
                  rcases him with h1 | h2
                  · exact Or.inl (Or.inl (congrArg Subtype.val h1))
                  · exact Or.inr (Or.inl (congrArg Subtype.val h2))
              · rintro ((rfl | hi0) | (rfl | hi1))
                · exact i₁.2
                · exact hI₀_sub hi0
                · exact i₂.2
                · exact hI₁_sub hi1
            have hI'₀_pure : ∀ i ∈ I'₀, alg'.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ := by
              rintro i (rfl | hi0)
              · rw [hU'1]; exact ⟨u₀, rfl⟩
              · have hne1 : i ≠ i₁.1 := fun h => h1_not0 (h ▸ hi0)
                have hne2 : i ≠ i₂.1 := fun h => h2_not0 (h ▸ hi0)
                rw [(hother i hne1 hne2).1]; exact (hI₀_pure i hi0).1
            have hI'₁_pure : ∀ i ∈ I'₁, alg'.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ := by
              rintro i (rfl | hi1)
              · rw [hU'2]; exact ⟨u₁, rfl⟩
              · have hne1 : i ≠ i₁.1 := fun h => h1_not1 (h ▸ hi1)
                have hne2 : i ≠ i₂.1 := fun h => h2_not1 (h ▸ hi1)
                rw [(hother i hne1 hne2).1]; exact (hI₁_pure i hi1).1
            exact ext_four_four_pure_excluded alg' hl F hF G I'₀ I'₁ hG8 hGF'
              x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hx₀F hx₁F hF_span h00 h01 h10 h11 hf00 hf01 hf10 hf11
              (by rw [hT_eq]; exact hξ₀_T) (by rw [hT_eq]; exact hξ₁_T)
              hG_part' hdisj' hI'₀_pure hI'₁_pure












          · have hv_alg8 : (alg.visibleTestLabels G).ncard = 8 := by rw [hvG, hG8]
            exact eight_plane_p_le_seven_excluded alg' hl F hF G hG8 hGF' (by omega)
        · -- `m = 3`: `(3, 2, 3)` or `(2, 3, 3)`:
          let S_sub := {i : G // i ∈ S_fin}
          have hS_sub_card : Fintype.card S_sub = 3 := by simpa [S_sub, Fintype.card_coe] using hm3_card
          let e3 : Fin 3 ≃ S_sub := (Fintype.equivFinOfCardEq hS_sub_card).symm
          let idx : Fin 3 → I := fun k => (e3 k).1.1
          have hidx_inj : Function.Injective idx := fun a b hab => e3.injective (Subtype.ext (Subtype.ext hab))
          have hidx_G : ∀ k, idx k ∈ G := fun k => (e3 k).1.2
          have hidx_not0 : ∀ k, idx k ∉ I₀ := fun k h0 =>
            Set.disjoint_left.mp hdisj0S h0 ⟨(e3 k).1.2, (e3 k).1.2, (Finset.mem_filter.mp (e3 k).2).2⟩
          have hidx_not1 : ∀ k, idx k ∉ I₁ := fun k h1 =>
            Set.disjoint_left.mp hdisj1S h1 ⟨(e3 k).1.2, (e3 k).1.2, (Finset.mem_filter.mp (e3 k).2).2⟩
          have hG_cov : ∀ i ∈ G, i ∈ I₀ ∨ i ∈ I₁ ∨ ∃ k, idx k = i := fun i hiG => by
            by_cases hi0 : i ∈ I₀
            · exact Or.inl hi0
            · by_cases hi1 : i ∈ I₁
              · exact Or.inr (Or.inl hi1)
              · refine Or.inr (Or.inr ?_)
                have him : (⟨i, hiG⟩ : G) ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
                  rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ S_set) with (h | h) | ⟨_, _, hne⟩
                  · exact hi0 h
                  · exact hi1 h
                  · exact hne h0⟩
                exact ⟨e3.symm ⟨⟨i, hiG⟩, him⟩, by simp [idx]⟩
          let lam0 : Fin 3 → K := fun k => (hS_mix_U (e3 k).1 (e3 k).2).choose * (d (e3 k).1)⁻¹
          let lam1 : Fin 3 → K := fun k => (hS_mix_U (e3 k).1 (e3 k).2).choose * ((d (e3 k).1 - c_reg⁻¹) * c_reg⁻¹)⁻¹
          have hlam0_ne : ∀ k, lam0 k ≠ 0 := fun k =>
            mul_ne_zero (hS_mix_U (e3 k).1 (e3 k).2).choose_spec.1 (inv_ne_zero (hS_supp_mix (e3 k).1 (e3 k).2).1)
          have hlam1_ne : ∀ k, lam1 k ≠ 0 := fun k =>
            mul_ne_zero (hS_mix_U (e3 k).1 (e3 k).2).choose_spec.1
              (inv_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hS_supp_mix (e3 k).1 (e3 k).2).2) (inv_ne_zero hc_reg)))
          have hγ0_ne : ∀ k, alg.toCoefficients.gamma (vecMulVec x₀ f₀) (idx k) ≠ 0 := fun k h0 =>
            (hS_supp_mix (e3 k).1 (e3 k).2).2 ((hd_iff_c (e3 k).1).mp h0)
          have hγ1_ne : ∀ k, alg.toCoefficients.gamma (vecMulVec x₁ f₁) (idx k) ≠ 0 := fun k h1 =>
            (hS_supp_mix (e3 k).1 (e3 k).2).1 ((hd_iff_0 (e3 k).1).mp h1)
          have hU_mix : ∀ k : Fin 3, alg.U (idx k) = vecMulVec x₀ (lam0 k • u₀) + vecMulVec x₁ (lam1 k • u₁) := fun k => by
            have hspec := (hS_mix_U (e3 k).1 (e3 k).2).choose_spec
            have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U (idx k)) (hGF (idx k) (hidx_G k))
            exact hU.trans (congrArg₂ (fun v w : Fin 3 → K => vecMulVec x₀ v + vecMulVec x₁ w)
              hspec.2.1 hspec.2.2)
          rcases hm3_quotas with ⟨_, hn1_2⟩ | ⟨hn0_2, _⟩
          · exact leaf1_two_row_323_excluded alg hl F hF G hG8 hGF hvG x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ u₀ u₁
              hx₀F hx₁F h00 h01 h10 h11 hf00 hf01 hf10 hf11 hboth_u.1 hboth_u.2 hξ₀_supp hξ₁_supp hT_span
              I₀ I₁ hI₀_sub hI₁_sub hn1_2 hI₀_pure hI₁_pure idx hidx_inj hidx_G hidx_not0 hidx_not1
              hG_cov lam0 lam1 hlam0_ne hlam1_ne hγ0_ne hγ1_ne hU_mix
          · have hT_span1 : alg.toCoefficients.supportedTests G =
                Submodule.span K ({vecMulVec x₁ f₁, vecMulVec x₀ f₀} : Set (Matrix (Fin 3) (Fin 3) K)) := by
              rw [Set.pair_comm]; exact hT_span
            exact leaf1_two_row_323_excluded alg hl F hF G hG8 hGF hvG x₁ x₀ x'₁ x'₀ f₁ f₀ z₁ z₀ u₁ u₀
              hx₁F hx₀F h11 h10 h01 h00 hf11 hf10 hf01 hf00 hboth_u.2 hboth_u.1 hξ₁_supp hξ₀_supp hT_span1
              I₁ I₀ hI₁_sub hI₀_sub hn0_2 hI₁_pure hI₀_pure idx hidx_inj hidx_G hidx_not1 hidx_not0
              (fun i hi => by rcases hG_cov i hi with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
              lam1 lam0 hlam1_ne hlam0_ne hγ1_ne hγ0_ne (fun k => by rw [hU_mix k, add_comm])
        · -- `m = 4`: `(2, 2, 4)`:
          let S_sub := {i : G // i ∈ S_fin}
          have hS_sub_card : Fintype.card S_sub = 4 := by simpa [S_sub, Fintype.card_coe] using hm4_card
          let e4 : Fin 4 ≃ S_sub := (Fintype.equivFinOfCardEq hS_sub_card).symm
          let idx : Fin 4 → I := fun k => (e4 k).1.1
          have hidx_inj : Function.Injective idx := fun a b hab => e4.injective (Subtype.ext (Subtype.ext hab))
          have hidx_G : ∀ k, idx k ∈ G := fun k => (e4 k).1.2
          have hidx_not0 : ∀ k, idx k ∉ I₀ := fun k h0 =>
            Set.disjoint_left.mp hdisj0S h0 ⟨(e4 k).1.2, (e4 k).1.2, (Finset.mem_filter.mp (e4 k).2).2⟩
          have hidx_not1 : ∀ k, idx k ∉ I₁ := fun k h1 =>
            Set.disjoint_left.mp hdisj1S h1 ⟨(e4 k).1.2, (e4 k).1.2, (Finset.mem_filter.mp (e4 k).2).2⟩
          have hG_cov : ∀ i ∈ G, i ∈ I₀ ∨ i ∈ I₁ ∨ ∃ k, idx k = i := fun i hiG => by
            by_cases hi0 : i ∈ I₀
            · exact Or.inl hi0
            · by_cases hi1 : i ∈ I₁
              · exact Or.inr (Or.inl hi1)
              · refine Or.inr (Or.inr ?_)
                have him : (⟨i, hiG⟩ : G) ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
                  rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ S_set) with (h | h) | ⟨_, _, hne⟩
                  · exact hi0 h
                  · exact hi1 h
                  · exact hne h0⟩
                exact ⟨e4.symm ⟨⟨i, hiG⟩, him⟩, by simp [idx]⟩
          let lam0 : Fin 4 → K := fun k => (hS_mix_U (e4 k).1 (e4 k).2).choose * (d (e4 k).1)⁻¹
          let lam1 : Fin 4 → K := fun k => (hS_mix_U (e4 k).1 (e4 k).2).choose * ((d (e4 k).1 - c_reg⁻¹) * c_reg⁻¹)⁻¹
          have hU_mix : ∀ k : Fin 4, alg.U (idx k) = vecMulVec x₀ (lam0 k • u₀) + vecMulVec x₁ (lam1 k • u₁) := fun k => by
            have hspec := (hS_mix_U (e4 k).1 (e4 k).2).choose_spec
            have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U (idx k)) (hGF (idx k) (hidx_G k))
            exact hU.trans (congrArg₂ (fun v w : Fin 3 → K => vecMulVec x₀ v + vecMulVec x₁ w)
              hspec.2.1 hspec.2.2)
          let ξ₀ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₀ f₀
          let ξ₁ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₁ f₁
          have hrest_hid : ∀ i ∈ G, i ∉ I₀ → i ∉ I₁ → (∀ k, idx k ≠ i) →
              alg.toCoefficients.gamma ξ₀ i = 0 ∧ alg.toCoefficients.gamma ξ₁ i = 0 := fun i hiG hi0 hi1 hni => by
            exfalso; rcases hG_cov i hiG with h | h | ⟨k, hk⟩
            · exact hi0 h
            · exact hi1 h
            · exact hni k hk
          let V'₀ : Matrix (Fin 3) (Fin 3) K := ∑ k : Fin 4, (alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) • alg.V (idx k)
          let V'₁ : Matrix (Fin 3) (Fin 3) K := ∑ k : Fin 4, (alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) • alg.V (idx k)
          -- Off-row vanishing on `Fin 4`:
          have hoff0 : (∑ k : Fin 4, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) • alg.V (idx k)) = 0 := by
            ext r c
            obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hboth_u.2
            have hex := congrFun (congrArg (fun M => x'₁ ᵥ* M) (alg.rotate.exact_formula (Matrix.single c r (1 : K)) ξ₀)) j₀
            have hlhs0 : (x'₁ ᵥ* (ξ₀ * Matrix.single c r (1 : K))) j₀ = 0 := by
              have h0 : x'₁ ᵥ* (ξ₀ * Matrix.single c r (1 : K)) = 0 := by
                rw [← Matrix.vecMul_vecMul, show x'₁ ᵥ* ξ₀ = 0 from by
                  dsimp [ξ₀]; rw [vecMul_vecMulVec_w7, h10, zero_smul], Matrix.zero_vecMul]
              rw [h0, Pi.zero_apply]
            rw [hlhs0] at hex
            let S_mix : Finset I := Finset.univ.image idx
            have hlin : (x'₁ ᵥ* (∑ i : I, (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₀ i) • alg.U i)) j₀ =
                (∑ k : Fin 4, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) * alg.V (idx k) r c) * u₁ j₀ := by
              have hsum_all : (x'₁ ᵥ* (∑ i : I, (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₀ i) • alg.U i)) j₀ =
                  ∑ i : I, (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₀ i) * (x'₁ ᵥ* alg.U i) j₀ := by
                simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                  Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              rw [hsum_all]
              have hs := Finset.sum_sdiff (Finset.subset_univ S_mix)
                (f := fun i => (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₀ i) * (x'₁ ᵥ* alg.U i) j₀)
              rw [← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
              have hout0 : ∑ i ∈ Finset.univ \ S_mix,
                  (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₀ i) * (x'₁ ᵥ* alg.U i) j₀ = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  have hnot_idx : ∀ k, idx k ≠ i := fun k hk =>
                    (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
                  by_cases hiG : i ∈ G
                  · by_cases hi0 : i ∈ I₀
                    · obtain ⟨u, hu⟩ := (hI₀_pure i hi0).1
                      have hx1 : (x'₁ ᵥ* alg.U i) j₀ = 0 := by
                        rw [← show vecMulVec x₀ u = alg.U i from hu, vecMul_vecMulVec_w7, h10, zero_smul, Pi.zero_apply]
                      rw [hx1, mul_zero]
                    · by_cases hi1 : i ∈ I₁
                      · rw [(hI₁_pure i hi1).2, mul_zero, zero_mul]
                      · rw [(hrest_hid i hiG hi0 hi1 hnot_idx).1, mul_zero, zero_mul]
                  · rw [hξ₀_supp i hiG, mul_zero, zero_mul]
              rw [hout0, zero_add, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              have htr : trace (alg.V (idx k) * Matrix.single c r (1 : K)) = alg.V (idx k) r c := by
                fin_cases r <;> fin_cases c <;>
                  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
              have hu1k : (x'₁ ᵥ* alg.U (idx k)) j₀ = lam1 k * u₁ j₀ := by
                rw [hU_mix k, vecMul_add_w7, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h10, h11, zero_smul, one_smul, zero_add]
                rfl
              rw [htr, hu1k]; ring
            have hzero := hex.trans hlin
            have hm := (mul_eq_zero.mp hzero.symm).resolve_right hj₀
            simpa only [Finset.sum_apply, Matrix.sum_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] using hm
          have hoff1 : (∑ k : Fin 4, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) • alg.V (idx k)) = 0 := by
            ext r c
            obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hboth_u.1
            have hex := congrFun (congrArg (fun M => x'₀ ᵥ* M) (alg.rotate.exact_formula (Matrix.single c r (1 : K)) ξ₁)) j₀
            have hlhs0 : (x'₀ ᵥ* (ξ₁ * Matrix.single c r (1 : K))) j₀ = 0 := by
              have h0 : x'₀ ᵥ* (ξ₁ * Matrix.single c r (1 : K)) = 0 := by
                rw [← Matrix.vecMul_vecMul, show x'₀ ᵥ* ξ₁ = 0 from by
                  dsimp [ξ₁]; rw [vecMul_vecMulVec_w7, h01, zero_smul], Matrix.zero_vecMul]
              rw [h0, Pi.zero_apply]
            rw [hlhs0] at hex
            let S_mix : Finset I := Finset.univ.image idx
            have hlin : (x'₀ ᵥ* (∑ i : I, (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₁ i) • alg.U i)) j₀ =
                (∑ k : Fin 4, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) * alg.V (idx k) r c) * u₀ j₀ := by
              have hsum_all : (x'₀ ᵥ* (∑ i : I, (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₁ i) • alg.U i)) j₀ =
                  ∑ i : I, (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₁ i) * (x'₀ ᵥ* alg.U i) j₀ := by
                simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                  Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              rw [hsum_all]
              have hs := Finset.sum_sdiff (Finset.subset_univ S_mix)
                (f := fun i => (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₁ i) * (x'₀ ᵥ* alg.U i) j₀)
              rw [← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
              have hout0 : ∑ i ∈ Finset.univ \ S_mix,
                  (trace (alg.V i * Matrix.single c r (1 : K)) * alg.toCoefficients.gamma ξ₁ i) * (x'₀ ᵥ* alg.U i) j₀ = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  have hnot_idx : ∀ k, idx k ≠ i := fun k hk =>
                    (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
                  by_cases hiG : i ∈ G
                  · by_cases hi1 : i ∈ I₁
                    · obtain ⟨u, hu⟩ := (hI₁_pure i hi1).1
                      have hx0 : (x'₀ ᵥ* alg.U i) j₀ = 0 := by
                        rw [← show vecMulVec x₁ u = alg.U i from hu, vecMul_vecMulVec_w7, h01, zero_smul, Pi.zero_apply]
                      rw [hx0, mul_zero]
                    · by_cases hi0 : i ∈ I₀
                      · rw [(hI₀_pure i hi0).2, mul_zero, zero_mul]
                      · rw [(hrest_hid i hiG hi0 hi1 hnot_idx).2, mul_zero, zero_mul]
                  · rw [hξ₁_supp i hiG, mul_zero, zero_mul]
              rw [hout0, zero_add, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              have htr : trace (alg.V (idx k) * Matrix.single c r (1 : K)) = alg.V (idx k) r c := by
                fin_cases r <;> fin_cases c <;>
                  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
              have hu0k : (x'₀ ᵥ* alg.U (idx k)) j₀ = lam0 k * u₀ j₀ := by
                rw [hU_mix k, vecMul_add_w7, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h00, h01, one_smul, zero_smul, add_zero]
                rfl
              rw [htr, hu0k]; ring
            have hzero := hex.trans hlin
            have hm := (mul_eq_zero.mp hzero.symm).resolve_right hj₀
            simpa only [Finset.sum_apply, Matrix.sum_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] using hm
          have hV0_ne : V'₀ ≠ 0 := by
            intro hV0
            have htop : (⊤ : Submodule K (Fin 3 → K)) ≤ Submodule.span K ((fun i => x'₀ ᵥ* alg.U i) '' I₀) := by
              intro q _; obtain ⟨B, hB⟩ := exists_vecMul_eq_w7 f₀ hf₀_ne q
              have hex := congrArg (fun M => x'₀ ᵥ* M) (alg.rotate.exact_formula B ξ₀)
              have hlhs : x'₀ ᵥ* (ξ₀ * B) = q := by dsimp [ξ₀]; rw [vecMul_vecMulVec_mul_w7, h00, one_smul, hB]
              rw [hlhs] at hex
              change q = x'₀ ᵥ* ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • alg.U i at hex
              let S_mix : Finset I := Finset.univ.image idx
              have hvec_sum :
                  x'₀ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • alg.U i) =
                  (∑ k : Fin 4, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₀ (idx k)) • (x'₀ ᵥ* alg.U (idx k))) +
                  ∑ i ∈ Finset.univ \ S_mix, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • (x'₀ ᵥ* alg.U i) := by
                have hlin : x'₀ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • alg.U i) =
                    ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • (x'₀ ᵥ* alg.U i) := by
                  ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                rw [hlin]
                have hs := Finset.sum_sdiff (Finset.subset_univ S_mix)
                  (f := fun i => (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • (x'₀ ᵥ* alg.U i))
                rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
              rw [hvec_sum] at hex
              have hmix0 : (∑ k : Fin 4, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₀ (idx k)) • (x'₀ ᵥ* alg.U (idx k))) = 0 := by
                have heq_u : ∀ k : Fin 4, x'₀ ᵥ* alg.U (idx k) = lam0 k • u₀ := fun k => by
                  rw [hU_mix k, vecMul_add_w7, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h00, h01, one_smul, zero_smul, add_zero]
                simp_rw [heq_u, smul_smul]; rw [← Finset.sum_smul]
                have htr0 : (∑ k : Fin 4, trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) = trace (V'₀ * B) := by
                  simp only [V'₀, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                rw [htr0, hV0, Matrix.zero_mul, trace_zero, zero_smul]
              rw [hmix0, zero_add] at hex; rw [hex]
              refine Submodule.sum_mem _ fun i hi => ?_
              have hnot_idx : ∀ k, idx k ≠ i := fun k hk =>
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
              by_cases hi0 : i ∈ I₀
              · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi0, rfl⟩)
              · have hγ0 : alg.toCoefficients.gamma ξ₀ i = 0 := by
                  by_cases hiG : i ∈ G
                  · by_cases hi1 : i ∈ I₁
                    · exact (hI₁_pure i hi1).2
                    · exact (hrest_hid i hiG hi0 hi1 hnot_idx).1
                  · exact hξ₀_supp i hiG
                rw [hγ0, mul_zero, zero_smul]; exact Submodule.zero_mem _
            have hdim3 : 3 ≤ finrank K (Submodule.span K ((fun i => x'₀ ᵥ* alg.U i) '' I₀)) := by
              have hm := Submodule.finrank_mono htop
              simpa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hm
            have hdim2 : finrank K (Submodule.span K ((fun i => x'₀ ᵥ* alg.U i) '' I₀)) ≤ 2 := by
              have hle : finrank K (Submodule.span K ((fun i => x'₀ ᵥ* alg.U i) '' I₀)) ≤
                  ((fun i => x'₀ ᵥ* alg.U i) '' I₀).ncard := by
                simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
                  (finrank_span_le_card (R := K) ((fun i => x'₀ ᵥ* alg.U i) '' I₀))
              exact (hle.trans Set.ncard_image_le).trans hn0_2.le
            omega
          have hV1_ne : V'₁ ≠ 0 := by
            intro hV1
            have htop : (⊤ : Submodule K (Fin 3 → K)) ≤ Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁) := by
              intro q _; obtain ⟨B, hB⟩ := exists_vecMul_eq_w7 f₁ hf₁_ne q
              have hex := congrArg (fun M => x'₁ ᵥ* M) (alg.rotate.exact_formula B ξ₁)
              have hlhs : x'₁ ᵥ* (ξ₁ * B) = q := by dsimp [ξ₁]; rw [vecMul_vecMulVec_mul_w7, h11, one_smul, hB]
              rw [hlhs] at hex
              change q = x'₁ ᵥ* ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i at hex
              let S_mix : Finset I := Finset.univ.image idx
              have hvec_sum :
                  x'₁ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i) =
                  (∑ k : Fin 4, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k)) • (x'₁ ᵥ* alg.U (idx k))) +
                  ∑ i ∈ Finset.univ \ S_mix, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i) := by
                have hlin : x'₁ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i) =
                    ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i) := by
                  ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                rw [hlin]
                have hs := Finset.sum_sdiff (Finset.subset_univ S_mix)
                  (f := fun i => (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i))
                rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
              rw [hvec_sum] at hex
              have hmix0 : (∑ k : Fin 4, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k)) • (x'₁ ᵥ* alg.U (idx k))) = 0 := by
                have heq_u : ∀ k : Fin 4, x'₁ ᵥ* alg.U (idx k) = lam1 k • u₁ := fun k => by
                  rw [hU_mix k, vecMul_add_w7, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h10, h11, zero_smul, one_smul, zero_add]
                simp_rw [heq_u, smul_smul]; rw [← Finset.sum_smul]
                have htr1 : (∑ k : Fin 4, trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) = trace (V'₁ * B) := by
                  simp only [V'₁, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                rw [htr1, hV1, Matrix.zero_mul, trace_zero, zero_smul]
              rw [hmix0, zero_add] at hex; rw [hex]
              refine Submodule.sum_mem _ fun i hi => ?_
              have hnot_idx : ∀ k, idx k ≠ i := fun k hk =>
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
              by_cases hi1 : i ∈ I₁
              · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
              · have hγ1 : alg.toCoefficients.gamma ξ₁ i = 0 := by
                  by_cases hiG : i ∈ G
                  · by_cases hi0 : i ∈ I₀
                    · exact (hI₀_pure i hi0).2
                    · exact (hrest_hid i hiG hi0 hi1 hnot_idx).2
                  · exact hξ₁_supp i hiG
                rw [hγ1, mul_zero, zero_smul]; exact Submodule.zero_mem _
            have hdim3 : 3 ≤ finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) := by
              have hm := Submodule.finrank_mono htop
              simpa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hm
            have hdim2 : finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) ≤ 2 := by
              have hle : finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) ≤
                  ((fun i => x'₁ ᵥ* alg.U i) '' I₁).ncard := by
                simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
                  (finrank_span_le_card (R := K) ((fun i => x'₁ ᵥ* alg.U i) '' I₁))
              exact (hle.trans Set.ncard_image_le).trans hn1_2.le
            omega
          let U'₀ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₀ u₀
          let U'₁ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₁ u₁
          have hpair0 : ∀ A B : Matrix (Fin 3) (Fin 3) K, trace (U'₀ * A) * trace (V'₀ * B) =
              ∑ k : Fin 4, alg.toCoefficients.gamma ξ₀ (idx k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B => by
            have hUsum : ∀ k, trace (alg.U (idx k) * A) = lam0 k * trace (U'₀ * A) + lam1 k * trace (U'₁ * A) := fun k => by
              rw [hU_mix k, Matrix.add_mul, trace_add]
              simp only [U'₀, U'₁, vecMulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring


            simp_rw [hUsum]
            have hrhs : (∑ k : Fin 4, alg.toCoefficients.gamma ξ₀ (idx k) *
                ((lam0 k * trace (U'₀ * A) + lam1 k * trace (U'₁ * A)) * trace (alg.V (idx k) * B))) =
                trace (U'₀ * A) * ∑ k : Fin 4, (alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) * trace (alg.V (idx k) * B) +
                trace (U'₁ * A) * ∑ k : Fin 4, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) * trace (alg.V (idx k) * B) := by
              simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hrhs]
            have htr0 : (∑ k : Fin 4, (alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) * trace (alg.V (idx k) * B)) = trace (V'₀ * B) := by
              simp only [V'₀, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
            have hoff0_tr : (∑ k : Fin 4, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) * trace (alg.V (idx k) * B)) = 0 := by
              have ht := congrArg (fun M => trace (M * B)) hoff0
              simpa [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul] using ht
            rw [htr0, hoff0_tr, mul_zero, add_zero]
          have hpair1 : ∀ A B : Matrix (Fin 3) (Fin 3) K, trace (U'₁ * A) * trace (V'₁ * B) =
              ∑ k : Fin 4, alg.toCoefficients.gamma ξ₁ (idx k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B => by
            have hUsum : ∀ k, trace (alg.U (idx k) * A) = lam0 k * trace (U'₀ * A) + lam1 k * trace (U'₁ * A) := fun k => by
              rw [hU_mix k, Matrix.add_mul, trace_add]
              simp only [U'₀, U'₁, vecMulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring


            simp_rw [hUsum]
            have hrhs : (∑ k : Fin 4, alg.toCoefficients.gamma ξ₁ (idx k) *
                ((lam0 k * trace (U'₀ * A) + lam1 k * trace (U'₁ * A)) * trace (alg.V (idx k) * B))) =
                trace (U'₀ * A) * ∑ k : Fin 4, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) * trace (alg.V (idx k) * B) +
                trace (U'₁ * A) * ∑ k : Fin 4, (alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) * trace (alg.V (idx k) * B) := by
              simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hrhs]
            have htr1 : (∑ k : Fin 4, (alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) * trace (alg.V (idx k) * B)) = trace (V'₁ * B) := by
              simp only [V'₁, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
            have hoff1_tr : (∑ k : Fin 4, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) * trace (alg.V (idx k) * B)) = 0 := by
              have ht := congrArg (fun M => trace (M * B)) hoff1
              simpa [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul] using ht
            rw [htr1, hoff1_tr, mul_zero, zero_add]
          let μ₀ : Fin 4 → K := fun k => alg.toCoefficients.gamma ξ₀ (idx k)
          let μ₁ : Fin 4 → K := fun k => alg.toCoefficients.gamma ξ₁ (idx k)
          have hli_μ : LinearIndependent K ![μ₀, μ₁] := by
            rw [Fintype.linearIndependent_iff]; intro c hc
            have hc' : c 0 • μ₀ + c 1 • μ₁ = 0 := by simpa [Fin.sum_univ_two] using hc
            have hcomb : ∀ A B : Matrix (Fin 3) (Fin 3) K,
                c 0 * (trace (U'₀ * A) * trace (V'₀ * B)) + c 1 * (trace (U'₁ * A) * trace (V'₁ * B)) = 0 := fun A B => by
              rw [hpair0 A B, hpair1 A B, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hk := congrFun hc' k
              simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, μ₀, μ₁] at hk
              calc c 0 * (μ₀ k * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B))) +
                    c 1 * (μ₁ k * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)))
                  = (c 0 * μ₀ k + c 1 * μ₁ k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := by ring
                _ = 0 := by rw [hk, zero_mul]
            obtain ⟨u'₀, hu'₀⟩ := exists_dotProduct_eq_one_w7 u₀ hboth_u.1
            obtain ⟨u'₁, hu'₁⟩ := exists_dotProduct_eq_one_w7 u₁ hboth_u.2
            obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hV0_ne
            obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hr₀
            obtain ⟨r₁, hr₁⟩ := Function.ne_iff.mp hV1_ne
            obtain ⟨c₁, hc₁⟩ := Function.ne_iff.mp hr₁
            have htr_single : ∀ (M : Matrix (Fin 3) (Fin 3) K) (r c : Fin 3),
                trace (M * Matrix.single c r (1 : K)) = M r c := fun M r c => by
              fin_cases r <;> fin_cases c <;>
                simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
            have hc0_eq : c 0 = 0 := by
              have h := hcomb (vecMulVec u'₀ x'₀) (Matrix.single c₀ r₀ (1 : K))
              rw [trace_vecMulVec_mul_vecMulVec_w7, trace_vecMulVec_mul_vecMulVec_w7,
                dotProduct_comm u₀ u'₀, h00, h01, hu'₀, htr_single V'₀ r₀ c₀] at h
              simp only [one_mul, zero_mul, mul_zero, add_zero] at h
              exact (mul_eq_zero.mp h).resolve_right hc₀
            have hc1_eq : c 1 = 0 := by
              have h := hcomb (vecMulVec u'₁ x'₁) (Matrix.single c₁ r₁ (1 : K))
              rw [trace_vecMulVec_mul_vecMulVec_w7, trace_vecMulVec_mul_vecMulVec_w7,
                dotProduct_comm u₁ u'₁, h10, h11, hu'₁, htr_single V'₁ r₁ c₁] at h
              simp only [one_mul, zero_mul, mul_zero, zero_add] at h
              exact (mul_eq_zero.mp h).resolve_right hc₁
            intro i; fin_cases i <;> assumption
          obtain ⟨k₁, k₂, M, hne12, hM0, hM1, hM2, hM3⟩ := exists_unit_matrix_fin4_l1 μ₀ μ₁ hli_μ
          let U' : Fin 4 → Matrix (Fin 3) (Fin 3) K := ![U'₀, U'₁, alg.U (idx k₁), alg.U (idx k₂)]
          let V' : Fin 4 → Matrix (Fin 3) (Fin 3) K := ![V'₀, V'₁, alg.V (idx k₁), alg.V (idx k₂)]
          let idx4 : Fin 4 → I := ![idx 0, idx 1, idx 2, idx 3]
          -- Note: `k₁, k₂` might differ from `2, 3`, so re-order `U', V'` on `Fin 4`? Actually `exactAlgorithm_four_term_pair_basis_change_l1` directly annihilates `idx k₁, idx k₂`! Wait: `idx 2, idx 3` vs `idx k₁, idx k₂`!
          -- In `exactAlgorithm_four_term_pair_basis_change_l1`, `W' 2` corresponds to `M⁻¹ k 2` (dot product with row 2 of `M`, i.e., `Pi.single k₁ 1`!), so `idx 2` gets `W' 2`! Wait: both `W' 2` AND `W' 3` vanish on `T`! So `idx 2` AND `idx 3` BOTH become hidden in `alg'`!
          have hUF_vec : ∀ (x : Fin 3 → K) (hx : x ∈ F) (u : Fin 3 → K),
              (vecMulVec x u).transpose ∈ matricesInto (S := Fin 3) F := fun x hx u =>
            ⟨fun s => ⟨u s • x, Submodule.smul_mem F (u s) hx⟩, by ext s j; exact mul_comm _ _⟩
          have hU'F : ∀ r : Fin 4, (U' r).transpose ∈ matricesInto (S := Fin 3) F := fun r => by
            fin_cases r
            · exact hUF_vec x₀ hx₀F u₀
            · exact hUF_vec x₁ hx₁F u₁
            · exact hGF (idx k₁) (hidx_G k₁)
            · exact hGF (idx k₂) (hidx_G k₂)
          have hpairs : ∀ (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 4),
              trace (U' r * A) * trace (V' r * B) = ∑ k : Fin 4, (↑M : Matrix (Fin 4) (Fin 4) K) r k *
                (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B r => by
            fin_cases r
            · simpa [U', V', hM0, μ₀] using hpair0 A B
            · simpa [U', V', hM1, μ₁] using hpair1 A B
            · simp [U', V', hM2, Pi.single_apply]
            · simp [U', V', hM3, Pi.single_apply]
          have hW_ann : ∀ (r_ann : Fin 4), r_ann = 2 ∨ r_ann = 3 →
              ∀ C ∈ alg.toCoefficients.supportedTests G,
                trace ((∑ k : Fin 4, (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k r_ann • alg.W (idx k)) * C) = 0 := by
            intro r_ann hr_ann C hC
            have hW_ξ : ∀ (ξ : Matrix (Fin 3) (Fin 3) K) (μ : Fin 4 → K),
                (∀ k, μ k = alg.toCoefficients.gamma ξ (idx k)) →
                (∃ r : Fin 4, r.1 < 2 ∧ (↑M : Matrix (Fin 4) (Fin 4) K) r = μ) →
                trace ((∑ k : Fin 4, (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k r_ann • alg.W (idx k)) * ξ) = 0 := by
              intro ξ μ hμ ⟨r, hr_lt, hr⟩
              have heq : (∑ k : Fin 4, (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k r_ann • alg.W (idx k)) * ξ =
                  ∑ k : Fin 4, (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k r_ann • (alg.W (idx k) * ξ) := by
                simp [Matrix.sum_mul, Matrix.smul_mul]
              rw [heq, trace_sum]
              have htr : (∑ k : Fin 4, trace ((↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k r_ann • (alg.W (idx k) * ξ))) =
                  ∑ k : Fin 4, (↑M : Matrix (Fin 4) (Fin 4) K) r k * (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k r_ann := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [trace_smul, smul_eq_mul, ← show alg.toCoefficients.gamma ξ (idx k) = trace (alg.W (idx k) * ξ) from rfl,
                  ← hμ k, ← hr, mul_comm]
              rw [htr]
              have hM_mul : (∑ k : Fin 4, (↑M : Matrix (Fin 4) (Fin 4) K) r k * (↑(M⁻¹) : Matrix (Fin 4) (Fin 4) K) k r_ann) =
                  (if r.1 = r_ann.1 then (1 : K) else 0) := by
                have h1 := congrFun (congrFun (Units.mul_inv M) r) r_ann
                simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h1
              rw [hM_mul]
              have hne : r.1 ≠ r_ann.1 := by rcases hr_ann with rfl | rfl <;> omega
              simp [hne]
            rw [hT_span] at hC
            induction hC using Submodule.span_induction with
            | mem x hx =>
              rcases hx with rfl | hx1
              · exact hW_ξ ξ₀ μ₀ (fun _ => rfl) ⟨0, by decide, hM0⟩
              · rw [Set.mem_singleton_iff.mp hx1]; exact hW_ξ ξ₁ μ₁ (fun _ => rfl) ⟨1, by decide, hM1⟩
            | zero => simp
            | add x y _ _ ihx ihy => rw [Matrix.mul_add, trace_add, ihx, ihy, add_zero]
            | smul c x _ ihx => rw [Matrix.mul_smul, trace_smul, ihx, smul_zero]
          obtain ⟨alg', hGF'_imp, _, _, hdrop⟩ :=
            exactAlgorithm_four_term_pair_basis_change_l1 alg G F idx hidx_inj hidx_G
              (fun k => by rw [hvG]; exact hidx_G k) M U' V' hU'F hpairs
              (hW_ann 2 (Or.inl rfl)) (hW_ann 3 (Or.inr rfl))
          have hGF' : ∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F :=
            fun i hi => hGF'_imp i hi (hGF i hi)
          have hv_alg8 : (alg.visibleTestLabels G).ncard = 8 := by rw [hvG, hG8]
          exact eight_plane_p_le_seven_excluded alg' hl F hF G hG8 hGF' (by omega)
      · -- SINGLE-ROW DEFECT (`u₀ = 0 ∨ u₁ = 0`):
        have hsing_wlog : ∀ (sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ su₀ : Fin 3 → K),
            sx₀ ∈ F → sx₁ ∈ F → F = Submodule.span K ({sx₀, sx₁} : Set (Fin 3 → K)) →
            sx'₀ ⬝ᵥ sx₀ = 1 → sx'₀ ⬝ᵥ sx₁ = 0 → sx'₁ ⬝ᵥ sx₀ = 0 → sx'₁ ⬝ᵥ sx₁ = 1 →
            sf₀ ⬝ᵥ sz₀ = 1 → sf₀ ⬝ᵥ sz₁ = 0 → sf₁ ⬝ᵥ sz₀ = 0 → sf₁ ⬝ᵥ sz₁ = 1 →
            vecMulVec sx₀ sf₀ ∈ alg.toCoefficients.supportedTests G →
            vecMulVec sx₁ sf₁ ∈ alg.toCoefficients.supportedTests G →
            alg.toCoefficients.supportedTests G =
              Submodule.span K ({vecMulVec sx₀ sf₀, vecMulVec sx₁ sf₁} : Set (Matrix (Fin 3) (Fin 3) K)) →
            su₀ ≠ 0 →
            (∀ i : G, sx'₁ ᵥ* alg.U i.1 ≠ 0 → alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 = 0) →
            (∀ i : G, alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1 = 0 → sx'₁ ᵥ* alg.U i.1 = 0) →
            (∀ i : G, alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 ≠ 0 →
              alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1 ≠ 0 → sx'₀ ᵥ* alg.U i.1 ∈ Submodule.span K {su₀}) →
            (∀ i : G, alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 = 0 → sx'₀ ᵥ* alg.U i.1 ∈ Submodule.span K {su₀}) →
            False := by
          intro sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ su₀ hsx0F hsx1F hsF_span
            hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsξ0 hsξ1 hsT_span hsu0_ne
            h_u1_kill_g0 h_g1_0_kill_u1 h_sh_u0 h_g0_0_u0
          -- Pack into a reusable inner lemma parameterized by `alg_cur` so `(2, 4, 2)` can reduce cleanly to `(3, 5, 0)`!
          let shared (ac : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) : Set I :=
            {i ∈ G | ac.toCoefficients.gamma (vecMulVec sx₀ sf₀) i ≠ 0 ∧
              ac.toCoefficients.gamma (vecMulVec sx₁ sf₁) i ≠ 0}
          have hsing_core : ∀ n : ℕ, ∀ (alg_c : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
              (shared alg_c).ncard = n →
              (∀ i ∈ G, (alg_c.U i).transpose ∈ matricesInto (S := Fin 3) F) →
              alg_c.visibleTestLabels G = G →
              vecMulVec sx₀ sf₀ ∈ alg_c.toCoefficients.supportedTests G →
              vecMulVec sx₁ sf₁ ∈ alg_c.toCoefficients.supportedTests G →
              alg_c.toCoefficients.supportedTests G =
                Submodule.span K ({vecMulVec sx₀ sf₀, vecMulVec sx₁ sf₁} : Set (Matrix (Fin 3) (Fin 3) K)) →
              (∀ i : G, sx'₁ ᵥ* alg_c.U i.1 ≠ 0 → alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 = 0) →
              (∀ i : G, alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1 = 0 → sx'₁ ᵥ* alg_c.U i.1 = 0) →
              (∀ i : G, alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 ≠ 0 →
                alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1 ≠ 0 → sx'₀ ᵥ* alg_c.U i.1 ∈ Submodule.span K {su₀}) →
              (∀ i : G, alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 = 0 → sx'₀ ᵥ* alg_c.U i.1 ∈ Submodule.span K {su₀}) →
              False := by
            intro count
            induction count using Nat.strong_induction_on
            rename_i n ih
            intro alg_c hcount hGF_c hvG_c hsξ0_c hsξ1_c hsT_span_c h1k0 h10k hsh_u0 hg0_u0
            have hsx₀_ne : sx₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hs00; exact one_ne_zero hs00.symm
            have hsx₁_ne : sx₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hs11; exact one_ne_zero hs11.symm
            have hsf₀_ne : sf₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hsf00; exact one_ne_zero hsf00.symm
            have hsf₁_ne : sf₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hsf11; exact one_ne_zero hsf11.symm
            have hsz₀_ne : sz₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hsf00; exact one_ne_zero hsf00.symm
            have hsz₁_ne : sz₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hsf11; exact one_ne_zero hsf11.symm
            let I₀ : Set I := {i ∈ G | alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0}
            let I₁ : Set I := {i ∈ G | alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0}
            let I_sh : Set I := {i ∈ G | alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i ≠ 0 ∧
              alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i ≠ 0}
            have hI₀_pure : ∀ i ∈ I₀, alg_c.U i ∈ fixedColumnSpace (Q := Fin 3) sx₀ ∧
                alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0 := fun i ⟨hiG, h1_0⟩ => by
              have hu1 := h10k ⟨i, hiG⟩ h1_0
              have hU := matrix_eq_two_row_vecMulVec F sx₀ sx₁ sx'₀ sx'₁ hsF_span.le hs00 hs01 hs10 hs11 (alg_c.U i) (hGF_c i hiG)
              rw [hu1] at hU; have h0v : vecMulVec sx₁ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
              rw [h0v, add_zero] at hU; exact ⟨⟨sx'₀ ᵥ* alg_c.U i, hU.symm⟩, h1_0⟩
            have hIsh_pure : ∀ i ∈ I_sh, alg_c.U i ∈ fixedColumnSpace (Q := Fin 3) sx₀ := fun i ⟨hiG, h0_ne, _⟩ => by
              have hu1 : sx'₁ ᵥ* alg_c.U i = 0 := by by_contra hnz; exact h0_ne (h1k0 ⟨i, hiG⟩ hnz)
              have hU := matrix_eq_two_row_vecMulVec F sx₀ sx₁ sx'₀ sx'₁ hsF_span.le hs00 hs01 hs10 hs11 (alg_c.U i) (hGF_c i hiG)
              rw [hu1] at hU; have h0v : vecMulVec sx₁ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
              rw [h0v, add_zero] at hU; exact ⟨sx'₀ ᵥ* alg_c.U i, hU.symm⟩
            have hdisj01 : Disjoint I₀ I₁ := Set.disjoint_left.mpr fun i ⟨hiG, h1_0⟩ ⟨_, h0_0⟩ => by
              have hiV : i ∈ alg_c.visibleTestLabels G := hvG_c.symm ▸ hiG
              rcases hiV with ⟨C, hC, hnz⟩
              rw [hsT_span_c] at hC; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hC
              apply hnz; simp [map_add, map_smul, h0_0, h1_0]
            have hdisj0s : Disjoint I₀ I_sh := Set.disjoint_left.mpr fun i ⟨_, h1_0⟩ ⟨_, _, h1_ne⟩ => h1_ne h1_0
            have hdisj1s : Disjoint I₁ I_sh := Set.disjoint_left.mpr fun i ⟨_, h0_0⟩ ⟨_, h0_ne, _⟩ => h0_ne h0_0
            have hG_part : G = I₀ ∪ I₁ ∪ I_sh := by
              ext i; constructor
              · intro hiG
                by_cases h1 : alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0
                · exact Or.inl (Or.inl ⟨hiG, h1⟩)
                · by_cases h0 : alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0
                  · exact Or.inl (Or.inr ⟨hiG, h0⟩)
                  · exact Or.inr ⟨hiG, h0, h1⟩
              · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
            have hn0_ge2 : 2 ≤ I₀.ncard := by
              let W_0 : Submodule K (Fin 3 → K) := Submodule.span K (insert su₀ ((fun i => sx'₀ ᵥ* alg_c.U i) '' I₀))
              have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_0 := fun w _ => by
                have hex := congrArg (fun M => sx'₀ ᵥ* M) (alg_c.rotate.exact_formula (vecMulVec sz₀ w) (vecMulVec sx₀ sf₀))
                have hlhs : sx'₀ ᵥ* (vecMulVec sx₀ sf₀ * vecMulVec sz₀ w) = w := by
                  rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hsf00, one_smul, vecMul_vecMulVec_w7, hs00, one_smul]
                rw [hlhs] at hex
                have hlin : sx'₀ ᵥ* (∑ i : I, (trace (alg_c.V i * vecMulVec sz₀ w) * trace (alg_c.W i * vecMulVec sx₀ sf₀)) • alg_c.U i) =
                    ∑ i : I, (trace (alg_c.V i * vecMulVec sz₀ w) * trace (alg_c.W i * vecMulVec sx₀ sf₀)) • (sx'₀ ᵥ* alg_c.U i) := by
                  ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                have hsum := hex.trans hlin; rw [hsum]; refine Submodule.sum_mem _ fun i _ => ?_
                by_cases hiG : i ∈ G
                · by_cases h1 : alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0
                  · exact W_0.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem su₀ ⟨i, ⟨hiG, h1⟩, rfl⟩))
                  · by_cases h0 : alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0
                    · rw [show trace (alg_c.W i * vecMulVec sx₀ sf₀) = 0 from h0, mul_zero, zero_smul]; exact W_0.zero_mem
                    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsh_u0 ⟨i, hiG⟩ h0 h1)
                      rw [← hc, smul_smul]; exact W_0.smul_mem _ (Submodule.subset_span (Set.mem_insert su₀ _))
                · have h0 : alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0 := (Coefficients.mem_supportedTests _ _ _).mp hsξ0_c i hiG
                  rw [show trace (alg_c.W i * vecMulVec sx₀ sf₀) = 0 from h0, mul_zero, zero_smul]; exact W_0.zero_mem
              have h3 : 3 ≤ finrank K W_0 := by
                have hm := Submodule.finrank_mono htop_le; rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
              have hle : finrank K W_0 ≤ I₀.ncard + 1 := by
                refine (finrank_span_le_card (R := K) (insert su₀ ((fun i => sx'₀ ᵥ* alg_c.U i) '' I₀))).trans ?_
                rw [← Set.ncard_eq_toFinset_card']
                exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite I₀)) 1)

              omega
            have hn1_ge3 : 3 ≤ I₁.ncard := by
              let W_1 : Submodule K (Fin 3 → K) := Submodule.span K ((fun i => sx'₁ ᵥ* alg_c.U i) '' I₁)
              have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_1 := fun w _ => by
                have hex := congrArg (fun M => sx'₁ ᵥ* M) (alg_c.rotate.exact_formula (vecMulVec sz₁ w) (vecMulVec sx₁ sf₁))
                have hlhs : sx'₁ ᵥ* (vecMulVec sx₁ sf₁ * vecMulVec sz₁ w) = w := by
                  rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hsf11, one_smul, vecMul_vecMulVec_w7, hs11, one_smul]
                rw [hlhs] at hex
                have hlin : sx'₁ ᵥ* (∑ i : I, (trace (alg_c.V i * vecMulVec sz₁ w) * trace (alg_c.W i * vecMulVec sx₁ sf₁)) • alg_c.U i) =
                    ∑ i : I, (trace (alg_c.V i * vecMulVec sz₁ w) * trace (alg_c.W i * vecMulVec sx₁ sf₁)) • (sx'₁ ᵥ* alg_c.U i) := by
                  ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                have hsum := hex.trans hlin; rw [hsum]; refine Submodule.sum_mem _ fun i _ => ?_
                by_cases hiG : i ∈ G
                · rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                  · rw [show trace (alg_c.W i * vecMulVec sx₁ sf₁) = 0 from (hI₀_pure i hi0).2, mul_zero, zero_smul]; exact W_1.zero_mem
                  · exact W_1.smul_mem _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
                  · obtain ⟨u, hu⟩ := hIsh_pure i hish
                    have h0 : sx'₁ ᵥ* alg_c.U i = 0 := by rw [← show vecMulVec sx₀ u = alg_c.U i from hu, vecMul_vecMulVec_w7, hs10, zero_smul]
                    rw [h0, smul_zero]; exact W_1.zero_mem
                · have h0 : alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0 := (Coefficients.mem_supportedTests _ _ _).mp hsξ1_c i hiG
                  rw [show trace (alg_c.W i * vecMulVec sx₁ sf₁) = 0 from h0, mul_zero, zero_smul]; exact W_1.zero_mem
              have h3 : 3 ≤ finrank K W_1 := by
                have hm := Submodule.finrank_mono htop_le; rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
              have hle : finrank K W_1 ≤ I₁.ncard := by
                refine (finrank_span_le_card (R := K) ((fun i => sx'₁ ᵥ* alg_c.U i) '' I₁)).trans ?_
                rw [← Set.ncard_eq_toFinset_card']
                exact Set.ncard_image_le
              omega
            have hn0s_le4 : I₀.ncard + I_sh.ncard ≤ 4 := by
              have huc := Set.ncard_union_eq hdisj0s (Set.toFinite I₀) (Set.toFinite I_sh)
              have hle4 := alg_c.column_class_capacity_at_twenty_one rfl rfl rfl hl sx₀ hsx₀_ne (I₀ ∪ I_sh)
                (Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; rcases hi with hi0 | hish; exact (hI₀_pure i hi0).1; exact hIsh_pure i hish))
              rw [huc] at hle4; exact hle4.1
            have hsum8 : I₀.ncard + I₁.ncard + I_sh.ncard = 8 := by
              have h1 := Set.ncard_union_eq (Disjoint.union_left hdisj0s hdisj1s) (Set.toFinite (I₀ ∪ I₁)) (Set.toFinite I_sh)
              have h2 := Set.ncard_union_eq hdisj01 (Set.toFinite I₀) (Set.toFinite I₁)
              rw [← hG_part, hG8] at h1; rw [h2] at h1; exact h1.symm
            -- Exhaustive quota split on `(I₀.ncard, I₁.ncard, I_sh.ncard)`:
            have hD0_le_span : matricesInto (S := Fin 3) (Submodule.span K {sf₀}) ≤ Submodule.span K (alg_c.V '' (I₀ ∪ I_sh)) := by
              intro B hB
              obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hsf₀_ne
              have hM_eq : ∃ v : Fin 3 → K, B = vecMulVec v sf₀ := by
                refine ⟨fun r => B r c₀ * (sf₀ c₀)⁻¹, ?_⟩; ext r c
                have hr : B.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({sf₀} : Set (Fin 3 → K)) :=
                  (mem_matricesInto _ B).mp hB ⟨Pi.single r 1, rfl⟩
                obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hr
                have hrc : ∀ j, B r j = k * sf₀ j := fun j => by
                  simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul] using (congrFun hk j).symm
                calc B r c = k * sf₀ c := hrc c
                  _ = (B r c₀ * (sf₀ c₀)⁻¹) * sf₀ c := by rw [hrc c₀, mul_assoc k (sf₀ c₀), mul_inv_cancel₀ (show sf₀ c₀ ≠ 0 from hc₀), mul_one]
              obtain ⟨v, rfl⟩ := hM_eq
              have hex := alg_c.rotate.rotate.exact_formula (vecMulVec sx₀ sf₀) (vecMulVec v sx'₀)
              have hlhs : vecMulVec v sx'₀ * vecMulVec sx₀ sf₀ = vecMulVec v sf₀ := by
                rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, hs00, one_smul]
              rw [hlhs] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
              change (trace (alg_c.W i * vecMulVec sx₀ sf₀) *
                trace (alg_c.U i * vecMulVec v sx'₀)) • alg_c.V i ∈ _
              by_cases hiG : i ∈ G
              · rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Or.inl hi0, rfl⟩)
                · rw [show trace (alg_c.W i * vecMulVec sx₀ sf₀) = 0 from hi1.2, zero_mul, zero_smul]; exact Submodule.zero_mem _
                · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Or.inr hish, rfl⟩)
              · rw [show trace (alg_c.W i * vecMulVec sx₀ sf₀) = 0 from (Coefficients.mem_supportedTests _ _ _).mp hsξ0_c i hiG, zero_mul, zero_smul]
                exact Submodule.zero_mem _
            have hD1_le_span : matricesInto (S := Fin 3) (Submodule.span K {sf₁}) ≤ Submodule.span K (alg_c.V '' I₁) := by
              intro B hB
              obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hsf₁_ne
              have hM_eq : ∃ v : Fin 3 → K, B = vecMulVec v sf₁ := by
                refine ⟨fun r => B r c₀ * (sf₁ c₀)⁻¹, ?_⟩; ext r c
                have hr : B.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({sf₁} : Set (Fin 3 → K)) :=
                  (mem_matricesInto _ B).mp hB ⟨Pi.single r 1, rfl⟩
                obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hr
                have hrc : ∀ j, B r j = k * sf₁ j := fun j => by
                  simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul] using (congrFun hk j).symm
                calc B r c = k * sf₁ c := hrc c
                  _ = (B r c₀ * (sf₁ c₀)⁻¹) * sf₁ c := by rw [hrc c₀, mul_assoc k (sf₁ c₀), mul_inv_cancel₀ (show sf₁ c₀ ≠ 0 from hc₀), mul_one]
              obtain ⟨v, rfl⟩ := hM_eq
              have hex := alg_c.rotate.rotate.exact_formula (vecMulVec sx₁ sf₁) (vecMulVec v sx'₁)
              have hlhs : vecMulVec v sx'₁ * vecMulVec sx₁ sf₁ = vecMulVec v sf₁ := by
                rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, hs11, one_smul]
              rw [hlhs] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
              change (trace (alg_c.W i * vecMulVec sx₁ sf₁) *
                trace (alg_c.U i * vecMulVec v sx'₁)) • alg_c.V i ∈ _
              by_cases hiG : i ∈ G
              · rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                · rw [show trace (alg_c.W i * vecMulVec sx₁ sf₁) = 0 from (hI₀_pure i hi0).2, zero_mul, zero_smul]; exact Submodule.zero_mem _
                · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
                · obtain ⟨u, hu⟩ := hIsh_pure i hish
                  have h0 : trace (alg_c.U i * vecMulVec v sx'₁) = 0 := by
                    rw [← show vecMulVec sx₀ u = alg_c.U i from hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, hs10, zero_smul, zero_dotProduct]
                  rw [h0, mul_zero, zero_smul]; exact Submodule.zero_mem _
              · rw [show trace (alg_c.W i * vecMulVec sx₁ sf₁) = 0 from (Coefficients.mem_supportedTests _ _ _).mp hsξ1_c i hiG, zero_mul, zero_smul]
                exact Submodule.zero_mem _
            -- Case split on `(I₀.ncard + I_sh.ncard = 3)` vs `(4, 4, 0)` vs `(2, 4, 2)` vs `(3, 4, 1)`:
            have hd0dim : finrank K (matricesInto (S := Fin 3) (Submodule.span K {sf₀})) = 3 := by
              simp only [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hsf₀_ne, mul_one, one_mul]
            have hquota : finrank K (Submodule.span K (alg_c.V '' (I₀ ∪ I_sh))) ≤ I₀.ncard + I_sh.ncard := by
              refine (finrank_span_le_card (R := K) (alg_c.V '' (I₀ ∪ I_sh))).trans ?_
              rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_union_eq hdisj0s (Set.toFinite I₀) (Set.toFinite I_sh)]
              exact Set.ncard_image_le
            have hmin := Submodule.finrank_mono hD0_le_span
            have hq : (I₀.ncard + I_sh.ncard = 3) ∨
                (I_sh.ncard = 0 ∧ I₀.ncard = 4 ∧ I₁.ncard = 4) ∨
                (I_sh.ncard = 2 ∧ I₀.ncard = 2 ∧ I₁.ncard = 4) ∨
                (I_sh.ncard = 1 ∧ I₀.ncard = 3 ∧ I₁.ncard = 4) := by omega
            rcases hq with h0s_3 | ⟨hsh0, hn0_4, hn1_4⟩ | ⟨hsh2, hn0_2, hn1_4⟩ | ⟨hsh1, hn0_3, hn1_4⟩
            · -- Three labels on the first column. Only use w annihilating su₀.
              have hn1_5 : I₁.ncard = 5 := by omega
              let d_c := buildEightPlaneRegularExtData alg_c hl F hF G hG8 hGF_c
              have hsT_sub : Submodule.span K ({vecMulVec sx₀ sf₀, vecMulVec sx₁ sf₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
                  alg_c.toCoefficients.supportedTests G := hsT_span_c.ge
              let Cnorm := extNormMatrix d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ hsT_sub
              have hprops := extNormMatrix_props d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁
                hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsT_sub
              let ePair := extNormPairEquiv d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ hsz₀_ne hsz₁_ne
                hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsT_sub
              let row0 : d_c.S →ₗ[K] (Fin 3 → K) :=
                { toFun := fun s => sx'₀ ᵥ* (Cnorm s).1
                  map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
                  map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
              let row1 : d_c.S →ₗ[K] (Fin 3 → K) :=
                { toFun := fun s => sx'₁ ᵥ* (Cnorm s).1
                  map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
                  map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
              let D₁_sub : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K (alg_c.V '' I₁)
              have hD1_le5 : finrank K D₁_sub ≤ 5 := by
                refine (finrank_span_le_card (R := K) (alg_c.V '' I₁)).trans ?_
                rw [← Set.ncard_eq_toFinset_card']
                exact (Set.ncard_image_le (Set.toFinite I₁)).trans hn1_5.le
              have hrow1_all : ∀ (g : d_c.G_idx) (τ : d_c.K_g g) (w : Fin 3 → K),
                  vecMulVec w (row1 τ.1) ∈ d_c.B_g g ⊔ D₁_sub := fun g τ w => by
                refine ext_row_slice_inclusion_w7 d_c g τ (Cnorm τ.1) (hprops.1 τ.1) sx'₁ ⊤ D₁_sub ?_ w Submodule.mem_top
                intro i hiG _ _
                rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                · obtain ⟨u, hu⟩ := (hI₀_pure i hi0).1
                  exact Or.inl (by rw [← show vecMulVec sx₀ u = alg_c.U i from hu, vecMul_vecMulVec_w7, hs10, zero_smul, zero_dotProduct])
                · exact Or.inr (Submodule.subset_span ⟨i, hi1, rfl⟩)
                · obtain ⟨u, hu⟩ := hIsh_pure i hish
                  exact Or.inl (by rw [← show vecMulVec sx₀ u = alg_c.U i from hu, vecMul_vecMulVec_w7, hs10, zero_smul, zero_dotProduct])
              have hrow1_le1 : ∀ g : d_c.G_idx, finrank K ((d_c.K_g g).map row1) ≤ 1 := fun g =>
                ext_row_proj_dim_le_one (d_c.K_g g) row1 sz₁ sf₁ hsf11 (fun y => hprops.2.2.1 y.1)
                  (d_c.B_g g) D₁_sub (d_c.r g) 2 (d_c.hr_def g).symm hD1_le5
                  hD1_le_span (hrow1_all g) (by have := d_c.hr_le3 g; omega)
              let W_0 := coordinateHyperplane su₀
              have hW0_dim2 : finrank K W_0 = 2 := by
                have hh := finrank_coordinateHyperplane_add_one su₀ hsu0_ne
                rw [Fintype.card_fin] at hh
                change finrank K (coordinateHyperplane su₀) = 2; omega
              let D₀_sub := Submodule.span K (alg_c.V '' I₀)
              have hD0_n : finrank K D₀_sub ≤ I₀.ncard := by
                refine (finrank_span_le_card (R := K) (alg_c.V '' I₀)).trans ?_
                rw [← Set.ncard_eq_toFinset_card']
                exact Set.ncard_image_le (Set.toFinite I₀)
              have hW0_sf0 : ∀ w ∈ W_0, vecMulVec w sf₀ ∈ D₀_sub := fun w hw => by
                have hex := alg_c.rotate.rotate.exact_formula (vecMulVec sx₀ sf₀) (vecMulVec w sx'₀)
                have hlhs : vecMulVec w sx'₀ * vecMulVec sx₀ sf₀ = vecMulVec w sf₀ := by
                  rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, hs00, one_smul]
                rw [hlhs] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
                change (trace (alg_c.W i * vecMulVec sx₀ sf₀) * trace (alg_c.U i * vecMulVec w sx'₀)) • alg_c.V i ∈ D₀_sub
                by_cases hiG : i ∈ G
                · rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi0, rfl⟩)
                  · rw [show trace (alg_c.W i * vecMulVec sx₀ sf₀) = 0 from hi1.2, zero_mul, zero_smul]; exact Submodule.zero_mem _
                  · obtain ⟨lami, hlam⟩ := Submodule.mem_span_singleton.mp (hsh_u0 ⟨i, hiG⟩ hish.2.1 hish.2.2)
                    have h0 : trace (alg_c.U i * vecMulVec w sx'₀) = 0 := by
                      rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, ← hlam, smul_dotProduct, smul_eq_mul,
                        show su₀ ⬝ᵥ w = 0 from hw, mul_zero]
                    rw [h0, mul_zero, zero_smul]; exact Submodule.zero_mem _
                · rw [show trace (alg_c.W i * vecMulVec sx₀ sf₀) = 0 from (Coefficients.mem_supportedTests _ _ _).mp hsξ0_c i hiG, zero_mul, zero_smul]
                  exact Submodule.zero_mem _
              have hW0_row0 : ∀ (g : d_c.G_idx) (τ : d_c.K_g g) (w : Fin 3 → K), w ∈ W_0 → vecMulVec w (row0 τ.1) ∈ d_c.B_g g ⊔ D₀_sub := fun g τ w hw => by
                refine ext_row_slice_inclusion_w7 d_c g τ (Cnorm τ.1) (hprops.1 τ.1) sx'₀ W_0 D₀_sub ?_ w hw
                intro i hiG w' hw'
                rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                · exact Or.inr (Submodule.subset_span ⟨i, hi0, rfl⟩)
                · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hg0_u0 ⟨i, hiG⟩ hi1.2)
                  exact Or.inl (by rw [← ha, smul_dotProduct, show su₀ ⬝ᵥ w' = 0 from hw', smul_zero])
                · obtain ⟨lami, hlam⟩ := Submodule.mem_span_singleton.mp (hsh_u0 ⟨i, hiG⟩ hish.2.1 hish.2.2)
                  exact Or.inl (by
                    rw [← hlam, smul_dotProduct,
                      show su₀ ⬝ᵥ w' = 0 from hw', smul_zero])
              let T := transposeLinearEquiv (Fin 3) (Fin 3) K K
              let R := (matricesInto (S := Fin 3) W_0).map T.toLinearMap
              have hR6 : finrank K R = 6 := by
                let Y := matricesInto (S := Fin 3) W_0
                let E : Y ≃ₗ[K] R := Submodule.equivMapOfInjective T.toLinearMap T.injective Y
                rw [← E.finrank_eq]
                simp [Y, finrank_matricesInto, hW0_dim2]
              have hRout (M) (hm : M ∈ R) : M.transpose ∈ matricesInto (S := Fin 3) W_0 := by
                obtain ⟨A, hA, rfl⟩ := hm
                change A.transpose.transpose ∈ _
                rwa [Matrix.transpose_transpose]
              have hRle (D : Submodule K (Matrix (Fin 3) (Fin 3) K))
                  (h : ∀ w ∈ W_0, ∀ v, vecMulVec w v ∈ D) : R ≤ D := by
                intro M hM
                have hex : M = ∑ c : Fin 3, vecMulVec (fun r => M r c) (Pi.single c 1) := by
                  ext r j
                  simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
                rw [hex]
                refine Submodule.sum_mem _ fun c _ => h _ ?_ _
                apply (mem_matricesInto _ M.transpose).mp (hRout M hM)
                refine ⟨Pi.single c 1, ?_⟩
                ext r
                simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
              have hsplit0 (D : Submodule K (Matrix (Fin 3) (Fin 3) K))
                  (hsub : D₀_sub ≤ D)
                  (h : ∀ w ∈ W_0, ∀ v ∈ coordinateHyperplane sz₀, vecMulVec w v ∈ D) :
                  ∀ w ∈ W_0, ∀ v, vecMulVec w v ∈ D := by
                intro w hw v
                have ht : v - (v ⬝ᵥ sz₀) • sf₀ ∈ coordinateHyperplane sz₀ := by
                  change sz₀ ⬝ᵥ (v - (v ⬝ᵥ sz₀) • sf₀) = 0
                  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm sz₀ sf₀,
                    hsf00, mul_one, dotProduct_comm, sub_self]
                have he : vecMulVec w v = (v ⬝ᵥ sz₀) • vecMulVec w sf₀ +
                    vecMulVec w (v - (v ⬝ᵥ sz₀) • sf₀) := by
                  ext r j
                  simp only [vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.sub_apply,
                    Pi.smul_apply, smul_eq_mul]
                  ring
                rw [he]
                exact D.add_mem (D.smul_mem _ (hsub (hW0_sf0 w hw))) (h w hw _ ht)
              have hdim_z0 : finrank K (coordinateHyperplane sz₀) = 2 := by
                have hh := finrank_coordinateHyperplane_add_one sz₀ hsz₀_ne
                rw [Fintype.card_fin] at hh
                omega
              have hrow0_le1 (g : d_c.G_idx) : finrank K ((d_c.K_g g).map row0) ≤ 1 := by
                by_contra! hgt
                have hm : (d_c.K_g g).map row0 ≤ coordinateHyperplane sz₀ := by
                  rintro _ ⟨s, _, rfl⟩
                  exact hprops.2.1 s
                have hf := Submodule.finrank_mono hm
                have he := Submodule.eq_of_le_of_finrank_eq hm (by omega)
                have hr : R ≤ d_c.B_g g ⊔ D₀_sub := by
                  apply hRle
                  apply hsplit0 _ le_sup_right
                  intro w hw v hv
                  rw [← he] at hv
                  obtain ⟨s, hs, rfl⟩ := hv
                  exact hW0_row0 g ⟨s, hs⟩ w hw
                have ha := Submodule.finrank_mono hr
                have hb := Submodule.finrank_sup_add_finrank_inf_eq (d_c.B_g g) D₀_sub
                have hc := d_c.hr_le3 g
                rw [← d_c.hr_def g] at hb
                have heq : R = d_c.B_g g ⊔ D₀_sub :=
                  Submodule.eq_of_le_of_finrank_eq hr (by omega)
                have h0 : I_sh = ∅ := (Set.ncard_eq_zero (Set.toFinite I_sh)).mp (by omega)
                have hbase : matricesInto (S := Fin 3) (Submodule.span K {sf₀}) ≤ D₀_sub := by
                  rw [h0, Set.union_empty] at hD0_le_span
                  exact hD0_le_span
                obtain ⟨y, hy⟩ := exists_dotProduct_eq_one_w7 su₀ hsu0_ne
                have hyR : vecMulVec y sf₀ ∈ R := by
                  rw [heq]
                  refine Submodule.mem_sup_right (hbase ?_)
                  rw [mem_matricesInto]
                  rintro _ ⟨q, rfl⟩
                  change q ᵥ* vecMulVec y sf₀ ∈ _
                  rw [vecMul_vecMulVec_w7]
                  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
                have hyW : y ∈ W_0 := by
                  apply (mem_matricesInto _ _).mp (hRout _ hyR)
                  refine ⟨sz₀, ?_⟩
                  change sz₀ ᵥ* (vecMulVec y sf₀).transpose = y
                  have ht : (vecMulVec y sf₀).transpose = vecMulVec sf₀ y := by
                    ext i j; simp [vecMulVec, mul_comm]
                  rw [ht, vecMul_vecMulVec_w7, dotProduct_comm, hsf00, one_smul]
                exact one_ne_zero (hy.symm.trans ((dotProduct_comm _ _).trans hyW))
              have hKdim (g : d_c.G_idx) :
                  finrank K (d_c.K_g g) ≤ finrank K ((d_c.K_g g).map row0) +
                    finrank K ((d_c.K_g g).map row1) := by
                have hinj : Function.Injective (fun y : d_c.K_g g => (row0 y.1, row1 y.1)) := fun y₁ y₂ heq =>
                  Subtype.ext (hprops.2.2.2 (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
                let ψ : d_c.K_g g →ₗ[K] ((d_c.K_g g).map row0 × (d_c.K_g g).map row1) :=
                  { toFun := fun y => (⟨row0 y.1, ⟨y.1, y.2, rfl⟩⟩, ⟨row1 y.1, ⟨y.1, y.2, rfl⟩⟩)
                    map_add' := fun _ _ => by ext <;> simp [map_add]
                    map_smul' := fun _ _ => by ext <;> simp [map_smul] }
                have hψ_inj : Function.Injective ψ := fun _ _ h => hinj
                  (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h)))
                have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
                rw [Module.finrank_prod] at h1
                exact h1
              have hr_le2 (g : d_c.G_idx) : d_c.r g ≤ 2 := by
                by_contra hgt
                have hr3 : d_c.r g = 3 := by have := d_c.hr_le3 g; omega
                have hdle : finrank K (d_c.K_g g) ≤ 2 := by
                  have hdk := hKdim g
                  have hd0 := hrow0_le1 g
                  have hd1 := hrow1_le1 g
                  omega
                by_cases hd2 : finrank K (d_c.K_g g) = 2
                · exact ext_full_group_d2_impossible hl hF hG8 hGF_c d_c sx₀ sx₁ sf₀ sf₁ sz₀ sz₁
                    hsx0F hsx1F hsF_span hsf00 hsf01 hsf10 hsf11 hsξ0_c hsξ1_c g hr3 hd2
                let J_out : Set I := Gᶜ \ d_c.g_set g
                have hg_sub : d_c.g_set g ⊆ Gᶜ := fun i hi => by rw [d_c.hg_def g] at hi; exact hi.1
                have hGc13 : (Gᶜ : Set I).ncard = 13 := by
                  have hs := Set.ncard_add_ncard_compl G; rw [hG8, Nat.card_eq_fintype_card, hl] at hs; omega
                have hg_le4 : (d_c.g_set g).ncard ≤ 4 := by rw [d_c.hg_size g, hr3]; omega
                have hJ9 : 9 ≤ J_out.ncard := by rw [Set.ncard_sdiff hg_sub, hGc13]; omega
                have hdir_ne : d_c.dirs g ≠ 0 := by
                  obtain ⟨j₀, hj₀⟩ := d_c.hdirs_nonempty g; intro hz; have := d_c.hy₀ j₀.1 j₀.2; rw [hj₀, hz, zero_dotProduct] at this; exact one_ne_zero this.symm
                let F' : Submodule K (Fin 3 → K) := coordinateHyperplane (d_c.dirs g)
                have hF'2 : finrank K F' = 2 := by
                  have hh := finrank_coordinateHyperplane_add_one (d_c.dirs g) hdir_ne; rw [Fintype.card_fin] at hh; change finrank K (coordinateHyperplane (d_c.dirs g)) = 2; omega
                have hJ_in : J_out ⊆ {j : I | (alg_c.rotate.U j).transpose ∈ matricesInto (S := Fin 3) F'} := fun j hj =>
                  d_c.hRg3_orth g hr3 j hj.1 (fun heq => hj.2 (d_c.hg_def g ▸ ⟨hj.1, heq⟩))
                have hle8 := (Set.ncard_le_ncard hJ_in (Set.toFinite _)).trans
                  (plane_card_le_eight_unconditional alg_c.rotate hl F' hF'2)
                omega
              -- Two distinct normalized second rows must use at least nine dimensions in total.
              have hdim_z1 : finrank K (coordinateHyperplane sz₁) = 2 := by
                have hh := finrank_coordinateHyperplane_add_one sz₁ hsz₁_ne
                rw [Fintype.card_fin] at hh
                omega
              have hsecond (g : d_c.G_idx) (τ : d_c.K_g g) (hn : row1 τ.1 ≠ 0) :
                  d_c.r g = 2 ∧ finrank K D₁_sub = 5 := by
                obtain ⟨k, σ, hout⟩ : ∃ (k : d_c.G_idx) (σ : d_c.K_g k),
                    row1 σ.1 ∉ Submodule.span K {row1 τ.1} := by
                  by_contra! hall
                  have hle : coordinateHyperplane sz₁ ≤ Submodule.span K {row1 τ.1} := by
                    intro v hv
                    obtain ⟨s, hs⟩ := ePair.surjective (0, ⟨v, hv⟩)
                    have he : row1 s = v := congrArg Subtype.val (congrArg Prod.snd hs)
                    rw [← he, ← d_c.hproj_sum s, map_sum]
                    exact Submodule.sum_mem _ fun i _ => hall i (d_c.proj i s)
                  have ht := Submodule.finrank_mono hle
                  rw [hdim_z1, finrank_span_singleton hn] at ht
                  omega
                let J := d_c.K_g g ⊔ d_c.K_g k
                let B := d_c.B_g g ⊔ d_c.B_g k
                have hdim : 2 ≤ finrank K (J.map row1) := by
                  have hlt : Submodule.span K {row1 τ.1} < J.map row1 := by
                    refine lt_of_le_not_ge (Submodule.span_le.mpr ?_) ?_
                    · rintro v hv
                      rw [Set.mem_singleton_iff.mp hv]
                      exact ⟨τ.1, Submodule.mem_sup_left τ.2, rfl⟩
                    intro h
                    exact hout (h ⟨σ.1, Submodule.mem_sup_right σ.2, rfl⟩)
                  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
                  rw [finrank_span_singleton hn] at hlt'
                  exact hlt'
                have hB := Submodule.finrank_sup_add_finrank_inf_eq (d_c.B_g g) (d_c.B_g k)
                rw [← d_c.hr_def g, ← d_c.hr_def k] at hB
                have hk2 := hr_le2 k
                have hg2 := hr_le2 g
                have hbig : 9 ≤ finrank K B + finrank K D₁_sub := by
                  by_contra hsmall
                  have hle := ext_row_proj_dim_le_one J row1 sz₁ sf₁ hsf11
                    (fun y => hprops.2.2.1 y.1) B D₁_sub (finrank K B) (finrank K D₁_sub - 3)
                    rfl (by omega) hD1_le_span (by
                      rintro ⟨s, hs⟩ w
                      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
                      change vecMulVec w (row1 (u + v)) ∈ _
                      rw [map_add, show vecMulVec w (row1 u + row1 v) =
                        vecMulVec w (row1 u) + vecMulVec w (row1 v) by
                          ext r j; simp [vecMulVec, mul_add]]
                      have hg' : d_c.B_g g ⊔ D₁_sub ≤ B ⊔ D₁_sub := sup_le_sup le_sup_left le_rfl
                      have hk' : d_c.B_g k ⊔ D₁_sub ≤ B ⊔ D₁_sub := sup_le_sup le_sup_right le_rfl
                      exact Submodule.add_mem _ (hg' (hrow1_all g ⟨u, hu⟩ w))
                        (hk' (hrow1_all k ⟨v, hv⟩ w)))
                    (by dsimp only [B] at hsmall ⊢; omega)
                  omega
                dsimp only [B] at hbig
                omega
              have hD1eq : finrank K D₁_sub = 5 := by
                by_contra hn
                have hbot : coordinateHyperplane sz₁ = ⊥ := by
                  rw [eq_bot_iff]
                  intro v hv
                  obtain ⟨s, hs⟩ := ePair.surjective (0, ⟨v, hv⟩)
                  have he : row1 s = v := congrArg Subtype.val (congrArg Prod.snd hs)
                  rw [Submodule.mem_bot, ← he, ← d_c.hproj_sum s, map_sum]
                  exact Finset.sum_eq_zero fun i _ => by
                    by_contra hh
                    exact hn (hsecond i (d_c.proj i s) hh).2
                rw [hbot, finrank_bot] at hdim_z1
                omega
              -- Without shared labels the five independent V's force five pure U's.
              have hn0_2 : I₀.ncard = 2 := by
                by_contra hn
                have hsh_empty : I_sh = ∅ := (Set.ncard_eq_zero (Set.toFinite I_sh)).mp (by omega)
                have hall : ∀ i ∈ I₁, sx'₀ ᵥ* alg_c.U i = 0 := by
                  intro i₁ hi1_mem
                  by_contra hi1_u0
                  obtain ⟨w, hw⟩ := exists_dotProduct_eq_one_w7 _ hi1_u0
                  let c : I → K := fun i => trace (alg_c.W i * vecMulVec sx₁ sf₁) *
                    trace (alg_c.U i * vecMulVec w sx'₀)
                  have hc : c i₁ ≠ 0 := by
                    have hnz : alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i₁ ≠ 0 :=
                      fun hz => Set.disjoint_left.mp hdisj01 ⟨hi1_mem.1, hz⟩ hi1_mem
                    dsimp only [c]
                    rw [trace_mul_vecMulVec_w7 (alg_c.U i₁), dotProduct_mulVec_eq_vecMul_w7,
                      dotProduct_comm (sx'₀ ᵥ* alg_c.U i₁), hw, mul_one]
                    exact hnz
                  have he : (∑ i : I, c i • alg_c.V i) = 0 := by
                    have ht := alg_c.rotate.rotate.exact_formula (vecMulVec sx₁ sf₁) (vecMulVec w sx'₀)
                    rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, hs01, zero_smul] at ht
                    exact ht.symm.trans (by ext r j; simp [vecMulVec])
                  let D := Submodule.span K (alg_c.V '' (I₁ \ {i₁}))
                  have hrest : ∑ i ∈ Finset.univ.erase i₁, c i • alg_c.V i ∈ D := by
                    refine Submodule.sum_mem _ fun i hi => ?_
                    by_cases hi1 : i ∈ I₁
                    · exact D.smul_mem _ (Submodule.subset_span
                        ⟨i, ⟨hi1, (Finset.mem_erase.mp hi).1⟩, rfl⟩)
                    · have hz : trace (alg_c.W i * vecMulVec sx₁ sf₁) = 0 := by
                        by_cases hiG : i ∈ G
                        · rw [hG_part, hsh_empty, Set.union_empty] at hiG
                          rcases hiG with hi0 | hi1'
                          · exact (hI₀_pure i hi0).2
                          · exact False.elim (hi1 hi1')
                        · exact (Coefficients.mem_supportedTests _ _ _).mp hsξ1_c i hiG
                      dsimp only [c]
                      rw [hz, zero_mul, zero_smul]
                      exact D.zero_mem
                  have hvi : alg_c.V i₁ ∈ D := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at he
                    have hh := D.smul_mem (c i₁)⁻¹ (show c i₁ • alg_c.V i₁ ∈ D by
                      rw [eq_neg_of_add_eq_zero_left he]; exact D.neg_mem hrest)
                    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hh
                  have hsub : D₁_sub ≤ D := by
                    refine Submodule.span_le.mpr ?_
                    rintro _ ⟨i, hi, rfl⟩
                    by_cases hi' : i = i₁
                    · rwa [hi']
                    · exact Submodule.subset_span ⟨i, ⟨hi, hi'⟩, rfl⟩
                  have hd := (Submodule.finrank_mono hsub).trans
                    (finrank_span_le_card (R := K) (alg_c.V '' (I₁ \ {i₁})))
                  rw [← Set.ncard_eq_toFinset_card'] at hd
                  have hl' := hd.trans (Set.ncard_image_le (Set.toFinite _))
                  rw [Set.ncard_sdiff_singleton_of_mem hi1_mem, hn1_5, hD1eq] at hl'
                  omega
                have hc := alg_c.column_class_capacity_at_twenty_one rfl rfl rfl hl sx₁ hsx₁_ne I₁
                  (Submodule.span_le.mpr (by
                    rintro _ ⟨i, hi, rfl⟩
                    have hU := matrix_eq_two_row_vecMulVec F sx₀ sx₁ sx'₀ sx'₁ hsF_span.le
                      hs00 hs01 hs10 hs11 (alg_c.U i) (hGF_c i hi.1)
                    rw [hall i hi, show vecMulVec sx₀ (0 : Fin 3 → K) = 0 by
                      ext a b; simp [vecMulVec], zero_add] at hU
                    exact ⟨_, hU.symm⟩))
                have := hc.1
                omega
              have hsurj0 : (⊤ : Submodule K d_c.S).map row0 = coordinateHyperplane sz₀ := by
                refine le_antisymm ?_ ?_
                · rintro _ ⟨s, _, rfl⟩; exact hprops.2.1 s
                · intro v hv; obtain ⟨s, hs⟩ := ePair.surjective (⟨v, hv⟩, 0)
                  exact ⟨s, Submodule.mem_top, congrArg Subtype.val (congrArg Prod.fst hs)⟩
              obtain ⟨g₁, τ₁, hne1⟩ : ∃ (g₁ : d_c.G_idx) (τ₁ : d_c.K_g g₁), row0 τ₁.1 ≠ 0 := by
                by_contra! hall0
                have hbot : (⊤ : Submodule K d_c.S).map row0 = ⊥ := by
                  rw [eq_bot_iff]; rintro _ ⟨s, _, rfl⟩; rw [← d_c.hproj_sum s, map_sum]
                  exact Finset.sum_eq_zero fun g _ => hall0 g (d_c.proj g s)
                rw [← hsurj0, hbot, finrank_bot] at hdim_z0; omega
              obtain ⟨g₂, τ₂, hnot2⟩ : ∃ (g₂ : d_c.G_idx) (τ₂ : d_c.K_g g₂), row0 τ₂.1 ∉ Submodule.span K {row0 τ₁.1} := by
                by_contra! hall
                have hsub : (⊤ : Submodule K d_c.S).map row0 ≤ Submodule.span K {row0 τ₁.1} := by
                  rintro _ ⟨s, _, rfl⟩; rw [← d_c.hproj_sum s, map_sum]
                  exact Submodule.sum_mem _ fun g _ => hall g (d_c.proj g s)
                have hle1 : finrank K ((⊤ : Submodule K d_c.S).map row0) ≤ 1 := (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (R := K) _).trans (by simp))
                rw [hsurj0, hdim_z0] at hle1; omega
              have hne2 : row0 τ₂.1 ≠ 0 := fun h => hnot2 (by rw [h]; exact Submodule.zero_mem _)
              -- The two independent first rows fill the six-dimensional column plane R.
              have hpair : Submodule.span K {row0 τ₁.1, row0 τ₂.1} = coordinateHyperplane sz₀ := by
                refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
                · rintro _ (h | h)
                  · rw [h]; exact hprops.2.1 τ₁.1
                  · rw [Set.mem_singleton_iff.mp h]; exact hprops.2.1 τ₂.1
                · have hlt : Submodule.span K {row0 τ₁.1} <
                      Submodule.span K {row0 τ₁.1, row0 τ₂.1} := by
                    refine lt_of_le_not_ge (Submodule.span_le.mpr ?_) ?_
                    · rintro v hv
                      rw [Set.mem_singleton_iff.mp hv]
                      exact Submodule.subset_span (by simp)
                    intro h
                    exact hnot2 (h (Submodule.subset_span (by simp)))
                  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
                  rw [finrank_span_singleton hne1] at hlt'
                  have hup : finrank K (Submodule.span K {row0 τ₁.1, row0 τ₂.1}) ≤ 2 := by
                    refine (finrank_span_le_card (R := K) _).trans ?_
                    rw [← Set.ncard_eq_toFinset_card']
                    exact (Set.ncard_insert_le _ _).trans (by simp)
                  omega
              have hg12 : g₁ ≠ g₂ := by
                intro h
                subst g₂
                have hl' : coordinateHyperplane sz₀ ≤ (d_c.K_g g₁).map row0 := by
                  rw [← hpair]
                  refine Submodule.span_le.mpr ?_
                  rintro _ (he | he)
                  · rw [he]; exact ⟨_, τ₁.2, rfl⟩
                  · rw [Set.mem_singleton_iff.mp he]; exact ⟨_, τ₂.2, rfl⟩
                have hh := Submodule.finrank_mono hl'
                have := hrow0_le1 g₁
                omega
              let B12 := d_c.B_g g₁ ⊔ d_c.B_g g₂
              let D12 := B12 ⊔ D₀_sub
              have hfill : ∀ w ∈ W_0, ∀ v, vecMulVec w v ∈ D12 := by
                apply hsplit0 _ le_sup_right
                intro w hw v hv
                rw [← hpair] at hv
                obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
                have he : vecMulVec w (a • row0 τ₁.1 + b • row0 τ₂.1) =
                    a • vecMulVec w (row0 τ₁.1) + b • vecMulVec w (row0 τ₂.1) := by
                  ext r j
                  simp [vecMulVec, mul_add, mul_left_comm]
                rw [he]
                have h₁ : d_c.B_g g₁ ⊔ D₀_sub ≤ D12 := sup_le_sup le_sup_left le_rfl
                have h₂ : d_c.B_g g₂ ⊔ D₀_sub ≤ D12 := sup_le_sup le_sup_right le_rfl
                exact D12.add_mem (D12.smul_mem _ (h₁ (hW0_row0 g₁ τ₁ w hw)))
                  (D12.smul_mem _ (h₂ (hW0_row0 g₂ τ₂ w hw)))
              have hsubR := hRle D12 hfill
              have hr12 : d_c.r g₁ = 2 ∧ d_c.r g₂ = 2 ∧ R = D12 := by
                have ha := Submodule.finrank_mono hsubR
                have hb := Submodule.finrank_sup_add_finrank_inf_eq B12 D₀_sub
                have hc := Submodule.finrank_sup_add_finrank_inf_eq (d_c.B_g g₁) (d_c.B_g g₂)
                rw [← d_c.hr_def g₁, ← d_c.hr_def g₂] at hc
                have hi := hr_le2 g₁
                have hj := hr_le2 g₂
                change finrank K D12 + _ = finrank K B12 + _ at hb
                change finrank K B12 + _ = _ at hc
                exact ⟨by omega, by omega, Submodule.eq_of_le_of_finrank_eq hsubR (by omega)⟩
              have hgon (g : d_c.G_idx) (i : I) (hi : i ∈ d_c.g_set g) :
                  i ∈ Gᶜ ∧ alg_c.V i ∈ d_c.B_g g := by
                rw [d_c.hg_def] at hi
                obtain ⟨hiJ, hiα⟩ := hi
                rw [d_c.hBg_def]
                exact ⟨hiJ, Submodule.subset_span ⟨⟨⟨i, hiJ⟩, hiα⟩, rfl⟩⟩
              let A := d_c.g_set g₁ ∪ d_c.g_set g₂
              have hcard : (A ∪ I₀).ncard ≤ 8 := by
                refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
                  (plane_card_le_eight_unconditional alg_c.rotate hl W_0 hW0_dim2)
                intro i hi
                change (alg_c.V i).transpose ∈ matricesInto (S := Fin 3) W_0
                apply hRout
                rw [hr12.2.2]
                rcases hi with (h | h) | h
                · exact Submodule.mem_sup_left (Submodule.mem_sup_left (hgon _ _ h).2)
                · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hgon _ _ h).2)
                · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, h, rfl⟩)
              have hdisA : Disjoint A I₀ := by
                refine Set.disjoint_left.mpr ?_
                rintro i (h | h) hi <;> exact (hgon _ _ h).1 hi.1
              rw [Set.ncard_union_eq hdisA (Set.toFinite _) (Set.toFinite _)] at hcard
              dsimp only [A] at hcard
              rw [Set.ncard_union_eq (d_c.hg_disj _ _ hg12) (Set.toFinite _) (Set.toFinite _),
                d_c.hg_size, d_c.hg_size, hr12.1, hr12.2.1] at hcard
              have hpos (g : d_c.G_idx) (τ : d_c.K_g g) (h : row0 τ.1 ≠ 0) :
                  0 < finrank K (d_c.K_g g) := by
                by_contra! hn
                have hm := τ.2
                have hzero : τ.val = 0 := (Submodule.mem_bot K).mp ((Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)).le hm)
                exact h (by rw [hzero, map_zero])
              have hpos1 := hpos g₁ τ₁ hne1
              have hpos2 := hpos g₂ τ₂ hne2
              have hdim1 : finrank K (d_c.K_g g₁) = 1 := by omega
              have hdim2 : finrank K (d_c.K_g g₂) = 1 := by omega
              -- Every other projection maps R into one line.
              let Dbase := matricesInto (S := Fin 3) (Submodule.span K {sf₀})
              have hDsub : D₀_sub ≤ Dbase := by
                have heq := Submodule.eq_of_le_of_finrank_eq hD0_le_span (by omega)
                exact (Submodule.span_mono (Set.image_mono Set.subset_union_left)).trans heq.ge
              have hfactor (M : Matrix (Fin 3) (Fin 3) K) (hM : M ∈ D₀_sub) :
                  ∃ y, M = vecMulVec y sf₀ := by
                refine ⟨M *ᵥ sz₀, ?_⟩
                ext r j
                have hm : M r ∈ Submodule.span K {sf₀} := by
                  apply (mem_matricesInto _ M).mp (hDsub hM)
                  refine ⟨Pi.single r 1, ?_⟩
                  ext a; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
                obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
                change M r j = (M r ⬝ᵥ sz₀) * sf₀ j
                simp only [← ha, smul_dotProduct, hsf00, smul_eq_mul, mul_one, Pi.smul_apply]
              have hother (k : d_c.G_idx) (hk1 : k ≠ g₁) (hk2 : k ≠ g₂) :
                  (∀ τ : d_c.K_g k, row0 τ.1 = 0) ∧
                  (∀ w ∈ W_0, ∀ v, d_c.P_g k (vecMulVec w v) ∈ Submodule.span K {d_c.L_g k sf₀}) := by
                have hp (M : Matrix (Fin 3) (Fin 3) K) (hm : M ∈ D12) :
                    d_c.P_g k M ∈ Submodule.span K {d_c.L_g k sf₀} := by
                  obtain ⟨b, hb, m, hm', rfl⟩ := Submodule.mem_sup.mp hm
                  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hb
                  obtain ⟨z, rfl⟩ := hfactor m hm'
                  rw [map_add, map_add, d_c.hPg_orth k g₁ hk1 x hx, d_c.hPg_orth k g₂ hk2 y hy,
                    zero_add, zero_add, d_c.hPg_factor]
                  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
                refine ⟨?_, fun w hw v => hp _ (hfill w hw v)⟩
                intro τ
                by_contra hn
                obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
                change row0 τ.1 j ≠ 0 at hj
                let z := Pi.single j (1 : K) - sf₀ j • sz₀
                have hz : sf₀ ⬝ᵥ z = 0 := by
                  dsimp only [z]
                  rw [dotProduct_sub, dotProduct_smul, hsf00]
                  simp [dotProduct, Pi.single_apply]
                have hz' : row0 τ.1 ⬝ᵥ z = row0 τ.1 j := by
                  have ha : row0 τ.1 ⬝ᵥ sz₀ = 0 := by rw [dotProduct_comm]; exact hprops.2.1 τ.1
                  dsimp only [z]
                  rw [dotProduct_sub, dotProduct_smul, ha, smul_zero, sub_zero]
                  simp [dotProduct, Pi.single_apply]
                have hle : W_0 ≤ Submodule.span K {(d_c.L_g k sf₀).1 *ᵥ z} := by
                  intro w hw
                  obtain ⟨x, hx, m, hm, he⟩ := Submodule.mem_sup.mp (hW0_row0 k τ w hw)
                  have hx' : x ∈ D12 := by
                    rw [← add_sub_cancel_right x m, he]
                    exact D12.sub_mem (hfill w hw _) (Submodule.mem_sup_right hm)
                  have hp' := hp x hx'
                  rw [d_c.hPg_self k x hx] at hp'
                  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp'
                  have he' := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M *ᵥ z) he
                  obtain ⟨y, rfl⟩ := hfactor m hm
                  have hxv : x = a • (d_c.L_g k sf₀).1 := congrArg Subtype.val ha.symm
                  change (x + vecMulVec y sf₀) *ᵥ z = vecMulVec w (row0 τ.1) *ᵥ z at he'
                  rw [hxv, Matrix.add_mulVec, Matrix.smul_mulVec,
                    mulVec_vecMulVec_w7, hz, zero_smul, add_zero, mulVec_vecMulVec_w7, hz'] at he'
                  refine Submodule.mem_span_singleton.mpr ⟨(row0 τ.1 j)⁻¹ * a, ?_⟩
                  rw [← smul_smul, he', smul_smul, inv_mul_cancel₀ hj, one_smul]
                have hle' := Submodule.finrank_mono hle
                have hbound : finrank K (Submodule.span K {(d_c.L_g k sf₀).1 *ᵥ z}) ≤ 1 :=
                  (finrank_span_le_card (R := K) _).trans (by simp)
                omega
              let active := fun k : d_c.G_idx => k ≠ g₁ ∧ k ≠ g₂ ∧ ∃ τ : d_c.K_g k, τ ≠ 0
              have hactive (k : d_c.G_idx) (hk : active k) :
                  finrank K (d_c.K_g k) ≤ 1 ∧ ∀ w ∈ W_0, d_c.dirs k ⬝ᵥ w = 0 := by
                obtain ⟨h1, h2, τ, hn⟩ := hk
                obtain ⟨hzero, hp⟩ := hother k h1 h2
                have hbot : (d_c.K_g k).map row0 = ⊥ := by
                  rw [eq_bot_iff]
                  rintro _ ⟨s, hs, rfl⟩
                  exact (Submodule.mem_bot K).mpr (hzero ⟨s, hs⟩)
                have hd := hKdim k
                rw [hbot, finrank_bot, zero_add] at hd
                refine ⟨hd.trans (hrow1_le1 k), ?_⟩
                have hn1 : row1 τ.1 ≠ 0 := by
                  intro hz
                  apply hn
                  apply Subtype.ext
                  apply hprops.2.2.2
                  apply Prod.ext
                  · change row0 τ.1 = row0 0
                    rw [hzero τ, map_zero]
                  · change row1 τ.1 = row1 0
                    rw [hz, map_zero]
                have hr := (hsecond k τ hn1).1
                intro w hw
                by_contra hnw
                have hle : (⊤ : Submodule K (d_c.B_g k)) ≤ Submodule.span K {d_c.L_g k sf₀} := by
                  intro b _
                  obtain ⟨v, rfl⟩ := d_c.hLg_surj k b
                  have hm := hp w hw v
                  rw [d_c.hPg_factor] at hm
                  have hh := (Submodule.span K {d_c.L_g k sf₀}).smul_mem (d_c.dirs k ⬝ᵥ w)⁻¹ hm
                  rwa [smul_smul, inv_mul_cancel₀ hnw, one_smul] at hh
                have hle' := Submodule.finrank_mono hle
                rw [finrank_top, ← d_c.hr_def k, hr] at hle'
                have hbound : finrank K (Submodule.span K {d_c.L_g k sf₀}) ≤ 1 :=
                  (finrank_span_le_card (R := K) _).trans (by simp)
                omega
              have huniq (k j : d_c.G_idx) (hk : active k) (hj : active j) : k = j := by
                have hn (i : d_c.G_idx) : d_c.dirs i ⬝ᵥ d_c.y₀ = 1 := by
                  obtain ⟨t, ht⟩ := d_c.hdirs_nonempty i
                  rw [← ht]
                  exact d_c.hy₀ t.1 t.2
                have hu : su₀ ⬝ᵥ d_c.y₀ ≠ 0 := fun hz =>
                  one_ne_zero ((hn k).symm.trans ((hactive k hk).2 _ hz))
                apply d_c.hdirs_inj
                ext r
                let a := (su₀ ⬝ᵥ Pi.single r 1) / (su₀ ⬝ᵥ d_c.y₀)
                have hw : Pi.single r 1 - a • d_c.y₀ ∈ W_0 := by
                  change su₀ ⬝ᵥ (Pi.single r 1 - a • d_c.y₀) = 0
                  dsimp only [a]
                  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]
                have hval (i : d_c.G_idx) (hi : active i) : d_c.dirs i r = a := by
                  have hh := (hactive i hi).2 _ hw
                  rw [dotProduct_sub, dotProduct_smul, hn i, smul_eq_mul, mul_one] at hh
                  simpa [dotProduct, Pi.single_apply] using sub_eq_zero.mp hh
                exact (hval k hk).trans (hval j hj).symm
              obtain ⟨k, hk, hcov⟩ : ∃ k : d_c.G_idx, finrank K (d_c.K_g k) ≤ 1 ∧
                  ∀ j, active j → j = k := by
                by_cases h : ∃ j, active j
                · obtain ⟨j, hj⟩ := h
                  exact ⟨j, (hactive j hj).1, fun i hi => huniq i j hi hj⟩
                · exact ⟨g₁, hdim1.le, fun i hi => False.elim (h ⟨i, hi⟩)⟩
              let ψ := (d_c.proj g₁).prod ((d_c.proj g₂).prod (d_c.proj k))
              have hi : Function.Injective ψ := by
                intro s t he
                have hp : ∀ j, d_c.proj j s = d_c.proj j t := by
                  intro j
                  by_cases hj : j = g₁
                  · subst j; exact congrArg Prod.fst he
                  by_cases hj' : j = g₂
                  · subst j; exact congrArg Prod.fst (congrArg Prod.snd he)
                  by_cases ha : active j
                  · rw [hcov j ha]; exact congrArg Prod.snd (congrArg Prod.snd he)
                  have hm : ∀ u : d_c.K_g j, u = 0 := fun u => by
                    by_contra hu
                    exact ha ⟨hj, hj', u, hu⟩
                  exact (hm _).trans (hm _).symm
                rw [← d_c.hproj_sum s, ← d_c.hproj_sum t]
                exact Finset.sum_congr rfl fun j _ => congrArg Subtype.val (hp j)
              have hd := capacity_three_targets K d_c.S (d_c.K_g g₁) (d_c.K_g g₂) (d_c.K_g k) ψ hi
              rw [d_c.hS_dim4,hdim1,hdim2] at hd
              omega
            · -- `(4, 4, 0)`: `I_sh = ∅`, `I₀.ncard = 4, I₁.ncard = 4`:
              have hsh_empty : I_sh = ∅ := (Set.ncard_eq_zero (Set.toFinite I_sh)).mp hsh0
              by_cases hall0 : ∀ i ∈ I₁, sx'₀ ᵥ* alg_c.U i = 0
              · exact ext_four_four_pure_excluded alg_c hl F hF G I₀ I₁ hG8 hGF_c
                  sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ hsx0F hsx1F hsF_span hs00 hs01 hs10 hs11
                  hsf00 hsf01 hsf10 hsf11 hsξ0_c hsξ1_c
                  (by rw [hG_part, hsh_empty]; simp) hdisj01


                  (fun i hi => (hI₀_pure i hi).1) (fun i hi => by
                    have hU := matrix_eq_two_row_vecMulVec F sx₀ sx₁ sx'₀ sx'₁ hsF_span.le hs00 hs01 hs10 hs11 (alg_c.U i) (hGF_c i hi.1)
                    rw [hall0 i hi] at hU; have h0v : vecMulVec sx₀ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
                    rw [h0v, zero_add] at hU; exact ⟨sx'₁ ᵥ* alg_c.U i, hU.symm⟩)
              · obtain ⟨i₁, hi1_mem, hi1_u0⟩ : ∃ i₁ ∈ I₁, sx'₀ ᵥ* alg_c.U i₁ ≠ 0 := by
                  by_contra! hn; exact hall0 hn
                let c_v : I₁ → K := fun i =>
                  (Submodule.mem_span_singleton.mp (hg0_u0 ⟨i.1, i.2.1⟩ i.2.2)).choose * alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1
                have hrel : (∑ i : I₁, c_v i • alg_c.V i.1) = 0 := by
                  have h_all : ∀ B : Matrix (Fin 3) (Fin 3) K, (∑ i : I₁, c_v i * trace (alg_c.V i.1 * B)) = 0 := fun B => by
                    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hsu0_ne
                    have hexB := congrFun (congrArg (fun M => sx'₀ ᵥ* M) (alg_c.rotate.exact_formula B (vecMulVec sx₁ sf₁))) j₀
                    have hlhs0 : sx'₀ ᵥ* (vecMulVec sx₁ sf₁ * B) = 0 := by
                      rw [vecMul_vecMulVec_mul_w7, hs01, zero_smul]
                    rw [hlhs0, Pi.zero_apply] at hexB
                    have hsum_I1 : (sx'₀ ᵥ* (∑ i : I, (trace (alg_c.V i * B) * trace (alg_c.W i * vecMulVec sx₁ sf₁)) • alg_c.U i)) j₀ =
                        ∑ i : I₁, (c_v i * trace (alg_c.V i.1 * B)) * su₀ j₀ := by
                      have hlin : sx'₀ ᵥ* (∑ i : I, (trace (alg_c.V i * B) * trace (alg_c.W i * vecMulVec sx₁ sf₁)) • alg_c.U i) =
                          ∑ i : I, (trace (alg_c.V i * B) * trace (alg_c.W i * vecMulVec sx₁ sf₁)) • (sx'₀ ᵥ* alg_c.U i) := by
                        ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                      rw [hlin, Finset.sum_apply]
                      calc (∑ x : I, (trace (alg_c.V x * B) * trace (alg_c.W x * vecMulVec sx₁ sf₁)) * (sx'₀ ᵥ* alg_c.U x) j₀)
                          = ∑ x : I, if x ∈ I₁ then (trace (alg_c.V x * B) * trace (alg_c.W x * vecMulVec sx₁ sf₁)) * (sx'₀ ᵥ* alg_c.U x) j₀ else 0 := by
                            refine Finset.sum_congr rfl fun i _ => ?_
                            by_cases hi1 : i ∈ I₁
                            · simp [hi1]
                            · rw [if_neg hi1]
                              by_cases hiG : i ∈ G
                              · rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1') | hsh
                                · rw [show trace (alg_c.W i * vecMulVec sx₁ sf₁) = 0 from (hI₀_pure i hi0).2, mul_zero, zero_mul]
                                · exact False.elim (hi1 hi1')
                                · rw [hsh_empty] at hsh; exact False.elim hsh
                              · rw [show trace (alg_c.W i * vecMulVec sx₁ sf₁) = 0 from (Coefficients.mem_supportedTests _ _ _).mp hsξ1_c i hiG, mul_zero, zero_mul]
                        _ = ∑ i : I₁, (c_v i * trace (alg_c.V i.1 * B)) * su₀ j₀ := by
                            rw [← Finset.sum_filter]
                            symm
                            refine Finset.sum_bij (fun i _ => i.1)
                              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
                              (fun _ _ _ _ h => Subtype.ext h)
                              (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
                              fun i _ => ?_



                            dsimp [c_v]
                            have hspec := (Submodule.mem_span_singleton.mp (hg0_u0 ⟨i.1, i.2.1⟩ i.2.2)).choose_spec
                            have hj := congrFun hspec.symm j₀
                            change (sx'₀ ᵥ* alg_c.U i.1) j₀ = (Submodule.mem_span_singleton.mp (hg0_u0 ⟨i.1, i.2.1⟩ i.2.2)).choose * su₀ j₀ at hj
                            rw [hj]; change _ = (trace (alg_c.V i.1 * B) * alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1) * ((Submodule.mem_span_singleton.mp (hg0_u0 ⟨i.1, i.2.1⟩ i.2.2)).choose * su₀ j₀)
                            ring
                    have hz := hexB.trans hsum_I1
                    rw [← Finset.sum_mul] at hz
                    exact (mul_eq_zero.mp hz.symm).resolve_right hj₀

                  ext r s
                  have h0 := h_all (vecMulVec (Pi.single s 1) (Pi.single r 1))
                  have hcalc : (∑ i : I₁, c_v i • alg_c.V i.1) r s = ∑ i : I₁, c_v i * trace (alg_c.V i.1 * vecMulVec (Pi.single s 1) (Pi.single r 1)) := by
                    simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_mul_vecMulVec_w7]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    have hm : (Pi.single r (1 : K)) ⬝ᵥ (alg_c.V i.1 *ᵥ Pi.single s 1) = alg_c.V i.1 r s := by
                      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
                    rw [hm]
                  rw [hcalc]; exact h0
                have hci1_ne : c_v ⟨i₁, hi1_mem⟩ ≠ 0 := by
                  dsimp [c_v]
                  have hc_ne : (Submodule.mem_span_singleton.mp (hg0_u0 ⟨i₁, hi1_mem.1⟩ hi1_mem.2)).choose ≠ 0 := fun h0 => hi1_u0 (by
                    have hs := (Submodule.mem_span_singleton.mp (hg0_u0 ⟨i₁, hi1_mem.1⟩ hi1_mem.2)).choose_spec; rw [h0, zero_smul] at hs; exact hs.symm)
                  have hg_ne : alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i₁ ≠ 0 := fun hg0 =>
                    Set.disjoint_left.mp hdisj01 ⟨hi1_mem.1, hg0⟩ hi1_mem
                  exact mul_ne_zero hc_ne hg_ne
                have hsub : Submodule.span K (alg_c.V '' I₁) = Submodule.span K (alg_c.V '' (I₁ \ {i₁})) := by
                  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono Set.diff_subset))
                  rintro _ ⟨i, hi, rfl⟩
                  by_cases heq : i = i₁
                  · subst i
                    have hsum_eq : alg_c.V i₁ = ∑ j ∈ (Finset.univ : Finset I₁).erase ⟨i₁, hi1_mem⟩, (-((c_v ⟨i₁, hi1_mem⟩)⁻¹ * c_v j)) • alg_c.V j.1 := by
                      have h1 := Finset.add_sum_erase Finset.univ (fun j : I₁ => c_v j • alg_c.V j.1) (Finset.mem_univ ⟨i₁, hi1_mem⟩)
                      rw [hrel] at h1
                      have hsm := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => (c_v ⟨i₁, hi1_mem⟩)⁻¹ • M) (eq_neg_of_add_eq_zero_left h1)
                      rw [smul_smul, inv_mul_cancel₀ hci1_ne, one_smul, smul_neg, ← neg_smul, Finset.smul_sum] at hsm
                      change alg_c.V i₁ = _ at hsm; rw [hsm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [smul_smul]; ring_nf
                    rw [hsum_eq]; refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
                    exact Submodule.subset_span ⟨j.1, ⟨j.2, fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)⟩, rfl⟩
                  · exact Submodule.subset_span ⟨i, ⟨hi, heq⟩, rfl⟩
                have hdim_sub : finrank K (Submodule.span K (alg_c.V '' I₁)) ≤ 3 := by
                  rw [hsub]
                  refine (finrank_span_le_card (R := K) (alg_c.V '' (I₁ \ {i₁}))).trans ?_
                  rw [← Set.ncard_eq_toFinset_card']
                  exact (Set.ncard_image_le (Set.toFinite _)).trans (by
                    rw [Set.ncard_sdiff_singleton_of_mem hi1_mem, hn1_4])
                have hD1_dim3 : finrank K (matricesInto (S := Fin 3) (Submodule.span K {sf₁})) = 3 := by
                  simp only [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hsf₁_ne, mul_one, one_mul]
                have hmin1 := Submodule.finrank_mono hD1_le_span
                have heq_span := Submodule.eq_of_le_of_finrank_eq hD1_le_span (by omega)
                have hV_I1 : ∀ i ∈ I₁, alg_c.V i ∈ matricesInto (S := Fin 3) (Submodule.span K {sf₁}) := fun i hi =>
                  heq_span ▸ Submodule.subset_span ⟨i, hi, rfl⟩
                -- Apply `ℓ = 0` `B_line_contradiction` on `(sz₁, sf₁)`:
                let d_c := buildEightPlaneRegularExtData alg_c hl F hF G hG8 hGF_c
                have hsT_sub : Submodule.span K ({vecMulVec sx₀ sf₀, vecMulVec sx₁ sf₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
                    alg_c.toCoefficients.supportedTests G := hsT_span_c.ge
                let Cnorm := extNormMatrix d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ hsT_sub
                have hprops := extNormMatrix_props d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁
                  hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsT_sub
                let ePair := extNormPairEquiv d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ hsz₀_ne hsz₁_ne
                  hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsT_sub
                let row1 : d_c.S →ₗ[K] (Fin 3 → K) :=
                  { toFun := fun s => sx'₁ ᵥ* (Cnorm s).1
                    map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
                    map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
                let D1_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {sf₁})
                have hrow1_all : ∀ (g : d_c.G_idx) (τ : d_c.K_g g) (w : Fin 3 → K),
                    vecMulVec w (row1 τ.1) ∈ d_c.B_g g ⊔ D1_base := fun g τ w => by
                  refine ext_row_slice_inclusion_w7 d_c g τ (Cnorm τ.1) (hprops.1 τ.1) sx'₁ ⊤ D1_base ?_ w Submodule.mem_top
                  intro i hiG _ _
                  rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                  · obtain ⟨u, hu⟩ := (hI₀_pure i hi0).1
                    exact Or.inl (by rw [← show vecMulVec sx₀ u = alg_c.U i from hu, vecMul_vecMulVec_w7, hs10, zero_smul, zero_dotProduct])
                  · exact Or.inr (hV_I1 i hi1)
                  · rw [hsh_empty] at hish; exact False.elim hish
                have hrow1_le1 : ∀ g : d_c.G_idx, finrank K ((d_c.K_g g).map row1) ≤ 1 := fun g =>
                  ext_row_proj_dim_le_one (d_c.K_g g) row1 sz₁ sf₁ hsf11 (fun y => hprops.2.2.1 y.1)
                    (d_c.B_g g) D1_base (d_c.r g) 0 (d_c.hr_def g).symm (by change finrank K (matricesInto (S := Fin 3) (Submodule.span K {sf₁})) ≤ 3 + 0; omega) le_rfl
                    (hrow1_all g) (by have := d_c.hr_le3 g; omega)
                have hsurj1 : (⊤ : Submodule K d_c.S).map row1 = coordinateHyperplane sz₁ := by
                  refine le_antisymm ?_ ?_
                  · rintro _ ⟨s, _, rfl⟩; exact hprops.2.2.1 s
                  · intro v hv; obtain ⟨s, hs⟩ := ePair.surjective (0, ⟨v, hv⟩)
                    exact ⟨s, Submodule.mem_top, congrArg Subtype.val (congrArg Prod.snd hs)⟩
                have hdim_z1 : finrank K (coordinateHyperplane sz₁) = 2 := by
                  have hh := finrank_coordinateHyperplane_add_one sz₁ hsz₁_ne; rw [Fintype.card_fin] at hh; omega
                obtain ⟨g₁, τ₁, hne1⟩ : ∃ (g₁ : d_c.G_idx) (τ₁ : d_c.K_g g₁), row1 τ₁.1 ≠ 0 := by
                  by_contra! hall0
                  have hbot : (⊤ : Submodule K d_c.S).map row1 = ⊥ := by
                    rw [eq_bot_iff]; rintro _ ⟨s, _, rfl⟩; rw [← d_c.hproj_sum s, map_sum]
                    exact Finset.sum_eq_zero fun g _ => hall0 g (d_c.proj g s)
                  rw [← hsurj1, hbot, finrank_bot] at hdim_z1; omega
                obtain ⟨g₂, τ₂, hnot2⟩ : ∃ (g₂ : d_c.G_idx) (τ₂ : d_c.K_g g₂), row1 τ₂.1 ∉ Submodule.span K {row1 τ₁.1} := by
                  by_contra! hall
                  have hsub : (⊤ : Submodule K d_c.S).map row1 ≤ Submodule.span K {row1 τ₁.1} := by
                    rintro _ ⟨s, _, rfl⟩; rw [← d_c.hproj_sum s, map_sum]
                    exact Submodule.sum_mem _ fun g _ => hall g (d_c.proj g s)
                  have hle1 : finrank K ((⊤ : Submodule K d_c.S).map row1) ≤ 1 := (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (R := K) _).trans (by simp))
                  rw [hsurj1, hdim_z1] at hle1; omega
                have hne2 : row1 τ₂.1 ≠ 0 := fun h => hnot2 (by rw [h]; exact Submodule.zero_mem _)
                have hli12 : LinearIndependent K ![row1 τ₁.1, row1 τ₂.1] := by
                  rw [linearIndependent_fin2]; refine ⟨hne2, fun a ha => hnot2 ?_⟩
                  change a • row1 τ₂.1 = row1 τ₁.1 at ha
                  by_cases ha0 : a = 0
                  · rw [ha0, zero_smul] at ha; exact False.elim (hne1 ha.symm)
                  · have heq : row1 τ₂.1 = a⁻¹ • row1 τ₁.1 := by
                      rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
                    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                exact eight_plane_seven_single_row_B_line_contradiction sz₁ sf₁ hsf11 0 0 0 ![row1 τ₁.1, row1 τ₂.1] hli12
                  (fun k => by fin_cases k <;> [exact hprops.2.2.1 τ₁.1; exact hprops.2.2.1 τ₂.1])
                  (fun _ => by
                    intro k
                    have hτ_ne : ∀ (g : d_c.G_idx) (τ : d_c.K_g g), row1 τ.1 ≠ 0 → d_c.r g = 3 := fun g τ hnz => by
                      have hli_fτ : LinearIndependent K ![sf₁, row1 τ.1] := by
                        rw [linearIndependent_fin2]; refine ⟨hnz, fun a ha => ?_⟩
                        have hd := congrArg (fun v => v ⬝ᵥ sz₁) ha
                        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_dotProduct, smul_eq_mul, hsf11,
                          show row1 τ.1 ⬝ᵥ sz₁ = 0 from by rw [dotProduct_comm]; exact hprops.2.2.1 τ.1, mul_zero] at hd
                        exact one_ne_zero hd.symm
                      let W2 := matricesInto (S := Fin 3) (Submodule.span K {sf₁, row1 τ.1})
                      have hW2_le : W2 ≤ d_c.B_g g ⊔ D1_base := fun M hM => by
                        have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
                          ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
                        rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
                        have hmr : M r ∈ Submodule.span K ({sf₁, row1 τ.1} : Set (Fin 3 → K)) := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, by ext j; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]⟩
                        generalize hrow : M r = vv at hmr ⊢
                        clear hrow
                        induction hmr using Submodule.span_induction with
                        | mem v hv =>
                          rcases hv with hfirst | h2
                          · rw [show v = sf₁ from hfirst]; refine Submodule.mem_sup_right ?_; rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
                            have heq : (vecMulVec (Pi.single r (1 : K)) sf₁).vecMulLinear q = (q r) • sf₁ := by
                              ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
                            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                          · rw [Set.mem_singleton_iff.mp h2]; exact hrow1_all g τ (Pi.single r 1)
                        | zero => have : vecMulVec (Pi.single r (1 : K)) (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
                                  rw [this]; exact Submodule.zero_mem _
                        | add u v _ _ ih1 ih2 =>
                          have : vecMulVec (Pi.single r (1 : K)) (u + v) = vecMulVec (Pi.single r (1 : K)) u + vecMulVec (Pi.single r (1 : K)) v := by ext a b; simp [vecMulVec, mul_add]
                          rw [this]; exact Submodule.add_mem _ ih1 ih2
                        | smul c v _ ih =>
                          have : vecMulVec (Pi.single r (1 : K)) (c • v) = c • vecMulVec (Pi.single r (1 : K)) v := by ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm]
                          rw [this]; exact Submodule.smul_mem _ _ ih
                      have hdimW : finrank K W2 = 6 := by
                        rw [finrank_matricesInto, Fintype.card_fin, pair_set_eq_range_w7, finrank_span_eq_card hli_fτ]; decide
                      have hm := Submodule.finrank_mono hW2_le
                      have hs := Submodule.finrank_sup_add_finrank_inf_eq (d_c.B_g g) D1_base
                      have := d_c.hr_le3 g; rw [← d_c.hr_def g, hD1_dim3] at hs; omega
                    have hne2 : row1 τ₂.1 ≠ 0 := fun hz => hnot2 (hz ▸ Submodule.zero_mem _)
                    have hg12_ne : g₁ ≠ g₂ := fun heq => by
                      subst heq; apply hnot2
                      have hrOne : finrank K ((d_c.K_g g₁).map row1) = 1 := by
                        have hpos : 1 ≤ finrank K ((d_c.K_g g₁).map row1) := Nat.pos_of_ne_zero fun h0 => hne1 (by
                          have m : row1 τ₁.1 ∈ (d_c.K_g g₁).map row1 := ⟨τ₁.1, τ₁.2, rfl⟩
                          rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at m; exact m)
                        exact le_antisymm (hrow1_le1 g₁) hpos
                      have hsp := eq_span_singleton_of_mem_of_finrank_eq_one hrOne (⟨τ₁.1, τ₁.2, rfl⟩ : row1 τ₁.1 ∈ (d_c.K_g g₁).map row1) hne1
                      rw [← hsp]; exact ⟨τ₂.1, τ₂.2, rfl⟩
                    have hr3_1 := hτ_ne g₁ τ₁ hne1
                    obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (d_c.dirs g₁) (by
                      obtain ⟨j₀, hj₀⟩ := d_c.hdirs_nonempty g₁; intro hz; have := d_c.hy₀ j₀.1 j₀.2; rw [hj₀, hz, zero_dotProduct] at this; exact one_ne_zero this.symm)
                    obtain ⟨b, hb, M_d, hMd, hbm⟩ := Submodule.mem_sup.mp (hrow1_all g₂ τ₂ y)
                    have hP := congrArg (d_c.P_g g₁) hbm
                    rw [map_add, d_c.hPg_orth g₁ g₂ hg12_ne b hb, zero_add, d_c.hPg_factor g₁ y (row1 τ₂.1), dotProduct_comm, hy, one_smul] at hP
                    have hMd_span : d_c.P_g g₁ M_d ∈ Submodule.span K {d_c.L_g g₁ sf₁} := by
                      have hM_rows : M_d = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M_d r) := by ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
                      rw [hM_rows, map_sum]; refine Submodule.sum_mem _ fun r _ => ?_
                      obtain ⟨k', hk'⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M_d).mp hMd ⟨Pi.single r 1, rfl⟩)
                      rw [show M_d r = k' • sf₁ from by ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun hk'.symm j]
                      rw [show vecMulVec (Pi.single r (1 : K)) (k' • sf₁) = vecMulVec (k' • Pi.single r 1) sf₁ from by ext a b; simp [vecMulVec]; ring, d_c.hPg_factor]
                      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                    have hL_inj : Function.Injective (d_c.L_g g₁) :=
                      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
                        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← d_c.hr_def g₁, hr3_1])).mpr (d_c.hLg_surj g₁)
                    have hin : row1 τ₂.1 ∈ Submodule.span K {sf₁} := by
                      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hP ▸ hMd_span)
                      rw [← map_smul] at hc; rw [hL_inj hc.symm]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                    exfalso; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hin
                    have hdot : row1 τ₂.1 ⬝ᵥ sz₁ = 0 := by rw [dotProduct_comm]; exact hprops.2.2.1 τ₂.1
                    rw [← hc, smul_dotProduct, smul_eq_mul, hsf11, mul_one] at hdot
                    exact hne2 (by rw [← hc, hdot, zero_smul]))
                  (fun h => absurd rfl h)
            · -- `(2, 4, 2)`: `I_sh = {i_a, i_b}` shares `U = lam • (sx₀ ⊗ su₀)` → `2 × 2` mixing drops to `p' ≤ 7` OR `(3, 5, 0)`!
              obtain ⟨i_a, i_b, hne_ab, hIsh_pair⟩ := ncard_eq_two_w7 hsh2
              have hia_G : i_a ∈ G := (hIsh_pair ▸ Set.mem_insert i_a {i_b} : i_a ∈ I_sh).1
              have hib_G : i_b ∈ G := (hIsh_pair ▸ Set.mem_insert_of_mem i_a (Set.mem_singleton i_b) : i_b ∈ I_sh).1
              have hia_sh : i_a ∈ I_sh := hIsh_pair ▸ Set.mem_insert i_a {i_b}
              have hib_sh : i_b ∈ I_sh := hIsh_pair ▸ Set.mem_insert_of_mem i_a (Set.mem_singleton i_b)
              have hU_ab : ∀ i ∈ I_sh, ∃ lami : K, lami ≠ 0 ∧ alg_c.U i = lami • vecMulVec sx₀ su₀ := fun i hi => by
                obtain ⟨u, hu⟩ := hIsh_pure i hi
                have hx0_u : sx'₀ ᵥ* alg_c.U i = u := by rw [← show vecMulVec sx₀ u = alg_c.U i from hu, vecMul_vecMulVec_w7, hs00, one_smul]
                obtain ⟨lami, hlam⟩ := Submodule.mem_span_singleton.mp (hsh_u0 ⟨i, hi.1⟩ hi.2.1 hi.2.2)
                have hU_eq : alg_c.U i = lami • vecMulVec sx₀ su₀ := by
                  rw [← show vecMulVec sx₀ u = alg_c.U i from hu, ← hx0_u, ← hlam]; ext a b; simp [vecMulVec, smul_eq_mul] <;> ring
                have hlam_ne : lami ≠ 0 := fun hz => U_ne_zero_at_twenty_one alg_c hl i (by rw [hU_eq, hz, zero_smul])
                exact ⟨lami, hlam_ne, hU_eq⟩
              obtain ⟨lam_a, hlama_ne, hUa⟩ := hU_ab i_a hia_sh
              obtain ⟨lam_b, hlamb_ne, hUb⟩ := hU_ab i_b hib_sh
              let γ₀a := alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i_a
              let γ₀b := alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i_b
              let γ₁a := alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i_a
              let γ₁b := alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i_b
              have hγ₀a : γ₀a ≠ 0 := hia_sh.2.1
              have hγ₁a : γ₁a ≠ 0 := hia_sh.2.2
              by_cases hdet : γ₀a * γ₁b - γ₀b * γ₁a = 0
              · -- `γ₀, γ₁` proportional on `{i_a, i_b}`: annihilate `W' i_b` on BOTH `ξ₀, ξ₁` → `p' ≤ 7`!
                let κ := γ₀b * γ₀a⁻¹
                let U' : I → Matrix (Fin 3) (Fin 3) K := fun i =>
                  if i = i_a then vecMulVec sx₀ su₀ else alg_c.U i
                let V' : I → Matrix (Fin 3) (Fin 3) K := fun i =>
                  if i = i_a then lam_a • alg_c.V i_a + (κ * lam_b) • alg_c.V i_b else alg_c.V i
                let W' : I → Matrix (Fin 3) (Fin 3) K := fun i =>
                  if i = i_a then alg_c.W i_a else if i = i_b then alg_c.W i_b - κ • alg_c.W i_a else alg_c.W i
                have hex' : Coefficients.IsExact ⟨U', V', W'⟩ := fun A B => by
                  rw [alg_c.exact_formula A B]; change (∑ i : I, _) = ∑ i : I, _
                  have hs₁ : ∀ (f : I → Matrix (Fin 3) (Fin 3) K), (∑ i : I, f i) =
                      f i_a + f i_b + ∑ i ∈ (Finset.univ.erase i_b).erase i_a, f i := fun f => by
                    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i_b),
                      ← Finset.add_sum_erase (Finset.univ.erase i_b) f (Finset.mem_erase.mpr ⟨hne_ab, Finset.mem_univ i_a⟩)]
                    abel
                  rw [hs₁ (fun i => (trace (alg_c.U i * A) * trace (alg_c.V i * B)) • alg_c.W i),
                    hs₁ (fun i => (trace (U' i * A) * trace (V' i * B)) • W' i)]
                  congr 1
                  · simp only [U', V', W', ↓reduceIte, hne_ab.symm]
                    rw [hUa, hUb, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
                      Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
                    ext r j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
                    ring





                  · refine Finset.sum_congr rfl fun i hi => ?_
                    have h1 : i ≠ i_a := (Finset.mem_erase.mp hi).1
                    have h2 : i ≠ i_b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                    simp [U', V', W', h1, h2]
                let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := ⟨⟨U', V', W'⟩, hex'⟩
                have hsup' : alg'.toCoefficients.supportedTests G = alg_c.toCoefficients.supportedTests G := by
                  ext C; simp only [Coefficients.mem_supportedTests]
                  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
                  · have ha : i ≠ i_a := fun heq => hi (heq ▸ hia_G)
                    have hb : i ≠ i_b := fun heq => hi (heq ▸ hib_G)
                    have h0 := h i hi; change trace (W' i * C) = 0 at h0
                    change trace (alg_c.W i * C) = 0; simpa only [W', ha, hb, ↓reduceIte] using h0
                  · have ha : i ≠ i_a := fun heq => hi (heq ▸ hia_G)
                    have hb : i ≠ i_b := fun heq => hi (heq ▸ hib_G)
                    change trace (W' i * C) = 0; simp only [W', ha, hb, ↓reduceIte]; exact h i hi
                have hGF' : ∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F := fun i hi => by
                  by_cases ha : i = i_a
                  · subst i; change (U' i_a).transpose ∈ matricesInto (S := Fin 3) F
                    simp only [U', ↓reduceIte]
                    exact ⟨fun s => ⟨su₀ s • sx₀, Submodule.smul_mem F (su₀ s) hsx0F⟩, by ext s j; exact mul_comm _ _⟩
                  · simpa [alg', U', ha] using hGF_c i hi
                have hvis_sub : alg'.visibleTestLabels G ⊆ alg_c.visibleTestLabels G \ {i_b} := fun i hi => by
                  rcases hi with ⟨C, hC, hneC⟩; rw [hsup'] at hC
                  have hne_b : i ≠ i_b := fun hb => by
                    subst i; apply hneC; change trace (W' i_b * C) = 0
                    simp only [W', hne_ab.symm, ↓reduceIte]
                    rw [hsT_span_c] at hC
                    clear hneC
                    induction hC using Submodule.span_induction with
                    | mem x hx =>
                      rcases hx with rfl | hx1
                      · rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul]
                        change γ₀b - κ * γ₀a = 0
                        dsimp only [κ]; rw [mul_assoc, inv_mul_cancel₀ hγ₀a, mul_one, sub_self]
                      · rw [Set.mem_singleton_iff.mp hx1, Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul]
                        change γ₁b - κ * γ₁a = 0
                        dsimp only [κ]; apply (mul_eq_zero.mp (show γ₀a * (γ₁b - γ₀b * γ₀a⁻¹ * γ₁a) = 0 by
                          rw [mul_sub, ← mul_assoc, mul_left_comm γ₀a γ₀b, mul_inv_cancel₀ hγ₀a, mul_one]; exact hdet)).resolve_left hγ₀a
                    | zero => simp
                    | add x y _ _ ihx ihy => rw [Matrix.mul_add, trace_add, ihx, ihy, add_zero]
                    | smul c x _ ihx => rw [Matrix.mul_smul, trace_smul, ihx, smul_zero]
                  refine ⟨hvG_c.symm ▸ (by
                    by_cases ha : i = i_a
                    · exact ha ▸ hia_G
                    · by_contra hiG
                      have hW : W' i = alg_c.W i := by simp [W', ha, hne_b]
                      exact hneC (by change trace (W' i * C) = 0; rw [hW]; exact (Coefficients.mem_supportedTests _ _ _).mp hC i hiG)), hne_b⟩
                have hle7 : (alg'.visibleTestLabels G).ncard ≤ 7 := by
                  have hnc := Set.ncard_le_ncard hvis_sub (Set.toFinite _)
                  rw [Set.ncard_sdiff_singleton_of_mem (hvG_c.symm ▸ hib_G), hvG_c, hG8] at hnc; omega
                exact eight_plane_p_le_seven_excluded alg' hl F hF G hG8 hGF' hle7
              · -- `γ₀a * γ₁b - γ₀b * γ₁a ≠ 0`: transform `(2, 4, 2)` into `(3, 5, 0)` cleanly!
                let U' : I → Matrix (Fin 3) (Fin 3) K := fun i =>
                  if i = i_a ∨ i = i_b then vecMulVec sx₀ su₀ else alg_c.U i
                let Δ := γ₀a * γ₁b - γ₀b * γ₁a
                let W'a := (γ₁b * Δ⁻¹) • alg_c.W i_a + (-(γ₁a * Δ⁻¹)) • alg_c.W i_b
                let W'b := (-(γ₀b * Δ⁻¹)) • alg_c.W i_a + (γ₀a * Δ⁻¹) • alg_c.W i_b
                let V'a := (γ₀a * lam_a) • alg_c.V i_a + (γ₀b * lam_b) • alg_c.V i_b
                let V'b := (γ₁a * lam_a) • alg_c.V i_a + (γ₁b * lam_b) • alg_c.V i_b
                let V' : I → Matrix (Fin 3) (Fin 3) K := fun i =>
                  if i = i_a then V'a else if i = i_b then V'b else alg_c.V i
                let W' : I → Matrix (Fin 3) (Fin 3) K := fun i =>
                  if i = i_a then W'a else if i = i_b then W'b else alg_c.W i
                have hex' : Coefficients.IsExact ⟨U', V', W'⟩ := fun A B => by
                  rw [alg_c.exact_formula A B]; change (∑ i : I, _) = ∑ i : I, _
                  have hs₁ : ∀ (f : I → Matrix (Fin 3) (Fin 3) K), (∑ i : I, f i) =
                      f i_a + f i_b + ∑ i ∈ (Finset.univ.erase i_b).erase i_a, f i := fun f => by
                    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i_b),
                      ← Finset.add_sum_erase (Finset.univ.erase i_b) f (Finset.mem_erase.mpr ⟨hne_ab, Finset.mem_univ i_a⟩)]
                    abel
                  rw [hs₁ (fun i => (trace (alg_c.U i * A) * trace (alg_c.V i * B)) • alg_c.W i),
                    hs₁ (fun i => (trace (U' i * A) * trace (V' i * B)) • W' i)]
                  congr 1
                  · simp only [U', V', W', ↓reduceIte, true_or, or_true, hne_ab.symm]
                    rw [hUa, hUb, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
                    simp only [V'a, V'b, W'a, W'b, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
                    -- Factor `alg_c.W i_a` and `alg_c.W i_b`:
                    have ha_eq : (trace (vecMulVec sx₀ su₀ * A) * (γ₀a * lam_a * trace (alg_c.V i_a * B) + γ₀b * lam_b * trace (alg_c.V i_b * B))) * (γ₁b * Δ⁻¹) +
                        (trace (vecMulVec sx₀ su₀ * A) * (γ₁a * lam_a * trace (alg_c.V i_a * B) + γ₁b * lam_b * trace (alg_c.V i_b * B))) * (-(γ₀b * Δ⁻¹)) =
                        lam_a * trace (vecMulVec sx₀ su₀ * A) * trace (alg_c.V i_a * B) := by
                      have : (γ₀a * γ₁b - γ₀b * γ₁a) * Δ⁻¹ = 1 := mul_inv_cancel₀ hdet
                      linear_combination (lam_a * trace (vecMulVec sx₀ su₀ * A) * trace (alg_c.V i_a * B)) * this
                    have hb_eq : (trace (vecMulVec sx₀ su₀ * A) * (γ₀a * lam_a * trace (alg_c.V i_a * B) + γ₀b * lam_b * trace (alg_c.V i_b * B))) * (-(γ₁a * Δ⁻¹)) +
                        (trace (vecMulVec sx₀ su₀ * A) * (γ₁a * lam_a * trace (alg_c.V i_a * B) + γ₁b * lam_b * trace (alg_c.V i_b * B))) * (γ₀a * Δ⁻¹) =
                        lam_b * trace (vecMulVec sx₀ su₀ * A) * trace (alg_c.V i_b * B) := by
                      have : (γ₀a * γ₁b - γ₀b * γ₁a) * Δ⁻¹ = 1 := mul_inv_cancel₀ hdet
                      linear_combination (lam_b * trace (vecMulVec sx₀ su₀ * A) * trace (alg_c.V i_b * B)) * this
                    simp only [smul_add, add_smul, smul_smul]
                    rw [show ∀ (c₁ c₂ d₁ d₂ : K) (X Y : Matrix (Fin 3) (Fin 3) K),
                        (c₁ • X + c₂ • Y) + (d₁ • X + d₂ • Y) = (c₁ + d₁) • X + (c₂ + d₂) • Y from fun _ _ _ _ _ _ => by rw [add_smul, add_smul]; abel,
                      ha_eq, hb_eq]
                  · refine Finset.sum_congr rfl fun i hi => ?_
                    have h1 : i ≠ i_a := (Finset.mem_erase.mp hi).1
                    have h2 : i ≠ i_b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                    simp [U', V', W', h1, h2]
                let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := ⟨⟨U', V', W'⟩, hex'⟩
                have hsup' : alg'.toCoefficients.supportedTests G = alg_c.toCoefficients.supportedTests G := by
                  ext C; simp only [Coefficients.mem_supportedTests]
                  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
                  · have ha : i ≠ i_a := fun heq => hi (heq ▸ hia_G)
                    have hb : i ≠ i_b := fun heq => hi (heq ▸ hib_G)
                    have h0 := h i hi; change trace (W' i * C) = 0 at h0
                    change trace (alg_c.W i * C) = 0; simpa only [W', ha, hb, ↓reduceIte] using h0
                  · have ha : i ≠ i_a := fun heq => hi (heq ▸ hia_G)
                    have hb : i ≠ i_b := fun heq => hi (heq ▸ hib_G)
                    change trace (W' i * C) = 0; simp only [W', ha, hb, ↓reduceIte]; exact h i hi
                have hGF' : ∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F := fun i hi => by
                  by_cases hab : i = i_a ∨ i = i_b
                  · change (U' i).transpose ∈ matricesInto (S := Fin 3) F
                    simp only [U', hab, ↓reduceIte]
                    exact ⟨fun s => ⟨su₀ s • sx₀, Submodule.smul_mem F (su₀ s) hsx0F⟩, by ext s j; exact mul_comm _ _⟩
                  · simpa [alg', U', hab] using hGF_c i hi
                have hW'a0 : alg'.toCoefficients.gamma (vecMulVec sx₀ sf₀) i_a = 1 := by
                  change trace (W' i_a * vecMulVec sx₀ sf₀) = 1
                  simp only [W', ↓reduceIte, W'a, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
                  change (γ₁b * Δ⁻¹) * γ₀a + (-(γ₁a * Δ⁻¹)) * γ₀b = 1
                  have hΔ : (γ₀a * γ₁b - γ₀b * γ₁a) * Δ⁻¹ = 1 := mul_inv_cancel₀ hdet
                  linear_combination hΔ
                have hW'a1 : alg'.toCoefficients.gamma (vecMulVec sx₁ sf₁) i_a = 0 := by
                  change trace (W' i_a * vecMulVec sx₁ sf₁) = 0
                  simp only [W', ↓reduceIte, W'a, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
                  change (γ₁b * Δ⁻¹) * γ₁a + (-(γ₁a * Δ⁻¹)) * γ₁b = 0; ring
                have hW'b0 : alg'.toCoefficients.gamma (vecMulVec sx₀ sf₀) i_b = 0 := by
                  change trace (W' i_b * vecMulVec sx₀ sf₀) = 0
                  simp only [W', hne_ab.symm, ↓reduceIte, W'b, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
                  change (-(γ₀b * Δ⁻¹)) * γ₀a + (γ₀a * Δ⁻¹) * γ₀b = 0; ring
                have hW'b1 : alg'.toCoefficients.gamma (vecMulVec sx₁ sf₁) i_b = 1 := by
                  change trace (W' i_b * vecMulVec sx₁ sf₁) = 1
                  simp only [W', hne_ab.symm, ↓reduceIte, W'b, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
                  change (-(γ₀b * Δ⁻¹)) * γ₁a + (γ₀a * Δ⁻¹) * γ₁b = 1
                  have hΔ : (γ₀a * γ₁b - γ₀b * γ₁a) * Δ⁻¹ = 1 := mul_inv_cancel₀ hdet
                  linear_combination hΔ
                have hvG' : alg'.visibleTestLabels G = G := by
                  refine Set.eq_of_subset_of_ncard_le (alg'.visibleTestLabels_subset G) ?_
                  have hsub_G : G ⊆ alg'.visibleTestLabels G := fun i hiG => by
                    by_cases ha : i = i_a
                    · exact ⟨vecMulVec sx₀ sf₀, hsup'.symm ▸ hsξ0_c, ha ▸ by rw [hW'a0]; exact one_ne_zero⟩
                    · by_cases hb : i = i_b
                      · exact ⟨vecMulVec sx₁ sf₁, hsup'.symm ▸ hsξ1_c, hb ▸ by rw [hW'b1]; exact one_ne_zero⟩
                      · obtain ⟨C, hC, hneC⟩ := hvG_c.symm ▸ hiG
                        refine ⟨C, hsup'.symm ▸ hC, ?_⟩
                        change trace (W' i * C) ≠ 0; simp only [W', ha, hb, ↓reduceIte]; exact hneC
                  exact Set.ncard_le_ncard hsub_G (Set.toFinite _)
                have hshared : shared alg' = ∅ := by
                  apply Set.eq_empty_of_forall_notMem
                  rintro i ⟨hi, hn0, hn1⟩
                  by_cases ha : i = i_a
                  · exact hn1 (by rw [ha, hW'a1])
                  by_cases hb : i = i_b
                  · exact hn0 (by rw [hb, hW'b0])
                  have hw : alg'.W i = alg_c.W i := by
                    change W' i = _
                    simp [W', ha, hb]
                  have him : i ∈ I_sh := by
                    refine ⟨hi, ?_, ?_⟩
                    · intro hz
                      apply hn0
                      change trace (alg'.W i * vecMulVec sx₀ sf₀) = 0
                      rw [hw]; exact hz
                    · intro hz
                      apply hn1
                      change trace (alg'.W i * vecMulVec sx₁ sf₁) = 0
                      rw [hw]; exact hz
                  rw [hIsh_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at him
                  exact him.elim ha hb
                have hpos : 0 < n := by
                  change I_sh.ncard = n at hcount
                  omega
                exact ih 0 hpos alg' (by rw [hshared]; simp) hGF' hvG'
                  (hsup'.symm ▸ hsξ0_c) (hsup'.symm ▸ hsξ1_c) (hsup'.trans hsT_span_c)

                  (fun i hnz => by
                    by_cases hab : i.1 = i_a ∨ i.1 = i_b
                    · exfalso; apply hnz; change sx'₁ ᵥ* U' i.1 = 0
                      simp only [U', hab, ↓reduceIte, vecMul_vecMulVec_w7, hs10, zero_smul]
                    · have hi' : alg_c.U i.1 = alg'.U i.1 := by simp [alg', U', hab]
                      have hne_a : i.1 ≠ i_a := fun h => hab (Or.inl h)
                      have hne_b : i.1 ≠ i_b := fun h => hab (Or.inr h)
                      have hg' : alg'.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 = alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 := by
                        change trace (W' i.1 * vecMulVec sx₀ sf₀) = _; simp [W', hne_a, hne_b]; rfl
                      rw [hg']; exact h1k0 i (by rwa [hi']))
                  (fun i h1_0 => by
                    by_cases ha : i.1 = i_a
                    · change sx'₁ ᵥ* U' i.1 = 0; simp only [U', ha, true_or, ↓reduceIte, vecMul_vecMulVec_w7, hs10, zero_smul]
                    · by_cases hb : i.1 = i_b
                      · exfalso; rw [hb, hW'b1] at h1_0; exact one_ne_zero h1_0
                      · have hu' : alg'.U i.1 = alg_c.U i.1 := by simp [alg', U', ha, hb]
                        have hg' : alg'.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1 = alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1 := by
                          change trace (W' i.1 * vecMulVec sx₁ sf₁) = _; simp [W', ha, hb]; rfl
                        rw [hu']; exact h10k i (hg' ▸ h1_0))
                  (fun i h0_ne h1_ne => by
                    by_cases ha : i.1 = i_a
                    · exfalso; exact h1_ne (ha ▸ hW'a1)
                    · by_cases hb : i.1 = i_b
                      · exfalso; exact h0_ne (hb ▸ hW'b0)
                      · have hu' : alg'.U i.1 = alg_c.U i.1 := by simp [alg', U', ha, hb]
                        have hg0' : alg'.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 = alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 := by
                          change trace (W' i.1 * vecMulVec sx₀ sf₀) = _; simp [W', ha, hb]; rfl
                        have hg1' : alg'.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1 = alg_c.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1 := by
                          change trace (W' i.1 * vecMulVec sx₁ sf₁) = _; simp [W', ha, hb]; rfl
                        rw [hu']; exact hsh_u0 i (hg0' ▸ h0_ne) (hg1' ▸ h1_ne))
                  (fun i h0_0 => by
                    by_cases ha : i.1 = i_a
                    · exfalso; rw [ha, hW'a0] at h0_0; exact one_ne_zero h0_0
                    · by_cases hb : i.1 = i_b
                      · change sx'₀ ᵥ* U' i.1 ∈ Submodule.span K {su₀}
                        simp only [U', hb, or_true, ↓reduceIte, vecMul_vecMulVec_w7, hs00, one_smul]
                        exact Submodule.subset_span rfl
                      · have hu' : alg'.U i.1 = alg_c.U i.1 := by simp [alg', U', ha, hb]
                        have hg0' : alg'.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 = alg_c.toCoefficients.gamma (vecMulVec sx₀ sf₀) i.1 := by
                          change trace (W' i.1 * vecMulVec sx₀ sf₀) = _; simp [W', ha, hb]; rfl
                        rw [hu']; exact hg0_u0 i (hg0' ▸ h0_0))
            · -- `(3, 4, 1)`: `I_sh.ncard = 1, I₀.ncard = 3, I₁.ncard = 4`:
              let d_c := buildEightPlaneRegularExtData alg_c hl F hF G hG8 hGF_c
              have hsT_sub : Submodule.span K ({vecMulVec sx₀ sf₀, vecMulVec sx₁ sf₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
                  alg_c.toCoefficients.supportedTests G := hsT_span_c.ge
              let Cnorm := extNormMatrix d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ hsT_sub
              have hprops := extNormMatrix_props d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁
                hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsT_sub
              let ePair := extNormPairEquiv d_c sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ hsz₀_ne hsz₁_ne
                hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsT_sub
              let row0 : d_c.S →ₗ[K] (Fin 3 → K) :=
                { toFun := fun s => sx'₀ ᵥ* (Cnorm s).1
                  map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
                  map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
              let row1 : d_c.S →ₗ[K] (Fin 3 → K) :=
                { toFun := fun s => sx'₁ ᵥ* (Cnorm s).1
                  map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
                  map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
              let D₁_sub : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K (alg_c.V '' I₁)
              have hD1_le4 : finrank K D₁_sub ≤ 4 := by
                refine (finrank_span_le_card (R := K) (alg_c.V '' I₁)).trans ?_
                rw [← Set.ncard_eq_toFinset_card']
                exact ((Set.ncard_image_le (Set.toFinite _)).trans hn1_4.le)
              have hrow1_all : ∀ (g : d_c.G_idx) (τ : d_c.K_g g) (w : Fin 3 → K),
                  vecMulVec w (row1 τ.1) ∈ d_c.B_g g ⊔ D₁_sub := fun g τ w => by
                refine ext_row_slice_inclusion_w7 d_c g τ (Cnorm τ.1) (hprops.1 τ.1) sx'₁ ⊤ D₁_sub ?_ w Submodule.mem_top
                intro i hiG _ _
                rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                · obtain ⟨u, hu⟩ := (hI₀_pure i hi0).1
                  exact Or.inl (by rw [← show vecMulVec sx₀ u = alg_c.U i from hu, vecMul_vecMulVec_w7, hs10, zero_smul, zero_dotProduct])
                · exact Or.inr (Submodule.subset_span ⟨i, hi1, rfl⟩)
                · obtain ⟨u, hu⟩ := hIsh_pure i hish
                  exact Or.inl (by rw [← show vecMulVec sx₀ u = alg_c.U i from hu, vecMul_vecMulVec_w7, hs10, zero_smul, zero_dotProduct])
              have hrow1_le1 : ∀ g : d_c.G_idx, finrank K ((d_c.K_g g).map row1) ≤ 1 := fun g =>
                ext_row_proj_dim_le_one (d_c.K_g g) row1 sz₁ sf₁ hsf11 (fun y => hprops.2.2.1 y.1)
                  (d_c.B_g g) D₁_sub (d_c.r g) 1 (by rw [(d_c.hr_def g).symm]) hD1_le4
                  hD1_le_span (hrow1_all g) (by have := d_c.hr_le3 g; omega)
              -- Show `∀ g : d_c.G_idx, d_c.r g ≤ 2` using `W_0 := coordinateHyperplane su₀` + `I₀`:
              have hr_le2 : ∀ g : d_c.G_idx, d_c.r g ≤ 2 := fun g => by
                by_contra hgt2
                have hr3 : d_c.r g = 3 := by have := d_c.hr_le3 g; omega
                by_cases hd2 : finrank K (d_c.K_g g) = 2
                · exact ext_full_group_d2_impossible hl hF hG8 hGF_c d_c sx₀ sx₁ sf₀ sf₁ sz₀ sz₁
                    hsx0F hsx1F hsF_span hsf00 hsf01 hsf10 hsf11 hsξ0_c hsξ1_c g hr3 hd2
                · have hdim_le3 : finrank K (d_c.K_g g) ≤ 3 := by
                    have hinj : Function.Injective (fun y : d_c.K_g g => (row0 y.1, row1 y.1)) := fun y₁ y₂ heq =>
                      Subtype.ext (hprops.2.2.2 (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
                    let ψ : d_c.K_g g →ₗ[K] ((d_c.K_g g).map row0 × (d_c.K_g g).map row1) :=
                      { toFun := fun y => (⟨row0 y.1, ⟨y.1, y.2, rfl⟩⟩, ⟨row1 y.1, ⟨y.1, y.2, rfl⟩⟩)
                        map_add' := fun _ _ => by ext <;> simp [map_add]
                        map_smul' := fun _ _ => by ext <;> simp [map_smul] }
                    have hψ_inj : Function.Injective ψ := fun _ _ h => hinj
                      (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h)))
                    have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
                    rw [Module.finrank_prod] at h1
                    have hrow0_le2 : finrank K ((d_c.K_g g).map row0) ≤ 2 := by
                      have hm : (d_c.K_g g).map row0 ≤ coordinateHyperplane sz₀ := by
                        rintro _ ⟨τ, _, rfl⟩; exact hprops.2.1 τ
                      have hh := finrank_coordinateHyperplane_add_one sz₀ hsz₀_ne; rw [Fintype.card_fin] at hh
                      have hf := Submodule.finrank_mono hm; omega
                    have := hrow1_le1 g; omega
                  by_cases hd3 : finrank K (d_c.K_g g) = 3
                  · -- `finrank (K_g g) = 3` forces `row0 = coordinateHyperplane sz₀`, so `W_0 ⊗ ⊤ = B_g g ⊔ D₀_sub`!
                    have hrow0_eq2 : finrank K ((d_c.K_g g).map row0) = 2 := by
                      have hinj : Function.Injective (fun y : d_c.K_g g => (row0 y.1, row1 y.1)) := fun y₁ y₂ heq =>
                        Subtype.ext (hprops.2.2.2 (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
                      let ψ : d_c.K_g g →ₗ[K] ((d_c.K_g g).map row0 × (d_c.K_g g).map row1) :=
                        { toFun := fun y => (⟨row0 y.1, ⟨y.1, y.2, rfl⟩⟩, ⟨row1 y.1, ⟨y.1, y.2, rfl⟩⟩)
                          map_add' := fun _ _ => by ext <;> simp [map_add]
                          map_smul' := fun _ _ => by ext <;> simp [map_smul] }
                      have hψ_inj : Function.Injective ψ := fun _ _ h => hinj
                        (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h)))
                      have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
                      rw [Module.finrank_prod] at h1
                      have hm : (d_c.K_g g).map row0 ≤ coordinateHyperplane sz₀ := by
                        rintro _ ⟨τ, _, rfl⟩; exact hprops.2.1 τ
                      have hh := finrank_coordinateHyperplane_add_one sz₀ hsz₀_ne; rw [Fintype.card_fin] at hh
                      have hf := Submodule.finrank_mono hm; have := hrow1_le1 g; omega
                    let W_0 : Submodule K (Fin 3 → K) := coordinateHyperplane su₀
                    have hW0_dim2 : finrank K W_0 = 2 := by
                      have hh := finrank_coordinateHyperplane_add_one su₀ hsu0_ne; rw [Fintype.card_fin] at hh; change finrank K (coordinateHyperplane su₀) = 2; omega
                    let D₀_sub : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K (alg_c.V '' I₀)
                    have hD0_le3 : finrank K D₀_sub ≤ 3 := by
                      refine (finrank_span_le_card (R := K) (alg_c.V '' I₀)).trans ?_
                      rw [← Set.ncard_eq_toFinset_card']
                      exact ((Set.ncard_image_le (Set.toFinite _)).trans hn0_3.le)
                    have hW0_sf0 : ∀ w ∈ W_0, vecMulVec w sf₀ ∈ D₀_sub := fun w hw => by
                      have hex := alg_c.rotate.rotate.exact_formula (vecMulVec sx₀ sf₀) (vecMulVec w sx'₀)
                      have hlhs : vecMulVec w sx'₀ * vecMulVec sx₀ sf₀ = vecMulVec w sf₀ := by
                        rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, hs00, one_smul]
                      rw [hlhs] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
                      change (trace (alg_c.W i * vecMulVec sx₀ sf₀) * trace (alg_c.U i * vecMulVec w sx'₀)) • alg_c.V i ∈ D₀_sub
                      by_cases hiG : i ∈ G
                      · rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi0, rfl⟩)
                        · rw [show trace (alg_c.W i * vecMulVec sx₀ sf₀) = 0 from hi1.2, zero_mul, zero_smul]; exact Submodule.zero_mem _
                        · obtain ⟨lami, hlam⟩ := Submodule.mem_span_singleton.mp (hsh_u0 ⟨i, hiG⟩ hish.2.1 hish.2.2)
                          have h0 : trace (alg_c.U i * vecMulVec w sx'₀) = 0 := by
                            rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, ← hlam, smul_dotProduct, smul_eq_mul,
                              show su₀ ⬝ᵥ w = 0 from hw, mul_zero]
                          rw [h0, mul_zero, zero_smul]; exact Submodule.zero_mem _
                      · rw [show trace (alg_c.W i * vecMulVec sx₀ sf₀) = 0 from (Coefficients.mem_supportedTests _ _ _).mp hsξ0_c i hiG, zero_mul, zero_smul]
                        exact Submodule.zero_mem _
                    have hW0_row0 : ∀ (τ : d_c.K_g g) (w : Fin 3 → K), w ∈ W_0 → vecMulVec w (row0 τ.1) ∈ d_c.B_g g ⊔ D₀_sub := fun τ w hw => by
                      refine ext_row_slice_inclusion_w7 d_c g τ (Cnorm τ.1) (hprops.1 τ.1) sx'₀ W_0 D₀_sub ?_ w hw
                      intro i hiG w' hw'
                      rcases (hG_part ▸ hiG : i ∈ I₀ ∪ I₁ ∪ I_sh) with (hi0 | hi1) | hish
                      · exact Or.inr (Submodule.subset_span ⟨i, hi0, rfl⟩)
                      · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hg0_u0 ⟨i, hiG⟩ hi1.2)
                        exact Or.inl (by rw [← ha, smul_dotProduct, show su₀ ⬝ᵥ w' = 0 from hw', smul_zero])
                      · obtain ⟨lami, hlam⟩ := Submodule.mem_span_singleton.mp (hsh_u0 ⟨i, hiG⟩ hish.2.1 hish.2.2)
                        exact Or.inl (by
                          rw [← hlam, smul_dotProduct,
                            show su₀ ⬝ᵥ w' = 0 from hw', smul_zero])
                    -- Span of `W_0 ⊗ ⊤` (`dim = 6`) ≤ `d_c.B_g g ⊔ D₀_sub` (`dim ≤ 6`) → equality, hence `d_c.B_g g` & `D₀_sub` cols ∈ `W_0`!
                    let M_W0 : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
                      Submodule.span K {M | ∃ w ∈ W_0, ∃ v : Fin 3 → K, M = vecMulVec w v}
                    have hMW0_le : M_W0 ≤ d_c.B_g g ⊔ D₀_sub := Submodule.span_le.mpr fun M ⟨w, hw, v, hM⟩ => by
                      subst hM
                      have hrow_top : Submodule.span K {sf₀} ⊔ (d_c.K_g g).map row0 = ⊤ := by
                        have hsub : (d_c.K_g g).map row0 = coordinateHyperplane sz₀ := Submodule.eq_of_le_of_finrank_eq
                          (by rintro _ ⟨τ, _, rfl⟩; exact hprops.2.1 τ) (by
                            have hh := finrank_coordinateHyperplane_add_one sz₀ hsz₀_ne; rw [Fintype.card_fin] at hh; omega)
                        rw [hsub, eq_top_iff]; intro u _
                        have hv_eq : u = (u ⬝ᵥ sz₀) • sf₀ + (u - (u ⬝ᵥ sz₀) • sf₀) := by simp
                        rw [hv_eq]; refine Submodule.add_mem _
                          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
                          (Submodule.mem_sup_right ?_)
                        change sz₀ ⬝ᵥ (u - (u ⬝ᵥ sz₀) • sf₀) = 0
                        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm sz₀ sf₀, hsf00, mul_one, dotProduct_comm, sub_self]
                      have hv_mem : v ∈ Submodule.span K {sf₀} ⊔ (d_c.K_g g).map row0 := hrow_top ▸ Submodule.mem_top
                      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv_mem
                      rw [show vecMulVec w (v₁ + v₂) = vecMulVec w v₁ + vecMulVec w v₂ from by ext a b; simp [vecMulVec, mul_add]]
                      refine Submodule.add_mem _ ?_ ?_
                      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₁
                        rw [← hc, show vecMulVec w (c • sf₀) = c • vecMulVec w sf₀ from by ext a b; simp [vecMulVec, mul_comm, mul_left_comm]]
                        exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (hW0_sf0 w hw))
                      · obtain ⟨τ, hτ, rfl⟩ := hv₂
                        exact hW0_row0 ⟨τ, hτ⟩ w hw
                    have hMW0_ge6 : 6 ≤ finrank K M_W0 := by
                      let Y := matricesInto (S := Fin 3) W_0
                      have hmem (M : Y) : M.1.transpose ∈ M_W0 := by
                        have he : M.1.transpose = ∑ c : Fin 3, vecMulVec (M.1 c) (Pi.single c (1 : K)) := by
                          ext r j
                          simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
                        rw [he]
                        refine Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨M.1 c, ?_, Pi.single c 1, rfl⟩
                        apply (mem_matricesInto _ M.1).mp M.2
                        refine ⟨Pi.single c 1, ?_⟩
                        ext j
                        simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
                      let T : Y →ₗ[K] M_W0 :=
                        { toFun := fun M => ⟨M.1.transpose, hmem M⟩
                          map_add' := fun A B => by
                            apply Subtype.ext
                            change (A.1 + B.1).transpose = A.1.transpose + B.1.transpose
                            rw [Matrix.transpose_add]
                          map_smul' := fun c A => by
                            apply Subtype.ext
                            change (c • A.1).transpose = c • A.1.transpose
                            rw [Matrix.transpose_smul] }
                      have hinj : Function.Injective T := by
                        intro A B he
                        have ht : A.1.transpose = B.1.transpose := congrArg Subtype.val he
                        apply Subtype.ext
                        simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose ht
                      have hm := LinearMap.finrank_le_finrank_of_injective hinj
                      have hY : finrank K Y = 6 := by
                        change finrank K (matricesInto (S := Fin 3) W_0) = 6
                        rw [finrank_matricesInto, Fintype.card_fin, hW0_dim2]
                      rwa [hY] at hm





















                    have hsum_le6 := Submodule.finrank_sup_add_finrank_inf_eq (d_c.B_g g) D₀_sub
                    rw [← d_c.hr_def g, hr3] at hsum_le6
                    have hle_top := Submodule.finrank_mono hMW0_le
                    have heq_sup : M_W0 = d_c.B_g g ⊔ D₀_sub := Submodule.eq_of_le_of_finrank_eq hMW0_le (by omega)
                    have hMW0_orth : ∀ M ∈ M_W0, M.transpose ∈ matricesInto (S := Fin 3) W_0 := fun M hM => by
                      induction hM using Submodule.span_induction with
                      | mem _ hx =>
                        rcases hx with ⟨w, hw, v, rfl⟩
                        exact ⟨fun s => ⟨v s • w, W_0.smul_mem _ hw⟩, by ext s j; exact mul_comm _ _⟩
                      | zero => simp [Submodule.zero_mem]
                      | add a b _ _ ha hb => rw [Matrix.transpose_add]; exact Submodule.add_mem _ ha hb
                      | smul c a _ ha => rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ _ ha
                    -- `d_c.g_set g` (`6` labels in `Gᶜ`) ∪ `I₀` (`3` labels in `G`) gives `9` labels in `W_0` on `alg_c.rotate`!
                    have hcomb_9 : (d_c.g_set g ∪ I₀).ncard = 9 := by
                      have hdisj_g0 : Disjoint (d_c.g_set g) I₀ := Set.disjoint_left.mpr fun i hg hi0 => by
                        rw [d_c.hg_def g] at hg
                        obtain ⟨hj, _⟩ := hg
                        exact hj hi0.1
                      have hg6 : (d_c.g_set g).ncard = 6 := by rw [d_c.hg_size g, hr3, hd3]
                      rw [Set.ncard_union_eq hdisj_g0 (Set.toFinite _) (Set.toFinite _), hg6, hn0_3]
                    have hsub_W0 : d_c.g_set g ∪ I₀ ⊆ {i : I | (alg_c.rotate.U i).transpose ∈ matricesInto (S := Fin 3) W_0} := by
                      rintro i (hg | hi0)
                      · have hBi : alg_c.V i ∈ d_c.B_g g := by
                          rw [d_c.hg_def g] at hg
                          obtain ⟨hj, hα⟩ := hg
                          rw [d_c.hBg_def g]
                          exact Submodule.subset_span ⟨⟨⟨i, hj⟩, hα⟩, rfl⟩
                        exact hMW0_orth _ (by rw [heq_sup]; exact Submodule.mem_sup_left hBi)
                      · have hDi : alg_c.V i ∈ D₀_sub := Submodule.subset_span ⟨i, hi0, rfl⟩
                        exact hMW0_orth _ (by rw [heq_sup]; exact Submodule.mem_sup_right hDi)
                    have hle8 := (Set.ncard_le_ncard hsub_W0 (Set.toFinite _)).trans
                      (plane_card_le_eight_unconditional alg_c.rotate hl W_0 hW0_dim2)
                    omega
                  · -- `finrank (K_g g) ≤ 1`: `J \ g_set g` puts `≥ 9` labels in `coordinateHyperplane (d_c.dirs g)`!
                    let J_out : Set I := Gᶜ \ d_c.g_set g
                    have hg_sub : d_c.g_set g ⊆ Gᶜ := fun i hi => by rw [d_c.hg_def g] at hi; exact hi.1
                    have hGc13 : (Gᶜ : Set I).ncard = 13 := by
                      have hs := Set.ncard_add_ncard_compl G; rw [hG8, Nat.card_eq_fintype_card, hl] at hs; omega
                    have hg_le4 : (d_c.g_set g).ncard ≤ 4 := by rw [d_c.hg_size g, hr3]; omega
                    have hJ9 : 9 ≤ J_out.ncard := by rw [Set.ncard_sdiff hg_sub, hGc13]; omega
                    have hdir_ne : d_c.dirs g ≠ 0 := by
                      obtain ⟨j₀, hj₀⟩ := d_c.hdirs_nonempty g; intro hz; have := d_c.hy₀ j₀.1 j₀.2; rw [hj₀, hz, zero_dotProduct] at this; exact one_ne_zero this.symm
                    let F' : Submodule K (Fin 3 → K) := coordinateHyperplane (d_c.dirs g)
                    have hF'2 : finrank K F' = 2 := by
                      have hh := finrank_coordinateHyperplane_add_one (d_c.dirs g) hdir_ne; rw [Fintype.card_fin] at hh; change finrank K (coordinateHyperplane (d_c.dirs g)) = 2; omega
                    have hJ_in : J_out ⊆ {j : I | (alg_c.rotate.U j).transpose ∈ matricesInto (S := Fin 3) F'} := fun j hj =>
                      d_c.hRg3_orth g hr3 j hj.1 (fun heq => hj.2 (d_c.hg_def g ▸ ⟨hj.1, heq⟩))
                    have hle8 := (Set.ncard_le_ncard hJ_in (Set.toFinite _)).trans
                      (plane_card_le_eight_unconditional alg_c.rotate hl F' hF'2)
                    omega
              -- With `∀ g, d_c.r g ≤ 2` and `∀ g, finrank ((d_c.K_g g).map row1) ≤ 1`, pick two independent `row1 τ₁, row1 τ₂`!
              have hsurj1 : (⊤ : Submodule K d_c.S).map row1 = coordinateHyperplane sz₁ := by
                refine le_antisymm ?_ ?_
                · rintro _ ⟨s, _, rfl⟩; exact hprops.2.2.1 s
                · intro v hv; obtain ⟨s, hs⟩ := ePair.surjective (0, ⟨v, hv⟩)
                  exact ⟨s, Submodule.mem_top, congrArg Subtype.val (congrArg Prod.snd hs)⟩
              have hdim_z1 : finrank K (coordinateHyperplane sz₁) = 2 := by
                have hh := finrank_coordinateHyperplane_add_one sz₁ hsz₁_ne; rw [Fintype.card_fin] at hh; omega
              obtain ⟨g₁, τ₁, hne1⟩ : ∃ (g₁ : d_c.G_idx) (τ₁ : d_c.K_g g₁), row1 τ₁.1 ≠ 0 := by
                by_contra! hall0
                have hbot : (⊤ : Submodule K d_c.S).map row1 = ⊥ := by
                  rw [eq_bot_iff]; rintro _ ⟨s, _, rfl⟩; rw [← d_c.hproj_sum s, map_sum]
                  exact Finset.sum_eq_zero fun g _ => hall0 g (d_c.proj g s)
                rw [← hsurj1, hbot, finrank_bot] at hdim_z1; omega
              obtain ⟨g₂, τ₂, hnot2⟩ : ∃ (g₂ : d_c.G_idx) (τ₂ : d_c.K_g g₂), row1 τ₂.1 ∉ Submodule.span K {row1 τ₁.1} := by
                by_contra! hall
                have hsub : (⊤ : Submodule K d_c.S).map row1 ≤ Submodule.span K {row1 τ₁.1} := by
                  rintro _ ⟨s, _, rfl⟩; rw [← d_c.hproj_sum s, map_sum]
                  exact Submodule.sum_mem _ fun g _ => hall g (d_c.proj g s)
                have hle1 : finrank K ((⊤ : Submodule K d_c.S).map row1) ≤ 1 := (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (R := K) _).trans (by simp))
                rw [hsurj1, hdim_z1] at hle1; omega
              have hne2 : row1 τ₂.1 ≠ 0 := fun hz => hnot2 (hz ▸ Submodule.zero_mem _)
              have hli12 : LinearIndependent K ![row1 τ₁.1, row1 τ₂.1] := by
                rw [linearIndependent_fin2]; refine ⟨hne2, fun a ha => hnot2 ?_⟩
                by_cases ha0 : a = 0
                · rw [ha0, zero_smul] at ha; exact False.elim (hne1 ha.symm)
                · have heq : row1 τ₂.1 = a⁻¹ • row1 τ₁.1 := by
                    change a • row1 τ₂.1 = row1 τ₁.1 at ha
                    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
                  rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
              -- For BOTH `k = 1, 2`, `matricesInto (span {sf₁, row1 τ_k}) = d_c.B_g g_k ⊔ D₁_sub` and `finrank D₁_sub = 4`!
              have hD1_in_plane : ∀ (g : d_c.G_idx) (τ : d_c.K_g g), row1 τ.1 ≠ 0 →
                  finrank K D₁_sub = 4 ∧ D₁_sub ≤ matricesInto (S := Fin 3) (Submodule.span K {sf₁, row1 τ.1}) := fun g τ hnz => by
                have hli_fτ : LinearIndependent K ![sf₁, row1 τ.1] := by
                  rw [linearIndependent_fin2]; refine ⟨hnz, fun a ha => ?_⟩
                  have hd := congrArg (fun v => v ⬝ᵥ sz₁) ha
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_dotProduct, smul_eq_mul, hsf11,
                    show row1 τ.1 ⬝ᵥ sz₁ = 0 from by rw [dotProduct_comm]; exact hprops.2.2.1 τ.1, mul_zero] at hd
                  exact one_ne_zero hd.symm
                let W2 := matricesInto (S := Fin 3) (Submodule.span K {sf₁, row1 τ.1})
                have hW2_le : W2 ≤ d_c.B_g g ⊔ D₁_sub := fun M hM => by
                  have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
                    ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
                  rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
                  have hmr : M r ∈ Submodule.span K ({sf₁, row1 τ.1} : Set (Fin 3 → K)) := by
                    have hm := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩
                    have he : M.vecMulLinear (Pi.single r 1) = M r := by
                      ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
                    rwa [he] at hm
                  generalize M r = m_r at hmr ⊢
                  induction hmr using Submodule.span_induction with
                  | mem v hv =>
                    rcases hv with hvf | h2
                    · rw [hvf]; refine Submodule.mem_sup_right (hD1_le_span ?_)
                      rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
                      have heq : (vecMulVec (Pi.single r (1 : K)) sf₁).vecMulLinear q = (q r) • sf₁ := by
                        ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
                      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                    · rw [Set.mem_singleton_iff.mp h2]; exact hrow1_all g τ (Pi.single r 1)
                  | zero =>
                    have hz : vecMulVec (Pi.single r (1 : K)) (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
                    rw [hz]; exact Submodule.zero_mem _
                  | add u v _ _ ih1 ih2 =>
                    have : vecMulVec (Pi.single r (1 : K)) (u + v) = vecMulVec (Pi.single r (1 : K)) u + vecMulVec (Pi.single r (1 : K)) v := by ext a b; simp [vecMulVec, mul_add]
                    rw [this]; exact Submodule.add_mem _ ih1 ih2
                  | smul c v _ ih =>
                    have : vecMulVec (Pi.single r (1 : K)) (c • v) = c • vecMulVec (Pi.single r (1 : K)) v := by ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm]
                    rw [this]; exact Submodule.smul_mem _ _ ih
                have hdimW : finrank K W2 = 6 := by
                  rw [finrank_matricesInto, Fintype.card_fin, pair_set_eq_range_w7, finrank_span_eq_card hli_fτ]; decide
                have hm := Submodule.finrank_mono hW2_le
                have hs := Submodule.finrank_sup_add_finrank_inf_eq (d_c.B_g g) D₁_sub
                have hr2 := hr_le2 g; rw [← d_c.hr_def g] at hs
                have hD1_eq4 : finrank K D₁_sub = 4 := by omega
                have hW2_eq : W2 = d_c.B_g g ⊔ D₁_sub := Submodule.eq_of_le_of_finrank_eq hW2_le (by omega)
                exact ⟨hD1_eq4, fun M hM => hW2_eq.ge (Submodule.mem_sup_right hM)⟩
              obtain ⟨hD1_eq4, hsub1⟩ := hD1_in_plane g₁ τ₁ hne1
              obtain ⟨_, hsub2⟩ := hD1_in_plane g₂ τ₂ hne2
              have hD1_in_D1base : D₁_sub ≤ matricesInto (S := Fin 3) (Submodule.span K {sf₁}) := fun M hM => by
                rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
                have hm1 := (mem_matricesInto _ M).mp (hsub1 hM) ⟨q, rfl⟩
                have hm2 := (mem_matricesInto _ M).mp (hsub2 hM) ⟨q, rfl⟩
                obtain ⟨a₁, b₁, hab1⟩ := Submodule.mem_span_pair.mp hm1
                obtain ⟨a₂, b₂, hab2⟩ := Submodule.mem_span_pair.mp hm2
                have ha_eq : a₁ = a₂ := by
                  have hd := congrArg (fun v => v ⬝ᵥ sz₁) (hab1.trans hab2.symm)
                  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
                    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsf11,
                    show row1 τ₁.1 ⬝ᵥ sz₁ = 0 from by rw [dotProduct_comm]; exact hprops.2.2.1 τ₁.1,
                    show row1 τ₂.1 ⬝ᵥ sz₁ = 0 from by rw [dotProduct_comm]; exact hprops.2.2.1 τ₂.1] at hd
                  simpa using hd
                have hdiff : b₁ • row1 τ₁.1 + (-b₂) • row1 τ₂.1 = 0 := by
                  rw [neg_smul, ← sub_eq_add_neg]; apply sub_eq_zero.mpr
                  have h12 := hab1.trans hab2.symm
                  rw [ha_eq] at h12
                  exact add_left_cancel h12
                have hb0 := Fintype.linearIndependent_iff.mp hli12 ![b₁, -b₂] (by simpa [Fin.sum_univ_two] using hdiff) 0
                change b₁ = 0 at hb0
                rw [← hab1, hb0, zero_smul, add_zero]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
              have hD1_dim3 : finrank K (matricesInto (S := Fin 3) (Submodule.span K {sf₁})) = 3 := by
                simp only [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hsf₁_ne, mul_one, one_mul]
              have hm := Submodule.finrank_mono hD1_in_D1base
              omega
          exact hsing_core _ alg rfl hGF hvG hsξ0 hsξ1 hsT_span h_u1_kill_g0 h_g1_0_kill_u1 h_sh_u0 h_g0_0_u0
        -- Dispatch `u₀ = 0 ∨ u₁ = 0` to `hsing_wlog`:
        have recover (u v : Fin 3 → K) (r a : K) (ha : a ≠ 0)
            (he : ∀ j, r * u j = a * v j) : ∃ c : K, c • u = v := by
          refine ⟨a⁻¹ * r, ?_⟩
          ext j
          change a⁻¹ * r * u j = v j
          rw [mul_assoc, he j, inv_mul_cancel_left₀ ha]
        have row0 (i : G) (hd : d i ≠ 0) : ∃ c : K, c • u₀ = x'₀ ᵥ* alg.U i.1 := by
          obtain ⟨r, hr⟩ := hcoeff_H i
          refine recover _ _ r _ hd fun j => ?_
          have he := (hS0_cols i j).1
          rw [hr] at he
          exact he
        have row1 (i : G) (hd : d i ≠ c_reg⁻¹) : ∃ c : K, c • u₁ = x'₁ ᵥ* alg.U i.1 := by
          obtain ⟨r, hr⟩ := hcoeff_H i
          have hn := mul_ne_zero (sub_ne_zero.mpr hd) (inv_ne_zero hc_reg)
          refine recover _ _ r _ hn fun j => ?_
          have he := (hS0_cols i j).2
          rw [hr] at he
          exact he
        rcases not_and_or.mp hboth_u with hnot0 | hnot1
        · have hu0_0 : u₀ = 0 := not_not.mp hnot0
          have hu1_ne : u₁ ≠ 0 := fun hu1 => hH_ne (by
            ext j b; fin_cases b
            · exact congrFun hu0_0 j
            · exact congrFun hu1 j)
          have hF_span1 : F = Submodule.span K ({x₁, x₀} : Set (Fin 3 → K)) := by rw [Set.pair_comm]; exact hF_span
          have hT_span1 : alg.toCoefficients.supportedTests G =
              Submodule.span K ({vecMulVec x₁ f₁, vecMulVec x₀ f₀} : Set (Matrix (Fin 3) (Fin 3) K)) := by
            rw [Set.pair_comm]; exact hT_span
          refine hsing_wlog x₁ x₀ x'₁ x'₀ f₁ f₀ z₁ z₀ u₁ hx₁F hx₀F hF_span1
            h11 h10 h01 h00 hf11 hf10 hf01 hf00 hξ₁_T hξ₀_T hT_span1 hu1_ne ?_ ?_ ?_ ?_
          · intro i hu
            apply (hd_iff_0 i).mpr
            by_contra hn
            obtain ⟨c, hc⟩ := row0 i hn
            exact hu (by rw [← hc, hu0_0, smul_zero])
          · intro i hg
            obtain ⟨c, hc⟩ := row0 i (by rw [(hd_iff_c i).mp hg]; exact inv_ne_zero hc_reg)
            rw [← hc, hu0_0, smul_zero]
          · intro i _ hg
            exact Submodule.mem_span_singleton.mpr (row1 i (fun h => hg ((hd_iff_c i).mpr h)))
          · intro i hg
            exact Submodule.mem_span_singleton.mpr (row1 i (by
              rw [(hd_iff_0 i).mp hg]; exact (inv_ne_zero hc_reg).symm))








































        · have hu1_0 : u₁ = 0 := not_not.mp hnot1
          have hu0_ne : u₀ ≠ 0 := fun hu0 => hH_ne (by
            ext j b; fin_cases b
            · exact congrFun hu0 j
            · exact congrFun hu1_0 j)
          refine hsing_wlog x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ u₀ hx₀F hx₁F hF_span
            h00 h01 h10 h11 hf00 hf01 hf10 hf11 hξ₀_T hξ₁_T hT_span hu0_ne ?_ ?_ ?_ ?_
          · intro i hu
            apply (hd_iff_c i).mpr
            by_contra hn
            obtain ⟨c, hc⟩ := row1 i hn
            exact hu (by rw [← hc, hu1_0, smul_zero])
          · intro i hg
            obtain ⟨c, hc⟩ := row1 i (by rw [(hd_iff_0 i).mp hg]; exact (inv_ne_zero hc_reg).symm)
            rw [← hc, hu1_0, smul_zero]
          · intro i _ hg
            exact Submodule.mem_span_singleton.mpr (row0 i (fun h => hg ((hd_iff_0 i).mpr h)))
          · intro i hg
            exact Submodule.mem_span_singleton.mpr (row0 i (by
              rw [(hd_iff_c i).mp hg]; exact inv_ne_zero hc_reg))
































/-- Complete zero-hypothesis `RemainingEightPlaneExteriorSubleaves L I` across every
    `[Field L] [IsAlgClosed L]`. -/
theorem remainingEightPlaneExteriorSubleaves_proved
    (L : Type u) [Field L] [IsAlgClosed L]
    (I : Type v) [Fintype I] :
    RemainingEightPlaneExteriorSubleaves L I where
  common_row_excluded := fun alg hl F hF G hG8 hGF hrow =>
    eight_plane_common_row_field alg hl F hF G hG8 hGF hrow
  p6_exterior_four_groups_excluded := fun alg hl F hF G hG8 hGF hv6 hrow2 hcol2
      A B z_star hAT hBT hli hT hA hB hcA hcB hdisj hz hker hvis hhid =>
    eight_plane_p6_exterior_excluded_core alg hl F hF G hG8 hGF (le_of_eq hv6)
  p8_delta_pos_exterior_excluded := fun alg hl F hF G hG8 hGF hv8 hrow2 hcol2 =>
    eight_plane_p8_exterior_excluded_core alg hl F hF G hG8 hGF hv8 hrow2 hcol2
  p7_delta_zero_rk1_exterior_excluded := fun alg hl F hF G hG8 hGF hv7 hrow2 hcol2 hδ0 =>
    eight_plane_p7_exterior_excluded_core alg hl F hF G hG8 hGF hv7 hrow2 hcol2 hδ0

/-- **Unconditional All-Fields `|G| ≤ 7` Physical Plane Capacity (`WP1-A` Stage 1 Milestone)**:
    Over **arbitrary** `[Field K]` (`char 0, 2, 3, p`, finite/infinite, perfect/imperfect),
    every `2`-D physical plane in all `6` orientations holds `≤ 7` labels, and `14 ≤ |{i | x ᵥ* U i ≠ 0}|`. -/
theorem plane_card_le_seven_unconditional
    {K : Type u} [Field K] {I : Type v} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) :
    (∀ F : Submodule K (Fin 3 → K), finrank K F = 2 →
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | alg.U i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | (alg.V i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | alg.V i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | (alg.W i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | alg.W i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7) ∧
    (∀ x : Fin 3 → K, x ≠ 0 → 14 ≤ {i : I | x ᵥ* alg.U i ≠ 0}.ncard) :=
  physicalPlaneCapacitySeven_of_exterior_subleaves
    (fun L _ _ =>
      { cross_le_seven := fun alg' hl' x₀ z₁ hx₀ hz₁ =>
          (Set.ncard_le_ncard (s := {i : I | alg'.W i ∈ crossSubspaceEp x₀ z₁})
            (t := {i : I | alg'.W i ∈ crossSubspace x₀ z₁})
            (fun _ ⟨f, g, hfg⟩ => ⟨f, g, hfg⟩) (Set.toFinite _)).trans
            (alg'.cross_subspace_capacity_le_seven hl' x₀ z₁ hx₀ hz₁)
        plane_le_eight := fun alg' hl' F' hF' =>
          plane_card_le_eight_unconditional alg' hl' F' hF'
        sub_one_length_ge_twenty_one := fun _ _ alg' =>
          alg'.length_bound_twenty_one rfl rfl rfl })
    (fun L _ _ => remainingEightPlaneExteriorSubleaves_proved L I) alg hl

end Leaf1AndCompletePlaneCap7

end MMRank.ExactAlgorithm
