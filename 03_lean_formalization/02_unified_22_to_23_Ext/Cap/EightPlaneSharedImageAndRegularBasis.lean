import Cap.EightPlanePencilAndGrouping
import Cap.EightPlaneSpectralAxisCore
import Cap.PlaneEightVisibleSixFull

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

section SharedImageExclusion

variable {K I : Type*} [Field K] [Fintype I] [UpstreamW64Capacities K I]

/-- Given a finite subset `S ⊆ α` whose vectors `v` are linearly independent and span the entire
    range of `v : α → Fin 3 → K`, and dual covectors `b : S → (Fin 3 → K)` with
    `v q.1 ⬝ᵥ b p = δ_{qp}`, every `v i` (`i : α`) expands as `∑ p : S, (v i ⬝ᵥ b p) • v p.1`. -/
private lemma expand_in_dual_subset_ep
    {α : Type*} [Fintype α]
    (v : α → Fin 3 → K) (S : Finset α)
    (hli : LinearIndependent K (fun j : S => v j.1))
    (hspan_eq : Submodule.span K (Set.range fun j : S => v j.1) =
      Submodule.span K (Set.range v))
    (b : S → (Fin 3 → K))
    (hdual : ∀ q p : S, v q.1 ⬝ᵥ b p = if q = p then 1 else 0)
    (i : α) :
    v i = ∑ p : S, (v i ⬝ᵥ b p) • v p.1 := by
  have hi_mem : v i ∈ Submodule.span K (Set.range fun j : S => v j.1) := by
    rw [hspan_eq]
    exact Submodule.subset_span ⟨i, rfl⟩
  let bSpan : Basis S K (Submodule.span K (Set.range fun j : S => v j.1)) := Basis.span hli
  have hexp := (bSpan.sum_repr ⟨v i, hi_mem⟩).symm
  have hval : v i = ∑ q : S, (bSpan.repr ⟨v i, hi_mem⟩ q) • v q.1 := by
    have hv := congrArg Subtype.val hexp
    rw [Submodule.coe_sum] at hv
    refine hv.trans (Finset.sum_congr rfl fun q _ => ?_)
    rw [Submodule.coe_smul]
    congr 1
    exact congrArg Subtype.val (Basis.span_apply hli q)
  have hcoeff : ∀ p : S, bSpan.repr ⟨v i, hi_mem⟩ p = v i ⬝ᵥ b p := fun p => by
    have hd := congrArg (fun w => w ⬝ᵥ b p) hval
    rw [sum_dotProduct] at hd
    simp_rw [smul_dotProduct, smul_eq_mul, hdual _ p] at hd
    rw [Finset.sum_eq_single p
      (fun q _ hqp => by simp [hqp])
      (fun hm => False.elim (hm (Finset.mem_univ p)))] at hd
    simpa using hd.symm
  exact hval.trans (Finset.sum_congr rfl fun p _ => by rw [hcoeff p])

/-- **Unconditional Shared-Image Exclusion (`eight_plane_shared_image.md`, `[Infinite K]`)**:
    For any `8`-label `2`-D physical column plane `G ⊆ F ⊗ Y*` at length `21`, the joint column
    span of `alg.toCoefficients.supportedTests G` cannot be `≤ 1`-dimensional. -/
theorem eight_plane_shared_image_excluded [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hcol_le1 : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 1) :
    False := by
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  have hG_eq := alg.eight_plane_eq_full_plane hl F hF G hG8 hGF
  have hT2 : finrank K T = 2 :=
    alg.plane_supportedTests_dim_eq_two_of_card_eq_eight_ep hl F hF G hG8 hGF
  have hcap : finrank K T ≤ finrank K (matrixColumnSpan T) * finrank K H :=
    matrix_space_joint_support_capacity T
  have hH_le2 : finrank K H ≤ 2 := by
    have hm := alg.supportedTestImage_mass G
    have hv := alg.rotate.finrank_span_coefficients_le_ncard G
    change 3 * finrank K H ≤ finrank K (Submodule.span K (alg.V '' G)) at hm
    change finrank K (Submodule.span K (alg.V '' G)) ≤ G.ncard at hv
    omega
  have hcol1 : finrank K (matrixColumnSpan T) = 1 := by nlinarith
  have hH2 : finrank K H = 2 := by nlinarith
  obtain ⟨x₀, hx₀_col, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show matrixColumnSpan T ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hcol1; omega)
  have hcol_span : matrixColumnSpan T = Submodule.span K {x₀} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hcol1 hx₀_col hx₀_ne
  have hcol_le_F : matrixColumnSpan T ≤ F := by
    refine iSup_le fun C => ?_
    rw [range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have hCF : C.1.transpose ∈ matricesInto (S := Fin 3) F :=
      alg.supportedTests_columns F G hGF C
    exact (mem_matricesInto F C.1.transpose).mp hCF ⟨Pi.single s 1, by
      ext j; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]⟩
  have hx₀F : x₀ ∈ F := hcol_le_F hx₀_col
  have hex_x1 : ∃ x₁ ∈ F, x₁ ∉ Submodule.span K ({x₀} : Set (Fin 3 → K)) := by
    by_contra! hall
    have hFle : F ≤ Submodule.span K ({x₀} : Set (Fin 3 → K)) := hall
    have hm := Submodule.finrank_mono hFle
    rw [hF, finrank_span_singleton hx₀_ne] at hm
    omega
  obtain ⟨x₁, hx₁F, hx₁_not⟩ := hex_x1
  have hli_x : LinearIndependent K ![x₀, x₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • x₀ + c 1 • x₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hx₁_not
      rw [Submodule.mem_span_singleton]
      refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
      ext j
      have hj := congrFun hc' j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
      calc
        (-(c 1)⁻¹ * c 0) * x₀ j = (c 1)⁻¹ * (-(c 0 * x₀ j)) := by ring
        _ = (c 1)⁻¹ * (c 1 * x₁ j) := by congr 1; linear_combination -hj
        _ = x₁ j := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hc1, zero_smul, add_zero] at hc'
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc').resolve_right hx₀_ne
    intro i; fin_cases i <;> assumption
  have hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := by
    apply (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hx₀F, Set.singleton_subset_iff.mpr hx₁F⟩))
      ?_).symm
    have hrng : Set.range (![x₀, x₁] : Fin 2 → Fin 3 → K) = {x₀, x₁} := by
      ext v; simp [eq_comm, or_comm]
    rw [← hrng, finrank_span_eq_card hli_x, Fintype.card_fin, hF]
  obtain ⟨x'₀, x'₁, h00, h01, h10, h11⟩ := exists_dual_pair_fin3 x₀ x₁ hli_x
  have horthH : finrank K (coordinateOrthogonal H) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hH2]
  obtain ⟨z₁, hz₁_mem, hz₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal H ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horthH; omega)
  let bH : Basis (Fin 2) K H := Module.finBasisOfFinrankEq K H hH2
  let f₀ : Fin 3 → K := (bH 0 : Fin 3 → K)
  let f₁ : Fin 3 → K := (bH 1 : Fin 3 → K)
  have hli_f : LinearIndependent K ![f₀, f₁] := by
    have hfun : (![f₀, f₁] : Fin 2 → Fin 3 → K) = Subtype.val ∘ bH := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact bH.linearIndependent.map' H.subtype H.ker_subtype
  obtain ⟨z'₀, z'₁, hzf00, hzf01, hzf10, hzf11⟩ := exists_dual_pair_fin3 f₀ f₁ hli_f
  have hf00 : f₀ ⬝ᵥ z'₀ = 1 := by rw [dotProduct_comm, hzf00]
  have hf01 : f₀ ⬝ᵥ z'₁ = 0 := by rw [dotProduct_comm, hzf10]
  have hf10 : f₁ ⬝ᵥ z'₀ = 0 := by rw [dotProduct_comm, hzf01]
  have hf11 : f₁ ⬝ᵥ z'₁ = 1 := by rw [dotProduct_comm, hzf11]
  have hf0z : f₀ ⬝ᵥ z₁ = 0 := hz₁_mem f₀ (bH 0).2
  have hf1z : f₁ ⬝ᵥ z₁ = 0 := hz₁_mem f₁ (bH 1).2
  have hH_span : H ≤ Submodule.span K ({f₀, f₁} : Set (Fin 3 → K)) := by
    intro w hw
    have hrepr : (⟨w, hw⟩ : H) = (bH.repr ⟨w, hw⟩ 0) • bH 0 + (bH.repr ⟨w, hw⟩ 1) • bH 1 := by
      have hs := (bH.sum_repr ⟨w, hw⟩).symm
      rwa [Fin.sum_univ_two] at hs
    have hw_eq : w = (bH.repr ⟨w, hw⟩ 0) • f₀ + (bH.repr ⟨w, hw⟩ 1) • f₁ :=
      congrArg Subtype.val hrepr
    rw [hw_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hT_le_span : T ≤ Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₀ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) := by
    intro C hC
    have hC_cols : ∀ c : Fin 3, C.transpose c ∈ Submodule.span K {x₀} := by
      intro c
      rw [← hcol_span]
      exact mem_matrixColumnSpan T ⟨C, hC⟩ c
    have hC_x0 : C = vecMulVec x₀ (x'₀ ᵥ* C) := by
      ext r c
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hC_cols c)
      have hcol_a : ∀ p, C p c = a * x₀ p := fun p => by
        have hp := congrFun ha p
        simpa [Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] using hp.symm
      have hx0C : (x'₀ ᵥ* C) c = a := by
        calc
          (x'₀ ᵥ* C) c = ∑ p : Fin 3, a * (x'₀ p * x₀ p) := by
            simp only [Matrix.vecMul, dotProduct, hcol_a]
            exact Finset.sum_congr rfl fun p _ => by ring
          _ = a * (x'₀ ⬝ᵥ x₀) := by rw [← Finset.mul_sum]; rfl
          _ = a := by rw [h00, mul_one]
      simp [vecMulVec, hx0C, hcol_a r, mul_comm]
    have hrow_H : x'₀ ᵥ* C ∈ H :=
      (le_iSup (fun D : T => D.1.vecMulLinear.range) ⟨C, hC⟩) ⟨x'₀, rfl⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hH_span hrow_H)
    have hC_ab : C = a • vecMulVec x₀ f₀ + b • vecMulVec x₀ f₁ := by
      rw [hC_x0, ← hab]
      ext r c; simp [vecMulVec, mul_add]; ring
    rw [hC_ab]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hT_eq : T = Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₀ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) := by
    apply Submodule.eq_of_le_of_finrank_eq hT_le_span
    have hle := Submodule.finrank_mono hT_le_span
    have hub : finrank K (Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₀ f₁} : Set (Matrix (Fin 3) (Fin 3) K))) ≤ 2 := by
      have hr : Set.range (![vecMulVec x₀ f₀, vecMulVec x₀ f₁] : Fin 2 → Matrix (Fin 3) (Fin 3) K) =
          {vecMulVec x₀ f₀, vecMulVec x₀ f₁} := by ext M; simp [eq_comm, or_comm]
      rw [← hr]
      exact (finrank_range_le_card (R := K) ![vecMulVec x₀ f₀, vecMulVec x₀ f₁]).trans (by simp)
    omega
  have hξ₀_T : vecMulVec x₀ f₀ ∈ T := by rw [hT_eq]; exact Submodule.subset_span (by simp)
  have hξ₁_T : vecMulVec x₀ f₁ ∈ T := by rw [hT_eq]; exact Submodule.subset_span (by simp)
  have hCz1 : ∀ C ∈ T, C *ᵥ z₁ = 0 := fun C hC => by
    ext r
    have hrow : C r ∈ H := by
      have hr' : C r ∈ C.vecMulLinear.range := by
        rw [range_vecMulLinear]; exact Submodule.subset_span ⟨r, rfl⟩
      exact (le_iSup (fun D : T => D.1.vecMulLinear.range) ⟨C, hC⟩) hr'
    simpa [Matrix.mulVec] using hz₁_mem (C r) hrow
  let I_vis : Set I := alg.visibleTestLabels G
  have hIvis_sub : I_vis ⊆ G := alg.visibleTestLabels_subset G
  let p : ℕ := I_vis.ncard
  have hp_ge6 : 6 ≤ p := alg.visibleTestLabels_card_ge_six_of_dim_ge_two_ep hl G (by dsimp [T] at hT2; omega)
  have hp_le8 : p ≤ 8 := (Set.ncard_le_ncard hIvis_sub (Set.toFinite G)).trans hG8.le
  let u_vec : I → (Fin 3 → K) := fun i => x'₀ ᵥ* alg.U i
  let v_vec : I → (Fin 3 → K) := fun i => x'₁ ᵥ* alg.U i
  let e_vec : I → (Fin 3 → K) := fun i => alg.V i *ᵥ z₁
  have hU_decomp : ∀ i ∈ G, alg.U i = vecMulVec x₀ (u_vec i) + vecMulVec x₁ (v_vec i) :=
    fun i hi => matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i hi)
  let d_A : ℕ := finrank K (Submodule.span K (Set.range fun i : I_vis => v_vec i.1))
  let d_B : ℕ := finrank K (Submodule.span K (Set.range fun i : I_vis => e_vec i.1))
  -- Joint budget `6 + d_A + d_B ≤ p` (`eight_plane_shared_image.md` eq (1)):
  obtain ⟨P_set, hP_card, hP_li⟩ :=
    pick_span_basis_subset_ep (fun i : I_vis => v_vec i.1) d_A le_rfl
  obtain ⟨v'_dual, hv'_dual⟩ :=
    dual_basis_for_subset_ep (fun i : I_vis => v_vec i.1) P_set hP_li
  have hP_span_eq :
      Submodule.span K (Set.range fun j : P_set => v_vec j.1.1) =
      Submodule.span K (Set.range fun i : I_vis => v_vec i.1) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, rfl⟩
    · rw [finrank_span_eq_card hP_li, Fintype.card_coe, hP_card]
  have hv_expand : ∀ i : I_vis, v_vec i.1 = ∑ j : P_set, (v_vec i.1 ⬝ᵥ v'_dual j) • v_vec j.1.1 :=
    expand_in_dual_subset_ep (fun i : I_vis => v_vec i.1) P_set hP_li hP_span_eq v'_dual hv'_dual
  have h_outer_rel : ∀ (C : Matrix (Fin 3) (Fin 3) K), C ∈ T → ∀ (y : Fin 3 → K),
      (∑ i : I_vis, ((y ⬝ᵥ e_vec i.1) * alg.toCoefficients.gamma C i.1) • v_vec i.1) = 0 := by
    intro C hC y
    have he := congrArg (fun M => x'₁ ᵥ* M) (alg.rotate.exact_formula (vecMulVec z₁ y) C)
    have hlhs0 : x'₁ ᵥ* (C * vecMulVec z₁ y) = 0 := by
      have hCy : C * vecMulVec z₁ y = vecMulVec (C *ᵥ z₁) y := by
        ext a b; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      rw [hCy, hCz1 C hC]; ext k; simp [vecMulVec, Matrix.vecMul, dotProduct]
    rw [hlhs0] at he
    change 0 = x'₁ ᵥ* ∑ i : I, (trace (alg.V i * vecMulVec z₁ y) * alg.toCoefficients.gamma C i) • alg.U i at he
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_vis)] at he
    have hnot_vis : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ I_vis),
        (trace (alg.V i * vecMulVec z₁ y) * alg.toCoefficients.gamma C i) • alg.U i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hni : i ∉ I_vis := (Finset.mem_filter.mp hi).2
        have hγ0 : alg.toCoefficients.gamma C i = 0 := by
          by_cases hiG : i ∈ G
          · by_contra hnz; exact hni ⟨C, hC, hnz⟩
          · exact (Coefficients.mem_supportedTests _ _ _).mp hC i hiG
        rw [hγ0, mul_zero, zero_smul]
    rw [hnot_vis, add_zero] at he
    have hlin : x'₁ ᵥ* (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ I_vis),
        (trace (alg.V i * vecMulVec z₁ y) * alg.toCoefficients.gamma C i) • alg.U i) =
        ∑ i : I_vis, ((y ⬝ᵥ e_vec i.1) * alg.toCoefficients.gamma C i.1) • v_vec i.1 := by
      have hsub_vis : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ I_vis),
          (trace (alg.V i * vecMulVec z₁ y) * alg.toCoefficients.gamma C i) • alg.U i) =
          ∑ i : I_vis, (trace (alg.V i.1 * vecMulVec z₁ y) * alg.toCoefficients.gamma C i.1) • alg.U i.1 :=
        Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : I_vis))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub_vis]
      ext k
      simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, trace_mul_vecMulVec_ep, e_vec, v_vec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    exact (he.trans hlin).symm
  let Rem1 : Finset I_vis := Finset.univ \ P_set
  have he_in_Rem1 :
      Submodule.span K (Set.range fun i : Rem1 => e_vec i.1.1) =
      Submodule.span K (Set.range fun i : I_vis => e_vec i.1) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.1, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hiP : i ∈ P_set
      · obtain ⟨C_raw, hC_raw, hγ_nz⟩ := i.2
        let C_i := (alg.toCoefficients.gamma C_raw i.1)⁻¹ • C_raw
        have hCi_T : C_i ∈ T := Submodule.smul_mem T _ hC_raw
        have hγ1 : alg.toCoefficients.gamma C_i i.1 = 1 := by
          dsimp only [Coefficients.gamma, C_i]
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          exact inv_mul_cancel₀ hγ_nz
        have he_eq : e_vec i.1 =
            ∑ r : Rem1, (-(alg.toCoefficients.gamma C_i r.1.1 * (v_vec r.1.1 ⬝ᵥ v'_dual ⟨i, hiP⟩))) •
              e_vec r.1.1 := by
          ext c
          have hrel := congrArg (fun w => w ⬝ᵥ v'_dual ⟨i, hiP⟩)
            (h_outer_rel C_i hCi_T (Pi.single c 1))
          rw [zero_dotProduct, sum_dotProduct] at hrel
          have hsplit_P := Finset.sum_sdiff (Finset.subset_univ P_set)
            (f := fun k : I_vis => (((Pi.single c (1 : K) ⬝ᵥ e_vec k.1) * alg.toCoefficients.gamma C_i k.1) •
              v_vec k.1) ⬝ᵥ v'_dual ⟨i, hiP⟩)
          change (∑ k ∈ Rem1, _) + (∑ k ∈ P_set, _) = (∑ k : I_vis, _) at hsplit_P
          rw [← hsplit_P] at hrel
          have hP_sum : (∑ k ∈ P_set,
              (((Pi.single c (1 : K) ⬝ᵥ e_vec k.1) * alg.toCoefficients.gamma C_i k.1) •
                v_vec k.1) ⬝ᵥ v'_dual ⟨i, hiP⟩) = e_vec i.1 c := by
            rw [← Finset.sum_coe_sort P_set]
            simp_rw [smul_dotProduct, smul_eq_mul, hv'_dual _ ⟨i, hiP⟩]
            rw [Finset.sum_eq_single ⟨i, hiP⟩
              (fun q _ hqi => by simp [hqi])
              (fun hm => False.elim (hm (Finset.mem_univ _)))]
            simp [hγ1, single_dotProduct]
          have hR_sum : (∑ k ∈ Rem1,
              (((Pi.single c (1 : K) ⬝ᵥ e_vec k.1) * alg.toCoefficients.gamma C_i k.1) •
                v_vec k.1) ⬝ᵥ v'_dual ⟨i, hiP⟩) =
              ∑ r : Rem1, (alg.toCoefficients.gamma C_i r.1.1 * (v_vec r.1.1 ⬝ᵥ v'_dual ⟨i, hiP⟩)) *
                e_vec r.1.1 c := by
            rw [← Finset.sum_coe_sort Rem1]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul]
            ring
          rw [hR_sum, hP_sum] at hrel
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
          linear_combination hrel
        dsimp only
        rw [he_eq]
        exact Submodule.sum_mem _ fun r _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      · exact Submodule.subset_span ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiP⟩⟩, rfl⟩
  have hd_B_rem1 : finrank K (Submodule.span K (Set.range fun i : Rem1 => e_vec i.1.1)) = d_B := by
    rw [he_in_Rem1]
  obtain ⟨Q_sub, hQ_card, hQ_li⟩ :=
    pick_span_basis_subset_ep (fun i : Rem1 => e_vec i.1.1) d_B hd_B_rem1.symm.le
  obtain ⟨e'_dual, he'_dual⟩ :=
    dual_basis_for_subset_ep (fun i : Rem1 => e_vec i.1.1) Q_sub hQ_li
  have hQ_span_eq :
      Submodule.span K (Set.range fun q : Q_sub => e_vec q.1.1.1) =
      Submodule.span K (Set.range fun i : Rem1 => e_vec i.1.1) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩; exact Submodule.subset_span ⟨q.1, rfl⟩
    · rw [finrank_span_eq_card hQ_li, Fintype.card_coe, hQ_card, hd_B_rem1]
  have he_expand : ∀ i : Rem1, e_vec i.1.1 = ∑ q : Q_sub, (e_vec i.1.1 ⬝ᵥ e'_dual q) • e_vec q.1.1.1 :=
    expand_in_dual_subset_ep (fun i : Rem1 => e_vec i.1.1) Q_sub hQ_li hQ_span_eq e'_dual he'_dual
  let Q_set : Finset I_vis := Q_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hQ_set_card : Q_set.card = d_B := by rw [Finset.card_map, hQ_card]
  have hQ_sub_Rem1 : Q_set ⊆ Rem1 := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩
    exact q.2
  let R_rem : Finset I_vis := Rem1 \ Q_set
  have hR_rem_card : R_rem.card + d_A + d_B = p := by
    have h1 := Finset.card_sdiff_of_subset hQ_sub_Rem1
    have h2 := Finset.card_sdiff_of_subset (Finset.subset_univ P_set)
    have hu : (Finset.univ : Finset I_vis).card = p := by
      rw [Finset.card_univ, Set.fintypeCard_eq_ncard]
    change R_rem.card = Rem1.card - Q_set.card at h1
    change Rem1.card = (Finset.univ : Finset I_vis).card - P_set.card at h2
    have hQP : Q_set.card ≤ Rem1.card := Finset.card_le_card hQ_sub_Rem1
    have hPU : P_set.card ≤ (Finset.univ : Finset I_vis).card :=
      Finset.card_le_card (Finset.subset_univ P_set)
    omega
  -- Modified `A_mod` and `B_mod` factoring the 6-D space `(Fin 3 → K) × (Fin 3 → K)` through `R_rem → K`:
  let A_mod : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) K :=
    fun y => vecMulVec y x'₀ - ∑ j : P_set, (u_vec j.1.1 ⬝ᵥ y) • vecMulVec (v'_dual j) x'₁
  let B_0 : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun w => vecMulVec z'₀ w.1 + vecMulVec z'₁ w.2
      map_add' := fun w₁ w₂ => by ext a b; simp [vecMulVec, mul_add]; ring
      map_smul' := fun r w => by ext a b; simp [vecMulVec, smul_eq_mul, mul_add, mul_left_comm] }
  let B_mod : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun w => B_0 w - ∑ q : Q_sub, trace (alg.V q.1.1.1 * B_0 w) • vecMulVec z₁ (e'_dual q)
      map_add' := fun w₁ w₂ => by
        simp only [map_add, Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r w => by
        simp only [map_smul, Matrix.mul_smul, trace_smul, Finset.smul_sum, smul_smul, smul_eq_mul,
          smul_sub, RingHom.id_apply] }
  have hU_kill_P : ∀ (j : P_set) (y : Fin 3 → K), trace (alg.U j.1.1 * A_mod y) = 0 := by
    intro j y
    have hUj := hU_decomp j.1.1 (hIvis_sub j.1.2)
    dsimp only [A_mod]
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_sum, trace_sum]
    have h1 : trace (alg.U j.1.1 * vecMulVec y x'₀) = u_vec j.1.1 ⬝ᵥ y := by
      rw [trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep]
    have h2 : (∑ k : P_set, trace (alg.U j.1.1 * ((u_vec k.1.1 ⬝ᵥ y) • vecMulVec (v'_dual k) x'₁))) =
        u_vec j.1.1 ⬝ᵥ y := by
      simp_rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_vecMulVec_ep,
        dotProduct_mulVec_eq_vecMul_ep]
      change (∑ k : P_set, (u_vec k.1.1 ⬝ᵥ y) * (v_vec j.1.1 ⬝ᵥ v'_dual k)) = _
      simp_rw [hv'_dual j _]
      rw [Finset.sum_eq_single j
        (fun k _ hkj => by simp [Ne.symm hkj])
        (fun hm => False.elim (hm (Finset.mem_univ j)))]
      simp
    rw [h1, h2, sub_self]
  have hV_kill_Q : ∀ (q : Q_sub) (w : (Fin 3 → K) × (Fin 3 → K)),
      trace (alg.V q.1.1.1 * B_mod w) = 0 := by
    intro q w
    change trace (alg.V q.1.1.1 * (B_0 w - ∑ r : Q_sub, trace (alg.V r.1.1.1 * B_0 w) • vecMulVec z₁ (e'_dual r))) = 0
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_sum, trace_sum]
    have h2 : (∑ r : Q_sub, trace (alg.V q.1.1.1 * (trace (alg.V r.1.1.1 * B_0 w) • vecMulVec z₁ (e'_dual r)))) =
        trace (alg.V q.1.1.1 * B_0 w) := by
      rw [Finset.sum_eq_single q]
      · rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_vecMulVec_ep, dotProduct_comm]
        have h1 : e_vec q.1.1.1 ⬝ᵥ e'_dual q = 1 := by simpa using he'_dual q q
        change trace (alg.V q.1.1.1 * B_0 w) * (e_vec q.1.1.1 ⬝ᵥ e'_dual q) = _
        rw [h1, mul_one]
      · intro r _ hrq
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_vecMulVec_ep, dotProduct_comm]
        have h0 : e_vec q.1.1.1 ⬝ᵥ e'_dual r = 0 := by simpa [Ne.symm hrq] using he'_dual q r
        change trace (alg.V r.1.1.1 * B_0 w) * (e_vec q.1.1.1 ⬝ᵥ e'_dual r) = 0
        rw [h0, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ q))
    rw [h2, sub_self]
  let factorB : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] (R_rem → K) :=
    { toFun := fun w i => trace (alg.V i.1.1 * B_mod w)
      map_add' := fun w₁ w₂ => by ext i; simp [map_add, Matrix.mul_add, trace_add]
      map_smul' := fun r w => by ext i; simp [map_smul, Matrix.mul_smul, trace_smul] }
  let recon6 : (R_rem → K) →ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) :=
    { toFun := fun g =>
        (fun r => ∑ i : R_rem, g i *
            (trace (alg.U i.1.1 * A_mod (Pi.single r 1)) *
              alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1.1),
         fun r => ∑ i : R_rem, g i *
            (trace (alg.U i.1.1 * A_mod (Pi.single r 1)) *
              alg.toCoefficients.gamma (vecMulVec x₀ f₁) i.1.1))
      map_add' := fun g₁ g₂ => by
        ext r <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        ext r <;> simp [Finset.mul_sum, mul_assoc] }
  have hrecon_id : ∀ w : (Fin 3 → K) × (Fin 3 → K), recon6 (factorB w) = w := by
    intro w
    have heval_f : ∀ (f : Fin 3 → K) (hf_T : vecMulVec x₀ f ∈ T) (hf_z1 : f ⬝ᵥ z₁ = 0) (r : Fin 3),
        (f ⬝ᵥ z'₀) * w.1 r + (f ⬝ᵥ z'₁) * w.2 r =
        ∑ i : R_rem, trace (alg.V i.1.1 * B_mod w) *
          (trace (alg.U i.1.1 * A_mod (Pi.single r 1)) *
            alg.toCoefficients.gamma (vecMulVec x₀ f) i.1.1) := by
      intro f hf_T hf_z1 r
      have hex := congrArg (fun M => trace (M * vecMulVec x₀ f))
        (alg.exact_formula (A_mod (Pi.single r 1)) (B_mod w))
      have hA_x0 : A_mod (Pi.single r 1) *ᵥ x₀ = Pi.single r (1 : K) := by
        dsimp only [A_mod]
        rw [Matrix.sub_mulVec]
        have h1 : vecMulVec (Pi.single r (1 : K)) x'₀ *ᵥ x₀ = Pi.single r (1 : K) := by
          ext k
          simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
          change (Pi.single r (1 : K) : Fin 3 → K) k * (x'₀ ⬝ᵥ x₀) = _
          rw [h00, mul_one]
        have h2 : (∑ j : P_set, (u_vec j.1.1 ⬝ᵥ Pi.single r 1) • vecMulVec (v'_dual j) x'₁) *ᵥ x₀ = 0 := by
          rw [Matrix.sum_mulVec]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Matrix.smul_mulVec]
          have hz : vecMulVec (v'_dual j) x'₁ *ᵥ x₀ = 0 := by
            ext k
            simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct]
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum]
            change v'_dual j k * (x'₁ ⬝ᵥ x₀) = 0
            rw [h10, mul_zero]
          rw [hz, smul_zero]
        rw [h1, h2, sub_zero]
      have hlhs : trace ((B_mod w * A_mod (Pi.single r 1)) * vecMulVec x₀ f) =
          (f ⬝ᵥ z'₀) * w.1 r + (f ⬝ᵥ z'₁) * w.2 r := by
        rw [trace_mul_vecMulVec_ep, ← Matrix.mulVec_mulVec, hA_x0]
        change f ⬝ᵥ (((vecMulVec z'₀ w.1 + vecMulVec z'₁ w.2) -
          ∑ q : Q_sub, trace (alg.V q.1.1.1 * (vecMulVec z'₀ w.1 + vecMulVec z'₁ w.2)) •
            vecMulVec z₁ (e'_dual q)) *ᵥ Pi.single r 1) = _
        rw [Matrix.sub_mulVec, dotProduct_sub]
        have hsub0 : f ⬝ᵥ ((∑ q : Q_sub, trace (alg.V q.1.1.1 * (vecMulVec z'₀ w.1 + vecMulVec z'₁ w.2)) •
            vecMulVec z₁ (e'_dual q)) *ᵥ Pi.single r 1) = 0 := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          have hvec : vecMulVec z₁ (e'_dual q) *ᵥ Pi.single r 1 = (e'_dual q r) • z₁ := by
            ext k; simp [Matrix.mulVec, vecMulVec, dotProduct, Pi.single_apply, mul_comm]
          rw [hvec, dotProduct_smul, smul_eq_mul, hf_z1, mul_zero, mul_zero]
        rw [hsub0, sub_zero, Matrix.add_mulVec, dotProduct_add]
        have hz0 : f ⬝ᵥ (vecMulVec z'₀ w.1 *ᵥ Pi.single r 1) = (f ⬝ᵥ z'₀) * w.1 r := by
          have hv : vecMulVec z'₀ w.1 *ᵥ Pi.single r 1 = (w.1 r) • z'₀ := by
            ext k; simp [Matrix.mulVec, vecMulVec, dotProduct, Pi.single_apply, mul_comm]
          rw [hv, dotProduct_smul, smul_eq_mul, mul_comm]
        have hz1 : f ⬝ᵥ (vecMulVec z'₁ w.2 *ᵥ Pi.single r 1) = (f ⬝ᵥ z'₁) * w.2 r := by
          have hv : vecMulVec z'₁ w.2 *ᵥ Pi.single r 1 = (w.2 r) • z'₁ := by
            ext k; simp [Matrix.mulVec, vecMulVec, dotProduct, Pi.single_apply, mul_comm]
          rw [hv, dotProduct_smul, smul_eq_mul, mul_comm]
        rw [hz0, hz1]
      rw [hlhs, Coefficients.evaluate, Matrix.sum_mul, trace_sum] at hex
      rw [hex]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_vis)]
      have hnot_vis0 : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ I_vis),
          trace (((trace (alg.U i * A_mod (Pi.single r 1)) * trace (alg.V i * B_mod w)) • alg.W i) *
            vecMulVec x₀ f)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hni : i ∉ I_vis := (Finset.mem_filter.mp hi).2
          have hγ0 : alg.toCoefficients.gamma (vecMulVec x₀ f) i = 0 := by
            by_cases hiG : i ∈ G
            · by_contra hnz; exact hni ⟨vecMulVec x₀ f, hf_T, hnz⟩
            · exact (Coefficients.mem_supportedTests _ _ _).mp hf_T i hiG
          change trace (((_ * _) • alg.W i) * vecMulVec x₀ f) = 0
          rw [Matrix.smul_mul, trace_smul]
          change (_ * _) * alg.toCoefficients.gamma (vecMulVec x₀ f) i = 0
          rw [hγ0, mul_zero]
      have hsub_vis0 : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ I_vis),
          trace (((trace (alg.U i * A_mod (Pi.single r 1)) * trace (alg.V i * B_mod w)) • alg.W i) *
            vecMulVec x₀ f)) =
          ∑ k : I_vis, trace (((trace (alg.U k.1 * A_mod (Pi.single r 1)) *
            trace (alg.V k.1 * B_mod w)) • alg.W k.1) * vecMulVec x₀ f) :=
        Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : I_vis))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun k _ => ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hnot_vis0, add_zero, hsub_vis0]
      have hsplit1 := (Finset.sum_sdiff (Finset.subset_univ P_set)
        (f := fun k : I_vis => trace (((trace (alg.U k.1 * A_mod (Pi.single r 1)) *
          trace (alg.V k.1 * B_mod w)) • alg.W k.1) * vecMulVec x₀ f))).symm
      rw [hsplit1]
      have hP0 : (∑ k ∈ P_set, trace (((trace (alg.U k.1 * A_mod (Pi.single r 1)) *
          trace (alg.V k.1 * B_mod w)) • alg.W k.1) * vecMulVec x₀ f)) = 0 := by
        rw [← Finset.sum_coe_sort P_set]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hU_kill_P j, zero_mul, zero_smul, Matrix.zero_mul, trace_zero]
      rw [hP0, add_zero]
      have hsplit2 := (Finset.sum_sdiff hQ_sub_Rem1
        (f := fun k : I_vis => trace (((trace (alg.U k.1 * A_mod (Pi.single r 1)) *
          trace (alg.V k.1 * B_mod w)) • alg.W k.1) * vecMulVec x₀ f))).symm
      change (∑ k ∈ Rem1, _) = (∑ k ∈ R_rem, _) + (∑ k ∈ Q_set, _) at hsplit2
      rw [hsplit2]
      have hQ0 : (∑ k ∈ Q_set, trace (((trace (alg.U k.1 * A_mod (Pi.single r 1)) *
          trace (alg.V k.1 * B_mod w)) • alg.W k.1) * vecMulVec x₀ f)) = 0 := by
        dsimp only [Q_set]
        rw [Finset.sum_map]
        refine Finset.sum_eq_zero fun q hq => ?_
        change trace (((trace (alg.U q.1.1 * _) * trace (alg.V q.1.1 * B_mod w)) • _) * _) = 0
        rw [hV_kill_Q ⟨q, hq⟩ w, mul_zero, zero_smul, Matrix.zero_mul, trace_zero]
      rw [hQ0, add_zero, ← Finset.sum_coe_sort R_rem]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
      change (trace (alg.U i.1.1 * A_mod (Pi.single r 1)) * trace (alg.V i.1.1 * B_mod w)) *
        alg.toCoefficients.gamma (vecMulVec x₀ f) i.1.1 = _
      ring
    ext r
    · have h0 := heval_f f₀ hξ₀_T hf0z r
      rw [hf00, hf01, one_mul, zero_mul, add_zero] at h0
      exact h0.symm
    · have h1 := heval_f f₁ hξ₁_T hf1z r
      rw [hf10, hf11, zero_mul, one_mul, zero_add] at h1
      exact h1.symm
  have hfac_inj : Function.Injective factorB := fun w₁ w₂ h => by
    have := congrArg recon6 h
    rwa [hrecon_id, hrecon_id] at this
  have hbudget : 6 + d_A + d_B ≤ p := by
    have h6_le := LinearMap.finrank_le_finrank_of_injective hfac_inj
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at h6_le
    omega
  -- Over all `8` labels of `G`, `span {v_vec i : i ∈ G}` has `finrank ≥ 2`, and `∃ i ∈ G, e_vec i ≠ 0`:
  have hvG_ge2 : 2 ≤ finrank K (Submodule.span K (v_vec '' G)) := by
    by_contra! hlt2
    have hex_ρ : ∃ ρ : Fin 3 → K, ρ ≠ 0 ∧ Submodule.span K (v_vec '' G) ≤ Submodule.span K {ρ} := by
      by_cases hbot : Submodule.span K (v_vec '' G) = ⊥
      · exact ⟨Pi.single 0 1, by simp, by rw [hbot]; exact bot_le⟩
      · obtain ⟨ρ, hρ_mem, hρ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have h1 : finrank K (Submodule.span K (v_vec '' G)) = 1 := by
          have hpos : 0 < finrank K (Submodule.span K (v_vec '' G)) :=
            Nat.pos_of_ne_zero fun hz => hbot (Submodule.finrank_eq_zero.mp hz)
          omega
        exact ⟨ρ, hρ_ne, (eq_span_singleton_of_mem_of_finrank_eq_one h1 hρ_mem hρ_ne).le⟩
    obtain ⟨ρ, hρ_ne, hρ_le⟩ := hex_ρ
    have hG_in_cross : G ⊆ {i : I | alg.U i ∈ crossSubspaceEp ρ x₀} := fun i hi => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hρ_le (Submodule.subset_span ⟨i, hi, rfl⟩))
      refine ⟨u_vec i, c • x₁, ?_⟩
      rw [hU_decomp i hi, ← hc]
      ext a b; simp [vecMulVec]; ring
    have h8_le7 := (Set.ncard_le_ncard hG_in_cross (Set.toFinite _)).trans
      (alg.cross_subspace_U_capacity_le_seven hl ρ x₀ hρ_ne hx₀_ne)
    omega
  have heG_ne : ∃ i ∈ G, e_vec i ≠ 0 := by
    by_contra! hall0
    have hGE : ∀ i ∈ G, alg.V i ∈ matricesInto (S := Fin 3) H := fun i hi => by
      rw [mem_matricesInto]
      rintro _ ⟨y, rfl⟩
      rw [← coordinateOrthogonal_involutive H]
      intro w hw
      rw [eq_span_singleton_of_mem_of_finrank_eq_one horthH hz₁_mem hz₁_ne] at hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change (c • z₁) ⬝ᵥ (y ᵥ* alg.V i) = 0
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, ← dotProduct_mulVec_eq_vecMul_ep]
      change c * (y ⬝ᵥ e_vec i) = 0
      rw [hall0 i hi, dotProduct_zero, mul_zero]
    exact alg.eight_plane_adjacent_V_plane_false hl F H hF hH2 G hG8 hGF hGE
  have hv_vis_eq : Submodule.span K (Set.range fun i : I_vis => v_vec i.1) =
      Submodule.span K (v_vec '' I_vis) := by
    ext x; simp [Set.range, Set.image]
  have he_vis_eq : Submodule.span K (Set.range fun i : I_vis => e_vec i.1) =
      Submodule.span K (e_vec '' I_vis) := by
    ext x; simp [Set.range, Set.image]
  have hp_ne8 : p ≠ 8 := fun hp8 => by
    have hI_eq_G : I_vis = G := Set.eq_of_subset_of_ncard_le hIvis_sub (by omega)
    have hdA2 : 2 ≤ d_A := by dsimp [d_A]; rw [hv_vis_eq, hI_eq_G]; exact hvG_ge2
    obtain ⟨i₀, hi₀G, hei₀⟩ := heG_ne
    have hdB1 : 1 ≤ d_B := by
      dsimp [d_B]; rw [he_vis_eq, hI_eq_G]
      exact Nat.pos_of_ne_zero fun hz =>
        hei₀ ((Submodule.mem_bot K).mp (Submodule.finrank_eq_zero.mp hz ▸ Submodule.subset_span ⟨i₀, hi₀G, rfl⟩))
    omega
  -- Extract a `7`-label subset of `G` inside `crossSubspaceEp ρ x₀` in both `p = 7` and `p = 6`:
  have hex_cross7 : ∃ ρ : Fin 3 → K, ρ ≠ 0 ∧
      7 ≤ (G ∩ {i : I | alg.U i ∈ crossSubspaceEp ρ x₀}).ncard := by
    by_cases hp7 : p = 7
    · have hp7' : I_vis.ncard = 7 := hp7
      have hdiff1 : (G \ I_vis).ncard = 1 := by
        rw [Set.ncard_sdiff hIvis_sub, hG8, hp7']
      obtain ⟨h_hid, hh_eq⟩ := Set.ncard_eq_one.mp hdiff1
      have hG_uni : G = I_vis ∪ {h_hid} := by
        rw [← hh_eq, Set.union_sdiff_cancel hIvis_sub]
      have hdA_ge1 : 1 ≤ d_A := by
        have hsp_le : Submodule.span K (v_vec '' G) ≤
            Submodule.span K (v_vec '' I_vis) ⊔ Submodule.span K {v_vec h_hid} := by
          rw [hG_uni, Set.image_union, Set.image_singleton, Submodule.span_union]
        have hm := Submodule.finrank_mono hsp_le
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span K (v_vec '' I_vis)) (Submodule.span K ({v_vec h_hid} : Set (Fin 3 → K)))
        have h1 : finrank K (Submodule.span K ({v_vec h_hid} : Set (Fin 3 → K))) ≤ 1 := by
          by_cases hvh : v_vec h_hid = 0
          · rw [hvh, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
          · rw [finrank_span_singleton hvh]
        dsimp [d_A] at *; rw [hv_vis_eq] at *; omega
      have hdA_eq1 : d_A = 1 := by omega
      dsimp [d_A] at hdA_eq1; rw [hv_vis_eq] at hdA_eq1
      obtain ⟨ρ, hρ_mem, hρ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show Submodule.span K (v_vec '' I_vis) ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hdA_eq1; omega)
      have hsp_ρ : Submodule.span K (v_vec '' I_vis) = Submodule.span K {ρ} :=
        eq_span_singleton_of_mem_of_finrank_eq_one hdA_eq1 hρ_mem hρ_ne
      refine ⟨ρ, hρ_ne, ?_⟩
      have hsub : I_vis ⊆ G ∩ {i : I | alg.U i ∈ crossSubspaceEp ρ x₀} := fun i hi => by
        refine ⟨hIvis_sub hi, ?_⟩
        have hv_in : v_vec i ∈ Submodule.span K {ρ} := hsp_ρ ▸ Submodule.subset_span ⟨i, hi, rfl⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_in
        refine ⟨u_vec i, c • x₁, ?_⟩
        rw [hU_decomp i (hIvis_sub hi), ← hc]
        ext a b; simp [vecMulVec]; ring
      exact hp7 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    · have hp6 : p = 6 := by omega
      have hdA0 : d_A = 0 := by omega
      dsimp [d_A] at hdA0; rw [hv_vis_eq] at hdA0
      have hv_vis0 : ∀ i ∈ I_vis, v_vec i = 0 := fun i hi =>
        (Submodule.mem_bot K).mp (Submodule.finrank_eq_zero.mp hdA0 ▸ Submodule.subset_span ⟨i, hi, rfl⟩)
      have hp6' : I_vis.ncard = 6 := hp6
      have hdiff2 : (G \ I_vis).ncard = 2 := by
        rw [Set.ncard_sdiff hIvis_sub, hG8, hp6']
      obtain ⟨h₁, h₂, hne12, hh_eq⟩ := Set.ncard_eq_two.mp hdiff2
      have hh1_G : h₁ ∈ G := (hh_eq ▸ Set.mem_insert h₁ {h₂}).1
      have hh1_not : h₁ ∉ I_vis := (hh_eq ▸ Set.mem_insert h₁ {h₂}).2
      have hv1_ne : v_vec h₁ ≠ 0 := fun hv0 => by
        have hG_le : Submodule.span K (v_vec '' G) ≤ Submodule.span K {v_vec h₂} := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hiG, rfl⟩
          by_cases hiv : i ∈ I_vis
          · rw [hv_vis0 i hiv]; exact Submodule.zero_mem _
          · have hi_diff : i ∈ G \ I_vis := ⟨hiG, hiv⟩
            rw [hh_eq] at hi_diff
            rcases Set.mem_insert_iff.mp hi_diff with hi1 | hi2
            · rw [hi1, hv0]; exact Submodule.zero_mem _
            · rw [Set.mem_singleton_iff.mp hi2]; exact Submodule.subset_span rfl
        have hm := Submodule.finrank_mono hG_le
        have h1 : finrank K (Submodule.span K ({v_vec h₂} : Set (Fin 3 → K))) ≤ 1 := by
          by_cases hv2 : v_vec h₂ = 0
          · rw [hv2, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
          · rw [finrank_span_singleton hv2]
        omega
      refine ⟨v_vec h₁, hv1_ne, ?_⟩
      have hsub : insert h₁ I_vis ⊆ G ∩ {i : I | alg.U i ∈ crossSubspaceEp (v_vec h₁) x₀} := by
        intro i hi
        rcases Set.mem_insert_iff.mp hi with hi1 | hiv
        · rw [hi1]
          refine ⟨hh1_G, u_vec h₁, x₁, ?_⟩
          rw [hU_decomp h₁ hh1_G]
        · refine ⟨hIvis_sub hiv, u_vec i, 0, ?_⟩
          rw [hU_decomp i (hIvis_sub hiv), hv_vis0 i hiv]
          ext a b; simp [vecMulVec]
      have hcard7 : (insert h₁ I_vis).ncard = 7 := by
        rw [Set.ncard_insert_of_notMem hh1_not (Set.toFinite I_vis), hp6']
      exact hcard7 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  -- Section 3 of `eight_plane_shared_image.md`: `11 + 3 + 1 ≤ 21 - 7` contradiction!
  obtain ⟨ρ, hρ_ne, h7_in⟩ := hex_cross7
  let S_cross : Set I := {i : I | alg.U i ∈ crossSubspaceEp ρ x₀}
  change 7 ≤ (G ∩ S_cross).ncard at h7_in
  have hS_le7 : S_cross.ncard ≤ 7 := alg.cross_subspace_U_capacity_le_seven hl ρ x₀ hρ_ne hx₀_ne
  have hGS_le : (G ∩ S_cross).ncard ≤ S_cross.ncard :=
    Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite S_cross)
  have hS_eq_GS : G ∩ S_cross = S_cross :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega)
  have hS_sub_G : S_cross ⊆ G := hS_eq_GS ▸ Set.inter_subset_left
  have hS_card7 : S_cross.ncard = 7 := by omega
  let J_out : Set I := S_crossᶜ
  have hJ_sub_Jout : Gᶜ ⊆ J_out := Set.compl_subset_compl.mpr hS_sub_G
  have huv := alg.eight_plane_U_cross_uv_bound hl x₀ ρ hx₀_ne hρ_ne
  change 11 + finrank K (Submodule.span K (Set.range fun l : J_out => ρ ᵥ* alg.V l.1)) +
    finrank K (Submodule.span K (Set.range fun l : J_out => alg.W l.1 *ᵥ x₀)) ≤
    21 - S_cross.ncard at huv
  rw [hS_card7] at huv
  -- `dim span {ρ ᵥ* V_l | l ∈ J_out} = 3` from `seven_plane_mapB_range_eq_nine_ep`:
  have hB9 : finrank K (sevenPlaneMapBEp alg Gᶜ).range = 9 := by
    rw [hG_eq]; exact alg.seven_plane_mapB_range_eq_nine_ep F hF
  have hB_top : (sevenPlaneMapBEp alg Gᶜ).range = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [hB9, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one])
  have hu3 : 3 ≤ finrank K (Submodule.span K (Set.range fun l : J_out => ρ ᵥ* alg.V l.1)) := by
    have htop_u : (⊤ : Submodule K (Fin 3 → K)) ≤
        Submodule.span K (Set.range fun l : J_out => ρ ᵥ* alg.V l.1) := by
      intro w _
      obtain ⟨y_ρ, hy_ρ⟩ := exists_dotProduct_eq_one ρ hρ_ne
      obtain ⟨x_J, hx_J⟩ := (hB_top ▸ Submodule.mem_top : vecMulVec y_ρ w ∈ (sevenPlaneMapBEp alg Gᶜ).range)
      have hw_eq : ρ ᵥ* vecMulVec y_ρ w = w := by
        ext k
        simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        change (ρ ⬝ᵥ y_ρ) * w k = w k
        rw [dotProduct_comm, hy_ρ, one_mul]
      rw [← hw_eq, ← hx_J]
      simp only [sevenPlaneMapBEp, Fintype.linearCombination_apply]
      let vmρ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
        { toFun := fun M => ρ ᵥ* M
          map_add' := fun M₁ M₂ => by
            ext k
            simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c M => by
            ext k
            simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm] }
      change vmρ _ ∈ _
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [LinearMap.map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hJ_sub_Jout j.2⟩, rfl⟩)
    have hm := Submodule.finrank_mono htop_u
    simpa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hm
  -- `dim span {W_l *ᵥ x₀ | l ∈ J_out} ≥ 1` because `fixedColumnSpace x₀` (`dim 3`) cannot lie in `T` (`dim 2`):
  have hv1 : 1 ≤ finrank K (Submodule.span K (Set.range fun l : J_out => alg.W l.1 *ᵥ x₀)) := by
    by_contra! hv0
    have hbot : Submodule.span K (Set.range fun l : J_out => alg.W l.1 *ᵥ x₀) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hall_W0 : ∀ j ∉ G, alg.W j *ᵥ x₀ = 0 := fun j hjG =>
      (Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span ⟨⟨j, hJ_sub_Jout hjG⟩, rfl⟩)
    have hfix_le_T : fixedColumnSpace (Q := Fin 3) x₀ ≤ T := by
      rintro _ ⟨z, rfl⟩
      rw [Coefficients.mem_supportedTests]
      intro j hjG
      change trace (alg.W j * vecMulVec x₀ z) = 0
      rw [trace_mul_vecMulVec_ep, hall_W0 j hjG, dotProduct_zero]
    have hm := Submodule.finrank_mono hfix_le_T
    rw [finrank_fixedColumnSpace hx₀_ne, Fintype.card_fin, hT2] at hm
    omega
  omega

end SharedImageExclusion

section RegularRankOneBasis

variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [UpstreamW64Capacities K I]

/-- Every rank-`1` `3 × 3` matrix factors as `vecMulVec x f` with `x ≠ 0` and `f ≠ 0`. -/
private lemma rank_one_eq_vecMulVec_ep (M : Matrix (Fin 3) (Fin 3) K) (hr : M.rank = 1) :
    ∃ x f : Fin 3 → K, x ≠ 0 ∧ f ≠ 0 ∧ M = vecMulVec x f := by
  have hr_col : finrank K M.mulVecLin.range = 1 := by
    rwa [Matrix.finrank_range_mulVecLin]
  exact rank_one_matrix_eq_vecMulVec_epaux M hr_col

/-- **Genuine Regular Rank-1 Basis Extraction (`[IsAlgClosed K]`)**:
    Given an `8`-label `2`-D column plane `G ⊆ F ⊗ Y*` at length `21` whose `supportedTestImage G`
    has dimension `2` (unconditional at `p ≤ 6` via `six_visible_forces_row_dimension_two`, and
    equivalent to `¬ finrank (supportedTestImage G) ≤ 1` for general `p`), combines
    `LowVisibleFullSplit.eight_plane_supported_tests_equal_rank_one_span` with
    `eight_plane_shared_image_excluded` to produce a genuine rank-`1` basis
    `{vecMulVec x₀ f₀, vecMulVec x₁ f₁}` of `supportedTests G` with independent `![x₀, x₁]` in `F`,
    independent `![f₀, f₁]`, dual covector pairs, and nonzero common right-kernel axis `z_*`. -/
theorem eight_plane_regular_rank_one_basis_of_row_dim_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hrow2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2) :
    ∃ (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star : Fin 3 → K),
      x₀ ∈ F ∧ x₁ ∈ F ∧
      LinearIndependent K ![x₀, x₁] ∧
      F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) ∧
      x'₀ ⬝ᵥ x₀ = 1 ∧ x'₀ ⬝ᵥ x₁ = 0 ∧ x'₁ ⬝ᵥ x₀ = 0 ∧ x'₁ ⬝ᵥ x₁ = 1 ∧
      LinearIndependent K ![f₀, f₁] ∧
      alg.toCoefficients.supportedTestImage G = Submodule.span K ({f₀, f₁} : Set (Fin 3 → K)) ∧
      f₀ ⬝ᵥ z₀ = 1 ∧ f₀ ⬝ᵥ z₁ = 0 ∧ f₁ ⬝ᵥ z₀ = 0 ∧ f₁ ⬝ᵥ z₁ = 1 ∧
      z_star ≠ 0 ∧ f₀ ⬝ᵥ z_star = 0 ∧ f₁ ⬝ᵥ z_star = 0 ∧
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) ∧
      vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G ∧
      vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G ∧
      alg.toCoefficients.supportedTests G =
        Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) := by
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  obtain ⟨A, hA_T, B, hB_T, hrA, hrB, hli_AB, hT_span⟩ :=
    alg.eight_plane_supported_tests_equal_rank_one_span hl F hF G hG8 hGF
  obtain ⟨x₀, f₀, hx₀_ne, hf₀_ne, rfl⟩ := rank_one_eq_vecMulVec_ep A hrA
  obtain ⟨x₁, f₁, hx₁_ne, hf₁_ne, rfl⟩ := rank_one_eq_vecMulVec_ep B hrB
  have hcol_le_F : matrixColumnSpan T ≤ F := by
    refine iSup_le fun C => ?_
    rw [range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have hCF : C.1.transpose ∈ matricesInto (S := Fin 3) F :=
      alg.supportedTests_columns F G hGF C
    exact (mem_matricesInto F C.1.transpose).mp hCF ⟨Pi.single s 1, by
      ext j; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]⟩
  have hx_in_col : ∀ (x f : Fin 3 → K), f ≠ 0 → vecMulVec x f ∈ T → x ∈ matrixColumnSpan T := by
    intro x f hf hmem
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hf
    have hcol : (vecMulVec x f).transpose s = f s • x := by
      ext j; simp [vecMulVec, Matrix.transpose_apply, mul_comm]
    have hm := mem_matrixColumnSpan T ⟨vecMulVec x f, hmem⟩ s
    rw [hcol] at hm
    have hm' := Submodule.smul_mem (matrixColumnSpan T) (f s)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at hm'
  have hx₀F : x₀ ∈ F := hcol_le_F (hx_in_col x₀ f₀ hf₀_ne hA_T)
  have hx₁F : x₁ ∈ F := hcol_le_F (hx_in_col x₁ f₁ hf₁_ne hB_T)
  have hcol_le_x : matrixColumnSpan T ≤ Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := by
    refine iSup_le fun C => ?_
    rw [range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have hC_sp : C.1 ∈ Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) :=
      hT_span ▸ C.2
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hC_sp
    have hcs : C.1.transpose s = (a * f₀ s) • x₀ + (b * f₁ s) • x₁ := by
      ext j
      have hj := congrFun (congrFun hab j) s
      simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
        Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [← hj]; ring
    change C.1.transpose s ∈ _
    rw [hcs]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hH_le_f : H ≤ Submodule.span K ({f₀, f₁} : Set (Fin 3 → K)) := by
    refine iSup_le fun C => ?_
    rw [range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have hC_sp : C.1 ∈ Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) :=
      hT_span ▸ C.2
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hC_sp
    have hcr : C.1 r = (a * x₀ r) • f₀ + (b * x₁ r) • f₁ := by
      ext j
      have hj := congrFun (congrFun hab r) j
      simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [← hj]; ring
    change C.1 r ∈ _
    rw [hcr]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hcol_gt1 : ¬ finrank K (matrixColumnSpan T) ≤ 1 :=
    alg.eight_plane_shared_image_excluded hl F hF G hG8 hGF
  have hcol2 : finrank K (matrixColumnSpan T) = 2 := by
    have hm := Submodule.finrank_mono hcol_le_F
    omega
  have hli_x : LinearIndependent K ![x₀, x₁] := by
    have hr : Set.range (![x₀, x₁] : Fin 2 → Fin 3 → K) = {x₀, x₁} := by
      ext v; simp [eq_comm, or_comm]
    have h2 : 2 ≤ finrank K (Submodule.span K (Set.range ![x₀, x₁])) := by
      rw [hr]; exact hcol2 ▸ Submodule.finrank_mono hcol_le_x
    have hub : finrank K (Submodule.span K (Set.range ![x₀, x₁])) ≤ 2 :=
      (finrank_range_le_card (R := K) ![x₀, x₁]).trans (by simp)
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_fin]
    change 2 = finrank K (Submodule.span K (Set.range ![x₀, x₁]))
    omega
  have hli_f : LinearIndependent K ![f₀, f₁] := by
    have hr : Set.range (![f₀, f₁] : Fin 2 → Fin 3 → K) = {f₀, f₁} := by
      ext v; simp [eq_comm, or_comm]
    have h2 : 2 ≤ finrank K (Submodule.span K (Set.range ![f₀, f₁])) := by
      rw [hr]; exact hrow2 ▸ Submodule.finrank_mono hH_le_f
    have hub : finrank K (Submodule.span K (Set.range ![f₀, f₁])) ≤ 2 :=
      (finrank_range_le_card (R := K) ![f₀, f₁]).trans (by simp)
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_fin]
    change 2 = finrank K (Submodule.span K (Set.range ![f₀, f₁]))
    omega
  have hF_eq : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := by
    apply (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hx₀F, Set.singleton_subset_iff.mpr hx₁F⟩))
      ?_).symm
    have hr : Set.range (![x₀, x₁] : Fin 2 → Fin 3 → K) = {x₀, x₁} := by ext v; simp [eq_comm, or_comm]
    rw [← hr, finrank_span_eq_card hli_x, Fintype.card_fin, hF]
  have hH_eq : H = Submodule.span K ({f₀, f₁} : Set (Fin 3 → K)) := by
    apply Submodule.eq_of_le_of_finrank_eq hH_le_f
    have hr : Set.range (![f₀, f₁] : Fin 2 → Fin 3 → K) = {f₀, f₁} := by ext v; simp [eq_comm, or_comm]
    rw [hrow2, ← hr, finrank_span_eq_card hli_f, Fintype.card_fin]
  obtain ⟨x'₀, x'₁, hx00, hx01, hx10, hx11⟩ := exists_dual_pair_fin3 x₀ x₁ hli_x
  obtain ⟨z₀, z₁, hzf00, hzf01, hzf10, hzf11⟩ := exists_dual_pair_fin3 f₀ f₁ hli_f
  have horthH : finrank K (coordinateOrthogonal H) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hrow2]
  obtain ⟨z_star, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal H ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horthH; omega)
  have hf0_H : f₀ ∈ H := by rw [hH_eq]; exact Submodule.subset_span (by simp)
  have hf1_H : f₁ ∈ H := by rw [hH_eq]; exact Submodule.subset_span (by simp)
  have hf0z : f₀ ⬝ᵥ z_star = 0 := hz_mem f₀ hf0_H
  have hf1z : f₁ ⬝ᵥ z_star = 0 := hz_mem f₁ hf1_H
  have hCz : ∀ C ∈ T, C *ᵥ z_star = 0 := fun C hC => by
    ext r
    have hrow : C r ∈ H := by
      have hr' : C r ∈ C.vecMulLinear.range := by
        rw [range_vecMulLinear]; exact Submodule.subset_span ⟨r, rfl⟩
      exact (le_iSup (fun D : T => D.1.vecMulLinear.range) ⟨C, hC⟩) hr'
    simpa [Matrix.mulVec] using hz_mem (C r) hrow
  exact ⟨x₀, x₁, x'₀, x'₁, f₀, f₁, z₀, z₁, z_star, hx₀F, hx₁F, hli_x, hF_eq,
    hx00, hx01, hx10, hx11, hli_f, hH_eq,
    by rw [dotProduct_comm, hzf00], by rw [dotProduct_comm, hzf10],
    by rw [dotProduct_comm, hzf01], by rw [dotProduct_comm, hzf11],
    hz_ne, hf0z, hf1z, hCz, hA_T, hB_T, hT_span⟩

end RegularRankOneBasis

end MMRank.ExactAlgorithm
