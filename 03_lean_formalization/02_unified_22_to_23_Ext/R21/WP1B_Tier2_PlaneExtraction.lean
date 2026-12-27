import R21.WP1B_Tier1_And_ZLe2
import R21.WP1B_RankOneInDimFive
import Cap.D4PhysicalCapacityReal
import Cap.W58PlaneCapSevenAndTestExtraction
set_option autoImplicit false




set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open MMRank Matrix Module WP1B
open scoped BigOperators

private abbrev T2Vec (K : Type*) := Fin 3 → K
private abbrev T2Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K

private noncomputable abbrev T2ZSpace {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T2Vec K) :
    Submodule K (I → K) :=
  conductor (R := K) (A := I → K)
    (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))

/-- From `vecMulVec a s ∈ alg.w70K η`, extract the exact `w70TensorWord_mem_E` annihilation
    condition `s ᵥ* B_z(a) = 0` for every `z ∈ ZSpace alg η`. -/
theorem w70_s_kills_of_vecMulVec_mem_w70K
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T2Vec K)
    (a s : T2Vec K) (hmem : (vecMulVec a s : Fin 3 → T2Vec K) ∈ alg.w70K η) :
    ∀ z : T2ZSpace alg η,
      s ᵥ* (alg.secondConductorMatrix (coordinateHyperplane η) z
        (hyperplaneInput η a)).val = 0 := by
  intro z
  have hker : alg.w70Contract η z (vecMulVec a s : Fin 3 → T2Vec K) = 0 := by
    let σ : Fin 3 → T2Vec K := vecMulVec a s
    have hmemσ : σ ∈ ⨅ z' : T2ZSpace alg η, (alg.w70Contract η z').ker := hmem
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hmemσ z)
  let B (j : Fin 3) := (alg.secondConductorMatrix (coordinateHyperplane η) z
    (hyperplaneInput η (Pi.single j 1))).val
  let L := (alg.hyperplaneSecondConductorFamily η z).flip s
  have hLj (j : Fin 3) : s ᵥ* B j = L (Pi.single j 1) := by
    simp [L, B, hyperplaneSecondConductorFamily, secondConductorLinearFamily_apply]
  have hsum_a : ∑ j : Fin 3, a j • Pi.single j (1 : K) = a := by
    ext j; simp [Pi.single_apply]
  have hrow (j : Fin 3) : (vecMulVec a s : Fin 3 → T2Vec K) j = a j • s := by
    funext q; simp [vecMulVec_apply]
  change ∑ j : Fin 3, ((vecMulVec a s : Fin 3 → T2Vec K) j) ᵥ* B j = 0 at hker
  have hLa : L a = 0 := by
    calc L a = L (∑ j : Fin 3, a j • Pi.single j (1 : K)) := by rw [hsum_a]
      _ = ∑ j : Fin 3, a j • L (Pi.single j 1) := by rw [map_sum]; simp_rw [map_smul]
      _ = ∑ j : Fin 3, ((vecMulVec a s : Fin 3 → T2Vec K) j) ᵥ* B j := by
            apply Finset.sum_congr rfl; intro j _
            rw [hrow j, smul_vecMul, hLj j]
      _ = 0 := hker
  simpa [L, hyperplaneSecondConductorFamily, secondConductorLinearFamily_apply] using hLa

/-- At `r = 21` and `z = 2` over `[IsAlgClosed K]`, `alg.w70K η` (`dim 5`) yields a nonzero pure
    tensor `a ⊗ s` whose annihilator plane `F = coordinateHyperplane a` holds `G` with
    `6 ≤ G.ncard ≤ 8` and `∀ v ∈ F, vecMulVec v s ∈ supportedTests G`. -/
theorem w70_plane_and_common_row_of_z_eq_two
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (h : alg.NormalizedHyperplaneCore)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hz2 : finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) = 2) :
    ∃ (F : Submodule K (T2Vec K)) (s : T2Vec K),
      finrank K F = 2 ∧ s ≠ 0 ∧
      let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
      6 ≤ G.ncard ∧ G.ncard ≤ 8 ∧
      (∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G) ∧
      Submodule.span K (alg.U '' G) =
        (matricesInto (S := Fin 3) F).map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
  classical
  obtain ⟨η, hη, hF, hcol⟩ := h.generic_column
  have h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η) := by
    rw [← hF]; exact h.one_mem
  have hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a * b = 0 → a = 0 ∨ b = 0 := by
    rw [← hF]; exact h.restricted_nz
  have hz2' : finrank K (T2ZSpace alg η) = 2 := by
    change finrank K (conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 2
    rwa [← hF]
  have hFη_dim : finrank K (coordinateHyperplane η) = 2 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    rw [Fintype.card_fin] at hh; omega
  let fB := Module.finBasisOfFinrankEq K (coordinateHyperplane η) hFη_dim
  let zB := Module.finBasisOfFinrankEq K (T2ZSpace alg η) hz2'
  have hstrict := alg.w70ActualPhi_rank_strict η hη hl h hF hsquare hz2' zB
  have hK5 : finrank K (alg.w70K η) = 5 :=
    alg.w70K_dim_five_of_strict_ranks η hη h1 hnz fB zB hstrict
  have hZne : conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hz2
    omega
  have hphi := alg.w70_phi_rank_le_five η h hF hsquare hl hZne (fun j => zB j)
  have hXi_surj : Function.Surjective ((w70Xi K).domRestrict (alg.w70E η)) :=
    alg.w70Xi_surjective_of_dim_five η hη h1 hnz hz2' fB zB hK5 hphi
  have hker_le := alg.w70_Xi_ker_restrict_le_Gamma_ker η hη hl hK5 hXi_surj
  -- Extract nonzero rank-1 matrix `vecMulVec a s ∈ alg.w70K η`!
  obtain ⟨a, s, ha0, hs0, has_mem⟩ :=
    WP1B.exists_rank_one_in_dim_five_mat3 (alg.w70K η) (le_of_eq hK5.symm)
  have hkill := alg.w70_s_kills_of_vecMulVec_mem_w70K η a s has_mem
  let F : Submodule K (T2Vec K) := coordinateHyperplane a
  have hFdim : finrank K F = 2 := by
    change finrank K (coordinateHyperplane a) = 2
    have hh := finrank_coordinateHyperplane_add_one a ha0
    rw [Fintype.card_fin] at hh; omega
  let G₀ : Set I := {i : I | a ⬝ᵥ (alg.U i *ᵥ η) = 0}
  -- For every `v ∈ F`, `vecMulVec v s` is supported in `G₀`!
  have hsupp_G0 : ∀ v ∈ F, ∀ i ∉ G₀, alg.toCoefficients.gamma (vecMulVec v s) i = 0 := by
    intro v hv i hi
    have hmemE : w70TensorWord a v s ∈ alg.w70E η := alg.w70TensorWord_mem_E η a v s hkill
    have hXi0 : w70Xi K (w70TensorWord a v s) = 0 := by
      rw [w70Xi_tensor_word]
      have hav : a ⬝ᵥ v = 0 := hv
      rw [hav, zero_smul]
    have hGam0 : alg.w70Gamma η (w70TensorWord a v s) i = 0 :=
      congrFun (hker_le _ hmemE hXi0) i
    rw [w70Gamma_tensor_word] at hGam0
    have hUi_ne : a ⬝ᵥ (alg.U i *ᵥ η) ≠ 0 := hi
    have hsW : s ⬝ᵥ (alg.W i *ᵥ v) = 0 := (mul_eq_zero.mp hGam0).resolve_left hUi_ne
    simpa [Coefficients.gamma, traceCoordinates, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      using hsW
  -- Directly show every `vecMulVec v q` (`v ∈ F`) lies in `span (alg.U '' G₀)`!
  have hF_le_core : F ≤ matrixColumnCore (Submodule.span K (alg.U '' G₀)) := by
    intro v hv q
    obtain ⟨B, hB⟩ := exists_vecMul_eq s hs0 q
    have hmul := alg.mul_mem_span_of_gamma_supported G₀ (vecMulVec v s) (hsupp_G0 v hv) B
    simpa only [vecMulVec_mul, hB] using hmul
  -- Show `matrixColumnCore (span (alg.U '' G₀)) ≤ F` via evaluation at `η`!
  have heval_le : (Submodule.span K (alg.U '' G₀)).map (Matrix.mulVecBilin K K |>.flip η) ≤ F := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hi
  have hcore_eq : matrixColumnCore (Submodule.span K (alg.U '' G₀)) = F :=
    le_antisymm ((matrixColumnCore_le_evaluation _ η hη).trans heval_le) hF_le_core
  -- By `hcol : MatrixColumnGeneric alg.U η`, every `i ∈ G₀` has `(alg.U i)ᵀ ∈ matricesInto F`!
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  have hG0_eq_G : G₀ = G := by
    ext i; constructor
    · intro hi
      change (alg.U i).transpose ∈ matricesInto (S := Fin 3) F
      apply (mem_matricesInto F _).mpr
      rintro _ ⟨x, rfl⟩
      have hUi_mem : alg.U i *ᵥ η ∈ matrixColumnCore (Submodule.span K (alg.U '' G₀)) := by
        rw [hcore_eq]; exact hi
      have hgen := hcol G₀ i hi hUi_mem x
      rw [hcore_eq] at hgen
      simpa only [Matrix.vecMulLinear_apply, vecMul_transpose] using hgen
    · intro hi
      have hcol_mem : alg.U i *ᵥ η ∈ F := by
        have hm := (mem_matricesInto F _).mp hi (show (alg.U i).transpose.vecMulLinear η ∈
          (alg.U i).transpose.vecMulLinear.range from ⟨η, rfl⟩)
        simpa only [Matrix.vecMulLinear_apply, vecMul_transpose] using hm
      exact hcol_mem
  have hspan_eq : Submodule.span K (alg.U '' G) =
      (matricesInto (S := Fin 3) F).map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨(alg.U i).transpose, hi, Matrix.transpose_transpose _⟩
    · rw [← hG0_eq_G]
      exact matricesColumns_le_of_le_core _ F hcore_eq.symm.le
  have hG_ge6 : 6 ≤ G.ncard := by
    have hsp6 : finrank K (Submodule.span K (alg.U '' G)) = 6 := by
      rw [hspan_eq, LinearEquiv.finrank_map_eq, finrank_matricesInto, Fintype.card_fin, hFdim]
    have hle : finrank K (Submodule.span K (alg.U '' G)) ≤ G.ncard := by
      have h1 : Submodule.span K (alg.U '' G) = Submodule.span K (Set.range (fun i : G => alg.U i.1)) := by
        congr 1; ext M; exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩⟩
      rw [h1, ← Set.fintypeCard_eq_ncard G]
      exact finrank_range_le_card (R := K) (fun i : G => alg.U i.1)
    omega
  have hG_le8 : G.ncard ≤ 8 := alg.plane_card_le_eight_unconditional hl F hFdim
  have hsupp_G : ∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G := by
    intro v hv
    rw [Coefficients.mem_supportedTests]
    intro i hi
    exact hsupp_G0 v hv i (hG0_eq_G.symm ▸ hi)
  exact ⟨F, s, hFdim, hs0, hG_ge6, hG_le8, hsupp_G, hspan_eq⟩

/-- **Unconditional `|G| = 6` Kill** (`W74 §A` L33):
    If `|G| = 6`, `{alg.U i : i ∈ G}` is a basis of `F ⊗ Q*`, forcing every `alg.V i` (`i ∈ G`)
    into the physical row line `fixedRowSpace s`, giving `6 ≤ 4` via `row_class_card_le_four_at_twenty_one`! -/
theorem w70_card_G_eq_six_contradiction
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (T2Vec K)) (hF : finrank K F = 2)
    (s : T2Vec K) (hs0 : s ≠ 0)
    (G : Set I) (hG6 : G.ncard = 6)
    (hsupp : ∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G)
    (hspan : Submodule.span K (alg.U '' G) =
      (matricesInto (S := Fin 3) F).map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap) :
    False := by
  classical
  have hsp6 : finrank K (Submodule.span K (alg.U '' G)) = 6 := by
    rw [hspan, LinearEquiv.finrank_map_eq, finrank_matricesInto, Fintype.card_fin, hF]
  have hcardG : Fintype.card G = 6 := by rw [Set.fintypeCard_eq_ncard, hG6]
  have hrange : Submodule.span K (Set.range (fun i : G => alg.U i.1)) =
      Submodule.span K (alg.U '' G) := by
    congr 1; ext M; exact ⟨fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  have hkerU_bot : (Fintype.linearCombination K (fun i : G => alg.U i.1)).ker = ⊥ := by
    have hr : (Fintype.linearCombination K (fun i : G => alg.U i.1)).range =
        Submodule.span K (alg.U '' G) := by
      rw [Fintype.range_linearCombination, hrange]
    have hrn := (Fintype.linearCombination K (fun i : G => alg.U i.1)).finrank_range_add_finrank_ker
    rw [hr, hsp6, Module.finrank_fintype_fun_eq_card, hcardG] at hrn
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hU_indep : ∀ c : G → K, (∑ i : G, c i • alg.U i.1) = 0 → ∀ i : G, c i = 0 := by
    intro c hc i
    have hmem : c ∈ (Fintype.linearCombination K (fun j : G => alg.U j.1)).ker := hc
    rw [hkerU_bot] at hmem
    exact congrFun hmem i
  -- Every `i ∈ G` is observed by some `vecMulVec v s` (`v ∈ F`), else `G \ {i}` spans 6D `F ⊗ Q*`!
  have hobs : ∀ i : G, ∃ v ∈ F, alg.toCoefficients.gamma (vecMulVec v s) i.1 ≠ 0 := by
    intro i₀
    by_contra! hall
    let G' : Set I := G \ {i₀.1}
    have hle : Submodule.span K (alg.U '' G) ≤ Submodule.span K (alg.U '' G') := by
      rw [hspan]
      apply matricesColumns_le_of_le_core
      intro v hv q
      obtain ⟨B, hB⟩ := exists_vecMul_eq s hs0 q
      have hsupp' : ∀ j ∉ G', alg.toCoefficients.gamma (vecMulVec v s) j = 0 := by
        intro j hj
        by_cases hjG : j ∈ G
        · have hj_eq : j = i₀.1 := by
            by_contra hne; exact hj ⟨hjG, hne⟩
          rw [hj_eq]; exact hall v hv
        · exact (Coefficients.mem_supportedTests _ _ _).mp (hsupp v hv) j hjG
      have hmul := alg.mul_mem_span_of_gamma_supported G' (vecMulVec v s) hsupp' B
      simpa only [vecMulVec_mul, hB] using hmul
    have hdim_le : finrank K (Submodule.span K (alg.U '' G')) ≤ G'.ncard := by
      have h1 : Submodule.span K (alg.U '' G') = Submodule.span K (Set.range (fun j : G' => alg.U j.1)) := by
        congr 1; ext M; exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩, fun ⟨⟨j, hj⟩, h⟩ => ⟨j, hj, h⟩⟩
      rw [h1, ← Set.fintypeCard_eq_ncard G']
      exact finrank_range_le_card (R := K) (fun j : G' => alg.U j.1)
    have hG'5 : G'.ncard = 5 := by
      dsimp only [G']
      rw [Set.ncard_diff_singleton_of_mem i₀.2, hG6]
    have h6le5 := (Submodule.finrank_mono hle).trans hdim_le
    rw [hsp6, hG'5] at h6le5
    omega
  -- For EVERY `i ∈ G`, every `B` with `s ᵥ* B = 0` gives `trace (alg.V i * B) = 0`,
  -- hence every row of `alg.V i` lies in `K s` (`alg.V i ∈ matricesInto (span K {s})`)!
  have hV_line : ∀ i ∈ G, alg.V i ∈ matricesInto (S := Fin 3) (Submodule.span K {s}) := by
    intro i hiG
    obtain ⟨v, hvF, hgam_ne⟩ := hobs ⟨i, hiG⟩
    have hkillB (B : T2Mat K) (hBs : s ᵥ* B = 0) : trace (alg.V i * B) = 0 := by
      have hrot := alg.rotate.exact_formula B (vecMulVec v s)
      change vecMulVec v s * B =
        ∑ j : I, (trace (alg.V j * B) * alg.toCoefficients.gamma (vecMulVec v s) j) • alg.U j at hrot
      rw [vecMulVec_mul, hBs, show vecMulVec v (0 : T2Vec K) = 0 from by ext r c; simp [vecMulVec]] at hrot
      have hsumG : (∑ j : G, (trace (alg.V j.1 * B) * alg.toCoefficients.gamma (vecMulVec v s) j.1) • alg.U j.1) = 0 := by
        rw [← hrot.symm]
        symm
        apply Finset.sum_congr_set G _ _ (fun _ _ => rfl)
        intro j hj
        rw [(Coefficients.mem_supportedTests _ _ _).mp (hsupp v hvF) j hj, mul_zero, zero_smul]
      have hci := hU_indep _ hsumG ⟨i, hiG⟩
      exact (mul_eq_zero.mp hci).resolve_right hgam_ne
    -- Every row `alg.V i q` annihilates `coordinateHyperplane s`, hence lies in `span K {s}`!
    have hrow_mem (q : Fin 3) : alg.V i q ∈ Submodule.span K {s} := by
      have horth : alg.V i q ∈ coordinateOrthogonal (coordinateHyperplane s) := by
        intro w hw
        have hBs : s ᵥ* vecMulVec w (Pi.single q 1) = 0 := by
          rw [vecMul_vecMulVec, show s ⬝ᵥ w = 0 from hw, zero_smul]
        have htr := hkillB (vecMulVec w (Pi.single q 1)) hBs
        have hcalc : trace (alg.V i * vecMulVec w (Pi.single q 1)) = w ⬝ᵥ alg.V i q := by
          rw [mul_vecMulVec, trace_vecMulVec, dotProduct_single, mul_one, Matrix.mulVec, dotProduct_comm]
        rw [hcalc] at htr
        simpa [dotProduct_comm] using htr
      have hsp_le : Submodule.span K {s} ≤ coordinateOrthogonal (coordinateHyperplane s) := by
        rw [Submodule.span_singleton_le_iff_mem]
        intro w hw; change w ⬝ᵥ s = 0; rw [dotProduct_comm]; exact hw
      have hsp_eq : Submodule.span K {s} = coordinateOrthogonal (coordinateHyperplane s) := by
        apply Submodule.eq_of_le_of_finrank_eq hsp_le
        have h1 := finrank_coordinateHyperplane_add_one s hs0
        rw [Fintype.card_fin] at h1
        rw [finrank_span_singleton hs0, finrank_coordinateOrthogonal, Fintype.card_fin]
        omega
      rwa [hsp_eq]
    apply (mem_matricesInto (Submodule.span K {s}) (alg.V i)).mpr
    rintro _ ⟨x, rfl⟩
    have hx : (alg.V i).vecMulLinear x = ∑ q : Fin 3, x q • alg.V i q := by
      ext k; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hx]
    exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ (x q) (hrow_mem q))
  have hle4 := alg.rotate.row_class_card_le_four_at_twenty_one rfl rfl rfl hl s hs0 G hV_line
  omega

/-- **Master `WP1B-Tier2` Plane Extraction Theorem**:
    At `r = 21` and `z = 2` over `[IsAlgClosed K]`, there exists a `2`-D column plane `F` and
    nonzero `s : Fin 3 → K` such that `G = {i | (alg.U i)ᵀ ∈ matricesInto F}` has
    `G.ncard = 7 ∨ G.ncard = 8`, `finrank K (alg.toCoefficients.supportedTests G) = 2`,
    and `∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G`! -/
theorem w70_z_eq_two_forces_common_row_plane_7_or_8
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (h : alg.NormalizedHyperplaneCore)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hz2 : finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) = 2) :
    ∃ (F : Submodule K (T2Vec K)) (s : T2Vec K),
      finrank K F = 2 ∧ s ≠ 0 ∧
      let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
      (G.ncard = 7 ∨ G.ncard = 8) ∧
      finrank K (alg.toCoefficients.supportedTests G) = 2 ∧
      (∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G) := by
  obtain ⟨F, s, hF, hs0, hge6, hle8, hsupp, hspan⟩ :=
    alg.w70_plane_and_common_row_of_z_eq_two hl h hsquare hz2
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  change 6 ≤ G.ncard at hge6
  change G.ncard ≤ 8 at hle8
  have hne6 : G.ncard ≠ 6 := fun h6 =>
    alg.w70_card_G_eq_six_contradiction hl F hF s hs0 G h6 hsupp hspan
  have h78 : G.ncard = 7 ∨ G.ncard = 8 := by omega
  have hdim_ge2 : 2 ≤ finrank K (alg.toCoefficients.supportedTests G) := by
    let φ : F →ₗ[K] alg.toCoefficients.supportedTests G := {
      toFun := fun v => ⟨vecMulVec v.1 s, hsupp v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (add_vecMulVec u.1 v.1 s)
      map_smul' := fun c v => Subtype.ext (smul_vecMulVec c v.1 s) }
    have hinj : Function.Injective φ := by
      intro u v huv
      apply Subtype.ext
      have hmat : vecMulVec u.1 s = vecMulVec v.1 s := congrArg Subtype.val huv
      obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := Function.ne_iff.mp hs0
      ext j
      have hj := congrFun (congrFun hmat j) k
      exact mul_right_cancel₀ hk hj
    have hm := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [hF] at hm
  have hT2 : finrank K (alg.toCoefficients.supportedTests G) = 2 := by
    rcases h78 with h7 | h8
    · rcases alg.seven_plane_supportedTests_dim_range hl F hF G h7 (fun _ hi => hi) with h1 | h2
      · omega
      · exact h2
    · exact alg.plane_supportedTests_dim_eq_two_of_card_eq_eight hl F hF G h8 (fun _ hi => hi)
  exact ⟨F, s, hF, hs0, h78, hT2, hsupp⟩

#print axioms w70_s_kills_of_vecMulVec_mem_w70K
#print axioms w70_plane_and_common_row_of_z_eq_two
#print axioms w70_card_G_eq_six_contradiction
#print axioms w70_z_eq_two_forces_common_row_plane_7_or_8

end MMRank.ExactAlgorithm
