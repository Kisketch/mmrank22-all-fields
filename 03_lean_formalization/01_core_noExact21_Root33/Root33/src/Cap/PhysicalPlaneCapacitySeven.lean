import Cap.EightPlaneBaseChange
import Cap.EightPlaneLeaf1AndLeaf3Actual

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe u v

/-- Explicit record isolating ONLY the remaining `13`-term exterior-group subcases over an
    algebraically closed field `L` after discharging `≤ 8` (`W64.plane_card_le_eight_ep`),
    `dim(matrixColumnSpan) = 2` (`eight_plane_shared_image_excluded`),
    `p = 8, δ = 0` (`eight_plane_p8_delta_zero_excluded`),
    `p = 7, δ ≥ 1` & `S₀ = 0` (`eight_plane_p7_delta_pos_excluded`, `eight_plane_p7_S0_zero_excluded`),
    `p = 7` two-row `m = 2` & `m = 3` (`RT-P02`) reductions to `p' ≤ 6`, and
    `p = 6` `3 + 3` physical-atom + active hidden `z_*`-axis extraction
    (`eight_plane_p6_atoms_and_hidden_axis_actual`). -/
structure RemainingEightPlaneExteriorSubleaves
    (L : Type u) [Field L] [IsAlgClosed L]
    (I : Type v) [Fintype I] : Prop where
  /-- Common-row `dim(supportedTestImage G) ≤ 1` (`T = F ⊗ L f`) `13`-term `4`-group closure (`eight_plane_common_row.md`),
      needed only at `p ∈ {7, 8}` since `six_visible_forces_row_dimension_two` already excludes it at `p ≤ 6`. -/
  common_row_excluded :
    ∀ (alg : ExactAlgorithm L (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (F : Submodule L (Fin 3 → L)), finrank L F = 2 →
      ∀ (G : Set I), G.ncard = 8 →
        (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) →
        finrank L (alg.toCoefficients.supportedTestImage G) ≤ 1 → False
  /-- Leaf 3 (`p = 6`) `13`-term `4 × (2, 1)` exterior-group closure (`eight_plane_six_collinear_axes.md` &
      `eight_plane_six_independent_axes.md`) on the unconditionally extracted `3 + 3` physical atoms
      and active hidden `z_*`-axis (`∃ h ∈ G \ visibleTestLabels G, alg.V h *ᵥ z_star ≠ 0`). -/
  p6_exterior_four_groups_excluded :
    ∀ (alg : ExactAlgorithm L (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (F : Submodule L (Fin 3 → L)), finrank L F = 2 →
      ∀ (G : Set I), G.ncard = 8 →
        (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) →
        (alg.visibleTestLabels G).ncard = 6 →
        finrank L (alg.toCoefficients.supportedTestImage G) = 2 →
        finrank L (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 →
        (∀ (A B : Matrix (Fin 3) (Fin 3) L) (z_star : Fin 3 → L),
          A ∈ alg.toCoefficients.supportedTests G →
          B ∈ alg.toCoefficients.supportedTests G →
          LinearIndependent L ![A, B] →
          alg.toCoefficients.supportedTests G = Submodule.span L {A, B} →
          alg.ThreeTermPhysicalAtom A → alg.ThreeTermPhysicalAtom B →
          {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 →
          {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 →
          Disjoint {i | alg.toCoefficients.gamma A i ≠ 0} {i | alg.toCoefficients.gamma B i ≠ 0} →
          z_star ≠ 0 →
          (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) →
          (∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0) →
          (∃ h ∈ G \ alg.visibleTestLabels G, alg.V h *ᵥ z_star ≠ 0) → False)
  /-- Leaf 1 (`p = 8, dim H = 2, δ ≥ 1`) `13`-term exterior-group closure for `(4, 4)` pure rows (`S₀ = 0`)
      and `(δ = 1, finrank S₀.range = 1)` (`eight_plane_pure_rows_exclusion.md` & `eight_plane_full_visibility.md`). -/
  p8_delta_pos_exterior_excluded :
    ∀ (alg : ExactAlgorithm L (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (F : Submodule L (Fin 3 → L)), finrank L F = 2 →
      ∀ (G : Set I), G.ncard = 8 →
        (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) →
        (alg.visibleTestLabels G).ncard = 8 →
        finrank L (alg.toCoefficients.supportedTestImage G) = 2 →
        finrank L (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 → False
  /-- Leaf 2 (`p = 7, dim H = 2, δ = 0, finrank S₀.range = 1`) single-row defect `13`-term exterior-group
      closure (`eight_plane_seven_single_row_defect.md`, after `δ ≥ 1`, `S₀ = 0`, and two-row `m ∈ {2, 3}`
      are already unconditionally closed/reduced to `p' ≤ 6`). -/
  p7_delta_zero_rk1_exterior_excluded :
    ∀ (alg : ExactAlgorithm L (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (F : Submodule L (Fin 3 → L)), finrank L F = 2 →
      ∀ (G : Set I), G.ncard = 8 →
        (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) →
        (alg.visibleTestLabels G).ncard = 7 →
        finrank L (alg.toCoefficients.supportedTestImage G) = 2 →
        finrank L (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 →
        (∀ z_star : Fin 3 → L, z_star ≠ 0 →
          (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) →
          ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0) → False

/-- **Algebraically Closed `≤ 7` Physical Column-Plane Capacity Splice Theorem**:
    Combines unconditional `plane_card_le_eight_ep`, `eight_plane_shared_image_excluded`,
    `eight_plane_p7_delta_pos_excluded`, `eight_plane_p6_atoms_and_hidden_axis_actual`, and
    `W58.seven_plane_column_capacity_le_seven_of_subcases_ep` with `RemainingEightPlaneExteriorSubleaves`. -/
theorem physicalPlaneCapacitySeven_algClosed_of_exterior_subleaves
    {L : Type u} [Field L] [IsAlgClosed L]
    {I : Type v} [Fintype I]
    [UpstreamW64Capacities L I]
    (hrem : RemainingEightPlaneExteriorSubleaves L I)
    (alg : ExactAlgorithm L (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule L (Fin 3 → L)) (hF : finrank L F = 2) :
    {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 := by
  have hcap8 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 8 :=
    plane_card_le_eight_ep alg hl F hF
  refine alg.seven_plane_column_capacity_le_seven_of_subcases_ep hl F hF hcap8 ?_ ?_ ?_
  · -- Leaf 1 (`p = 8`):
    intro G hG8 hGF hv8
    obtain ⟨_, hH_le2, _, _, _, hcol_le2, _⟩ := alg.eight_labels_actual_tests_and_axis hl F hF G hG8 hGF
    have hcol_not1 : ¬ finrank L (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 1 :=
      alg.eight_plane_shared_image_excluded hl F hF G hG8 hGF
    have hcol2 : finrank L (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 := by omega
    by_cases hH1 : finrank L (alg.toCoefficients.supportedTestImage G) ≤ 1
    · exact hrem.common_row_excluded alg hl F hF G hG8 hGF hH1
    · have hH2 : finrank L (alg.toCoefficients.supportedTestImage G) = 2 := by omega
      exact hrem.p8_delta_pos_exterior_excluded alg hl F hF G hG8 hGF hv8 hH2 hcol2
  · -- Leaf 2 (`p = 7`):
    intro G hG8 hGF hv7
    obtain ⟨_, hH_le2, _, _, _, hcol_le2, _⟩ := alg.eight_labels_actual_tests_and_axis hl F hF G hG8 hGF
    have hcol_not1 : ¬ finrank L (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 1 :=
      alg.eight_plane_shared_image_excluded hl F hF G hG8 hGF
    have hcol2 : finrank L (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 := by omega
    by_cases hH1 : finrank L (alg.toCoefficients.supportedTestImage G) ≤ 1
    · exact hrem.common_row_excluded alg hl F hF G hG8 hGF hH1
    · have hH2 : finrank L (alg.toCoefficients.supportedTestImage G) = 2 := by omega
      by_cases hδ_all_pos : ∀ z_star : Fin 3 → L, z_star ≠ 0 →
          (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) →
          1 ≤ finrank L (Submodule.span L
            (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z_star))
      · exact alg.eight_plane_p7_delta_pos_excluded hl F hF G hG8 hGF hv7 hH2 hδ_all_pos
      · have hδ0 : ∀ z_star : Fin 3 → L, z_star ≠ 0 →
            (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) →
            ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0 := by
          obtain ⟨z₀_star, hz₀_ne, hz₀_ker, hnot1⟩ :
              ∃ z_star : Fin 3 → L, z_star ≠ 0 ∧
                (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) ∧
                ¬ 1 ≤ finrank L (Submodule.span L
                  (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z_star)) := by
            by_contra hall
            apply hδ_all_pos
            intro z hz hker
            exact Classical.not_not.mp fun hn => hall ⟨z, hz, hker, hn⟩
          have hbot0 : Submodule.span L
              (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z₀_star) = ⊥ :=
            Submodule.finrank_eq_zero.mp (by omega)
          have hzero0 : ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z₀_star = 0 := fun i hi =>
            (Submodule.mem_bot L).mp (hbot0 ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
          -- Every common right-kernel vector `z_star` of `2`-dimensional `supportedTestImage G` lies in `span {z₀_star}`:
          have horth1 : finrank L (coordinateOrthogonal (alg.toCoefficients.supportedTestImage G)) = 1 := by
            rw [finrank_coordinateOrthogonal, Fintype.card_fin, hH2]
          have hmem_orth : ∀ z : Fin 3 → L,
              (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0) →
              z ∈ coordinateOrthogonal (alg.toCoefficients.supportedTestImage G) := fun z hker_z w hw => by
            let dotZ : (Fin 3 → L) →ₗ[L] L :=
              { toFun := fun v => v ⬝ᵥ z
                map_add' := fun a b => add_dotProduct a b z
                map_smul' := fun c a => smul_dotProduct c a z }
            have hle : alg.toCoefficients.supportedTestImage G ≤ dotZ.ker := by
              dsimp only [Coefficients.supportedTestImage]
              refine iSup_le fun C => ?_
              rw [range_vecMulLinear, Submodule.span_le]
              rintro _ ⟨r, rfl⟩
              rw [SetLike.mem_coe, LinearMap.mem_ker]
              have hCz := congrFun (hker_z C.1 C.2) r
              simpa [dotZ, Matrix.mulVec, dotProduct] using hCz
            exact LinearMap.mem_ker.mp (hle hw)
          have hz₀_orth := hmem_orth z₀_star hz₀_ker
          intro z_star _ hker_z
          have hz_orth := hmem_orth z_star hker_z
          rw [eq_span_singleton_of_mem_of_finrank_eq_one horth1 hz₀_orth hz₀_ne] at hz_orth
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_orth
          intro i hi
          have hsm : alg.V i *ᵥ (c • z₀_star) = c • (alg.V i *ᵥ z₀_star) := by
            ext r; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
          rw [hsm, hzero0 i hi, smul_zero]
        exact hrem.p7_delta_zero_rk1_exterior_excluded alg hl F hF G hG8 hGF hv7 hH2 hcol2 hδ0
  · -- Leaf 3 (`p = 6`):
    intro G hG8 hGF hv6 _
    obtain ⟨hH2, hcol2, _, _, A, B, z_star, hA_T, hB_T, _, _, hli_AB, hT_span, hAtomA, hAtomB,
      hcA, hcB, hdisj, _, hz_ne, hall_z, hvis_kill, hhid_active⟩ :=
      alg.eight_plane_p6_atoms_and_hidden_axis_actual hl F hF G hG8 hGF hv6.le
    exact hrem.p6_exterior_four_groups_excluded alg hl F hF G hG8 hGF hv6 hH2 hcol2
      A B z_star hA_T hB_T hli_AB hT_span hAtomA hAtomB hcA hcB hdisj hz_ne hall_z hvis_kill hhid_active

/-- **Arbitrary-Field `[Field K]` `PhysicalPlaneCapacitySeven` Across All Characteristics (`0`, `2`, `3`, `p`)
    and All `6` Physical Plane Orientations + `≥ 14` Covector Contraction Bound**:
    Transfers `physicalPlaneCapacitySeven_algClosed_of_exterior_subleaves` from `AlgebraicClosure K`
    to any `[Field K]` (`K : Type u`) via `EightPlaneBaseChange.column_plane_card_le_seven_of_algClosed`. -/
theorem physicalPlaneCapacitySeven_of_exterior_subleaves
    {K : Type u} [Field K]
    {I : Type v} [Fintype I]
    (hw64 : ∀ (L : Type u) [Field L] [IsAlgClosed L], UpstreamW64Capacities L I)
    (hrem : ∀ (L : Type u) [Field L] [IsAlgClosed L], RemainingEightPlaneExteriorSubleaves L I)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) :
    (∀ F : Submodule K (Fin 3 → K), finrank K F = 2 →
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | alg.U i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | (alg.V i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | alg.V i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | (alg.W i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 ∧
      {i : I | alg.W i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7) ∧
    (∀ x : Fin 3 → K, x ≠ 0 → 14 ≤ {i : I | x ᵥ* alg.U i ≠ 0}.ncard) := by
  have hcol_all : ∀ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (E : Submodule K (Fin 3 → K)), finrank K E = 2 →
        {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) E}.ncard ≤ 7 :=
    fun alg' hl' E hE =>
      column_plane_card_le_seven_of_algClosed
        (fun L _ _ algL hlL FL hFL =>
          letI : UpstreamW64Capacities L I := hw64 L
          physicalPlaneCapacitySeven_algClosed_of_exterior_subleaves (hrem L) algL hlL FL hFL)
        alg' hl' E hE
  refine ⟨fun F hF => ⟨hcol_all alg hl F hF,
      row_plane_U_card_le_seven_of_col_cap hcol_all alg hl F hF,
      col_plane_V_card_le_seven_of_col_cap hcol_all alg hl F hF,
      row_plane_V_card_le_seven_of_col_cap hcol_all alg hl F hF,
      col_plane_W_card_le_seven_of_col_cap hcol_all alg hl F hF,
      row_plane_W_card_le_seven_of_col_cap hcol_all alg hl F hF⟩,
    fun x hx => fourteen_le_vecMul_U_ne_zero_of_col_cap hcol_all alg hl x hx⟩

end MMRank.ExactAlgorithm
