import Cap.W63PlaneCapDimNineAux

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section NinePlaneTestDimThree

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Arbitrary-`[Field K]` `plane_support_bound.md` equality case: at length `21`, any `9`-label
    `2`-D physical column plane `F` satisfies `finrank K (alg.toCoefficients.supportedTests G) = 3`.
    Unconditionally discharges `h9_dim3` in `W60`/`W62`. -/
theorem nine_plane_supportedTests_dim_eq_three
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hG9 : G.ncard = 9) :
    finrank K (alg.toCoefficients.supportedTests G) = 3 := by
  classical
  let T := alg.toCoefficients.supportedTests G
  have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
  simp only [Fintype.card_fin, hl, hF, hG9] at he
  have hT_ge3 : 3 ≤ finrank K T := by change 9 + 9 + 6 ≤ 21 + finrank K T at he; omega
  by_contra hne3
  exact nine_plane_dim_le_three_aux_w63 alg F hF G hG hG9 (by omega)

/-- Arbitrary-`[Field K]` `plane_support_bound.md` line 36: when `G` lies in a `2`-D plane `F`
    and `dim (supportedTests G) = 3`, `h := dim (supportedTestImage G) ∈ {2, 3}`. -/
theorem nine_plane_supportedTestImage_dim_two_or_three
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3) :
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 ∨
      finrank K (alg.toCoefficients.supportedTestImage G) = 3 := by
  have hc := alg.supportedTests_capacity F G hG
  rw [hT3, hF] at hc
  have hle3 : finrank K (alg.toCoefficients.supportedTestImage G) ≤ 3 := by
    have := Submodule.finrank_le (alg.toCoefficients.supportedTestImage G)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  omega

end NinePlaneTestDimThree

section NinePlaneH3SaturationAndThreeAtoms

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private def evalMulVecW63 {K : Type uK} [Field K] (z : Fin 3 → K) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) where
  toFun C := C *ᵥ z
  map_add' C₁ C₂ := Matrix.add_mulVec C₁ C₂ z
  map_smul' r C := Matrix.smul_mulVec r C z

/-- Arbitrary-`[Field K]` `plane_support_bound.md` lines 38–41 (`h = 3` saturation & dual rank `= 1`):
    when `|G| = 9`, `dim T_G = 3`, and `h = finrank (supportedTestImage G) = 3`:
    1. `finrank K (span (V '' G)) = 9` (`B`-mode saturation) and `LinearIndependent K (fun i : G => alg.V i.1)`;
    2. dual `B_vee : G → Matrix (Fin 3) (Fin 3) K` satisfies `trace (V_j * B_vee i) = δ_{j,i}`,
       `C * B_vee i = trace (W_i * C) • U_i` (`∀ C ∈ T_G`), `alg.U i ≠ 0`, `∃ C ∈ T_G, gamma C i ≠ 0`,
       and **`finrank K (B_vee i).mulVecLin.range = 1`** (`rank (B_vee i) = 1`) for every `i : G`. -/
theorem nine_plane_h3_saturation_and_dual_rank_one
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hG9 : G.ncard = 9) (hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3)
    (hH3 : finrank K (alg.toCoefficients.supportedTestImage G) = 3) :
    finrank K (Submodule.span K (alg.V '' G)) = 9 ∧
      LinearIndependent K (fun i : G => alg.V i.1) ∧
      ∃ B_vee : G → Matrix (Fin 3) (Fin 3) K,
        LinearIndependent K B_vee ∧
        (∀ i j : G, trace (alg.V j.1 * B_vee i) = if j = i then 1 else 0) ∧
        (∀ C ∈ alg.toCoefficients.supportedTests G, ∀ i : G,
          C * B_vee i = trace (alg.W i.1 * C) • alg.U i.1) ∧
        (∀ i : G, (∃ C ∈ alg.toCoefficients.supportedTests G, trace (alg.W i.1 * C) ≠ 0) ∧
          alg.U i.1 ≠ 0 ∧ finrank K (B_vee i).mulVecLin.range = 1) :=
  nine_plane_h3_saturation_aux_w63 alg F hF G hG hG9 hT3 hH3

/-- Arbitrary-`[Field K]` `plane_support_bound.md` lines 42–51 (`h = 3` trichotomy & `Thm 59.5` reduction):
    at `|G| = 9, dim T_G = 3, h = 3`, extracts `3` lines `ℓ : Fin 3 → Submodule K (Fin 3 → K)` inside `F`,
    unconditionally excludes `ℓ_0 = ℓ_1 = ℓ_2` and `(2 same, 1 diff)` via `p0_vecMulVec_line_capacity_le_four`
    (`9 ≤ 4` / `6 ≤ 4`), and reduces the sole surviving `3`-distinct-line case (`3` disjoint strict
    `3`-term collinear physical atoms) directly to `r21_round59_3col_440_330_b0.md` `Thm 59.5`. -/
theorem nine_plane_h3_three_line_decomposition_and_exclusion
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hG9 : G.ncard = 9) (hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3)
    (hH3 : finrank K (alg.toCoefficients.supportedTestImage G) = 3)
    (h_thm59_5 :
      ∀ (G_part : Fin 3 → Set I) (C_atom : Fin 3 → Matrix (Fin 3) (Fin 3) K) (x_dir : Fin 3 → Fin 3 → K),
        (∀ k, G_part k ⊆ G) →
        (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (G_part k₁) (G_part k₂)) →
        (∀ k, (G_part k).ncard = 3) →
        (∀ k, C_atom k ∈ alg.toCoefficients.supportedTests G) →
        LinearIndependent K C_atom →
        (∀ k, {i | alg.toCoefficients.gamma (C_atom k) i ≠ 0} = G_part k) →
        (∀ k, alg.ThreeTermPhysicalAtom (C_atom k)) →
        (∀ k, x_dir k ≠ 0 ∧ x_dir k ∈ F) →
        (∀ k₁ k₂, k₁ ≠ k₂ → Submodule.span K {x_dir k₁} ≠ Submodule.span K {x_dir k₂}) →
        (∀ k, ∀ i ∈ G_part k, ∃ y : Fin 3 → K, alg.U i = vecMulVec (x_dir k) y) →
        False) :
    False := by
  classical
  let T := alg.toCoefficients.supportedTests G
  obtain ⟨_, _, B_vee, hBvee_li, _, hCB, hvis_rk⟩ :=
    alg.nine_plane_h3_saturation_and_dual_rank_one F hF G hG hG9 hT3 hH3
  choose z_dir y_dir hz_ne hy_ne hB_vec using fun i : G =>
    rank_one_matrix_eq_vecMulVec_w63 (B_vee i) (hvis_rk i).2.2
  have hz_top : Submodule.span K (Set.range z_dir) = ⊤ := by
    by_contra hnt
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnt)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
    have hle6 := linearIndependent_subset_matricesInto_card_le_w63 B_vee hBvee_li Set.univ
      (Submodule.span K (Set.range z_dir)) (fun i _ => by
        rw [hB_vec i, transpose_vecMulVec, mem_matricesInto]; rintro _ ⟨v, rfl⟩
        change v ᵥ* vecMulVec (y_dir i) (z_dir i) ∈ _
        have hvv : v ᵥ* vecMulVec (y_dir i) (z_dir i) = (v ⬝ᵥ y_dir i) • z_dir i := by
          ext r; simp [Matrix.vecMul, vecMulVec, dotProduct, Finset.sum_mul, mul_assoc]
        rw [hvv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, hG9] at hle6; omega
  obtain ⟨idx, hidx_li⟩ := span_three_top_pick_basis_w63 z_dir hz_top
  let z : Fin 3 → (Fin 3 → K) := fun k => z_dir (idx k)
  have hz_span : Submodule.span K (Set.range z) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hidx_li, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let bZ : Basis (Fin 3) K (Fin 3 → K) := Basis.mk hidx_li (le_of_eq hz_span.symm)
  let ℓ : Fin 3 → Submodule K (Fin 3 → K) := fun k =>
    ((evalMulVecW63 (z k)).domRestrict T).range
  have hℓ_leF : ∀ k, ℓ k ≤ F := fun k _ ⟨C, hC⟩ => by
    rw [← hC]
    have hc := (mem_matricesInto F _).mp (alg.supportedTests_columns F G hG C)
    change C.1.transpose.vecMulLinear.range ≤ F at hc
    have hsum : C.1 *ᵥ (z k) = ∑ s : Fin 3, (z k s) • C.1.transpose s := by
      ext p; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [show ((evalMulVecW63 (z k)).domRestrict T) C = C.1 *ᵥ (z k) from rfl, hsum]
    exact F.sum_mem (fun s _ => F.smul_mem _ (hc (by rw [range_vecMulLinear]; exact Submodule.subset_span (Set.mem_range_self s))))
  have hmap_dim1 : ∀ i : G, finrank K ((evalMulVecW63 (z_dir i)).domRestrict T).range = 1 := fun i => by
    obtain ⟨C₀, hC₀T, hC₀w⟩ := (hvis_rk i).1
    have hUne := (hvis_rk i).2.1
    obtain ⟨v, hv⟩ := exists_dotProduct_eq_one (y_dir i) (hy_ne i)
    have heq_img : ∀ C ∈ T, C *ᵥ (z_dir i) = trace (alg.W i.1 * C) • (alg.U i.1 *ᵥ v) := fun C hCT => by
      have h1 := congrArg (· *ᵥ v) (hCB C hCT i)
      rw [hB_vec i] at h1
      have hvec1 : vecMulVec (z_dir i) (y_dir i) *ᵥ v = z_dir i := by
        ext r; simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct]
        rw [show (∑ j : Fin 3, z_dir i r * y_dir i j * v j) = z_dir i r * (v ⬝ᵥ y_dir i) from by
          rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)]
        rw [hv, mul_one]
      have hvec : (C * vecMulVec (z_dir i) (y_dir i)) *ᵥ v = C *ᵥ (z_dir i) := by
        rw [← Matrix.mulVec_mulVec, hvec1]
      rw [hvec, Matrix.smul_mulVec] at h1; exact h1
    have hUv_ne : alg.U i.1 *ᵥ v ≠ 0 := fun hz => by
      have h0 := heq_img C₀ hC₀T; rw [hz, smul_zero] at h0
      have h1 := hCB C₀ hC₀T i; rw [hB_vec i] at h1
      have hmul : C₀ * vecMulVec (z_dir i) (y_dir i) = vecMulVec (C₀ *ᵥ z_dir i) (y_dir i) := by
        ext p q; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      rw [hmul, h0] at h1
      have hvec0 : vecMulVec (0 : Fin 3 → K) (y_dir i) = 0 := by ext p q; simp [vecMulVec]
      rw [hvec0] at h1; exact hUne ((smul_eq_zero.mp h1.symm).resolve_left hC₀w)
    apply le_antisymm
    · have hle : ((evalMulVecW63 (z_dir i)).domRestrict T).range ≤ Submodule.span K {alg.U i.1 *ᵥ v} := by
        rintro _ ⟨C, rfl⟩; rw [show ((evalMulVecW63 (z_dir i)).domRestrict T) C = C.1 *ᵥ z_dir i from rfl, heq_img C.1 C.2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton hUv_ne])
    · have hmem : alg.U i.1 *ᵥ v ∈ ((evalMulVecW63 (z_dir i)).domRestrict T).range := by
        refine ⟨(trace (alg.W i.1 * C₀))⁻¹ • ⟨C₀, hC₀T⟩, ?_⟩
        change ((trace (alg.W i.1 * C₀))⁻¹ • C₀) *ᵥ z_dir i = alg.U i.1 *ᵥ v
        rw [Matrix.smul_mulVec, heq_img C₀ hC₀T, smul_smul, inv_mul_cancel₀ hC₀w, one_smul]
      have hpos : ((evalMulVecW63 (z_dir i)).domRestrict T).range ≠ ⊥ := fun hb =>
        hUv_ne (by rwa [hb, Submodule.mem_bot] at hmem)
      by_contra! h0; have hz : finrank K ((evalMulVecW63 (z_dir i)).domRestrict T).range = 0 := by omega
      exact hpos (Submodule.finrank_eq_zero.mp hz)
  have hℓ_dim1 : ∀ k : Fin 3, finrank K (ℓ k) = 1 := fun k => hmap_dim1 (idx k)
  let R_T : Submodule K (Matrix (Fin 3) (Fin 3) K) := {
    carrier := {C | ∀ k : Fin 3, C *ᵥ (z k) ∈ ℓ k}
    zero_mem' := fun k => by rw [Matrix.zero_mulVec]; exact (ℓ k).zero_mem
    add_mem' := fun {A B} hA hB k => by rw [Matrix.add_mulVec]; exact (ℓ k).add_mem (hA k) (hB k)
    smul_mem' := fun r {A} hA k => by rw [Matrix.smul_mulVec]; exact (ℓ k).smul_mem r (hA k) }
  have hbz_eq : ∀ k : Fin 3, bZ k = z k := Basis.mk_apply hidx_li _
  have hT_eq_RT : T = R_T := by
    have hle : T ≤ R_T := fun C hC k => ⟨⟨C, hC⟩, rfl⟩
    let φR : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → (Fin 3 → K)) :=
      LinearMap.pi (fun k => evalMulVecW63 (z k))
    have hbij : Function.Bijective φR := by
      have hinj : Function.Injective φR := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro C hCk; ext p q
        have heq : Pi.single q (1 : K) = ∑ k : Fin 3, bZ.repr (Pi.single q 1) k • z k := by
          have hs := (bZ.sum_repr (Pi.single q 1)).symm
          simp_rw [hbz_eq] at hs; exact hs
        have hCz : ∀ k, C *ᵥ z k = 0 := fun k => congrFun (LinearMap.mem_ker.mp hCk) k
        have h0 : C *ᵥ Pi.single q (1 : K) = 0 := by
          rw [heq, Matrix.mulVec_sum]; exact Finset.sum_eq_zero (fun k _ => by rw [Matrix.mulVec_smul, hCz k, smul_zero])
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 p
      have hdim_eq : finrank K (Matrix (Fin 3) (Fin 3) K) = finrank K (Fin 3 → (Fin 3 → K)) := by
        rw [Module.finrank_matrix, finrank_self, Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; simp
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
    let eR := LinearEquiv.ofBijective φR hbij
    let ePi : ↥R_T ≃ₗ[K] (∀ k : Fin 3, ↥(ℓ k)) := {
      toFun := fun C k => ⟨C.1 *ᵥ z k, C.2 k⟩
      invFun := fun f => ⟨eR.symm (fun k => (f k).1), fun k => by
        have hk := congrFun (eR.apply_symm_apply (fun k => (f k).1)) k
        change (eR.symm (fun k => (f k).1)) *ᵥ z k = (f k).1 at hk
        rw [hk]; exact (f k).2⟩
      left_inv := fun C => Subtype.ext (by
        change eR.symm (φR C.1) = C.1; exact eR.symm_apply_apply C.1)
      right_inv := fun f => funext (fun k => Subtype.ext (by
        have hk := congrFun (eR.apply_symm_apply (fun k => (f k).1)) k
        exact hk))
      map_add' := fun A B => funext (fun k => Subtype.ext (Matrix.add_mulVec A.1 B.1 (z k)))
      map_smul' := fun r C => funext (fun k => Subtype.ext (Matrix.smul_mulVec r C.1 (z k))) }
    have hRT_dim : finrank K R_T = 3 := by
      have h1 := ePi.finrank_eq
      rw [Module.finrank_pi_fintype] at h1
      simp [hℓ_dim1] at h1; exact h1
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by change finrank K (alg.toCoefficients.supportedTests G) = finrank K R_T; rw [hT3, hRT_dim])
  have hline_lock : ∀ i : G, ∀ k : Fin 3, bZ.repr (z_dir i) k ≠ 0 →
      ℓ k = ((evalMulVecW63 (z_dir i)).domRestrict T).range := fun i k hck => by
    have hsub : ℓ k ≤ ((evalMulVecW63 (z_dir i)).domRestrict T).range := fun u ⟨C₀, hC₀⟩ => by
      let C₁ : Matrix (Fin 3) (Fin 3) K := vecMulVec u (fun j => bZ.coord k (Pi.single j 1))
      have hC₁_dot : ∀ k' : Fin 3, C₁ *ᵥ (z k') = if k' = k then u else 0 := fun k' => by
        have hzk' : bZ.coord k (z k') = if k' = k then 1 else 0 := by
          rw [← hbz_eq k', bZ.coord_apply, bZ.repr_self, Finsupp.single_apply] <;> simp [eq_comm]
        have hlin : (∑ j : Fin 3, z k' j * bZ.coord k (Pi.single j 1)) = bZ.coord k (z k') := by
          have hz_sum : z k' = ∑ j : Fin 3, z k' j • Pi.single j (1 : K) := by
            ext r; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hz_sum]
          rw [map_sum]; refine Finset.sum_congr rfl (fun j _ => by rw [map_smul, smul_eq_mul])
        ext p; simp only [C₁, Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct]
        rw [show (∑ j : Fin 3, u p * bZ.coord k (Pi.single j 1) * z k' j) =
            u p * ∑ j : Fin 3, z k' j * bZ.coord k (Pi.single j 1) from by rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)]
        rw [hlin, hzk']; split_ifs <;> simp
      have hC₁T : C₁ ∈ T := by
        rw [hT_eq_RT]; intro k'; rw [hC₁_dot k']; split_ifs
        · subst ‹k' = k›; rw [← hC₀]; exact ⟨C₀, rfl⟩
        · exact (ℓ k').zero_mem
      refine ⟨(bZ.repr (z_dir i) k)⁻¹ • ⟨C₁, hC₁T⟩, ?_⟩
      change ((bZ.repr (z_dir i) k)⁻¹ • C₁) *ᵥ z_dir i = u
      have hz_sum : z_dir i = ∑ k' : Fin 3, bZ.repr (z_dir i) k' • z k' := by
        have hs := (bZ.sum_repr (z_dir i)).symm
        simp_rw [hbz_eq] at hs; exact hs
      rw [Matrix.smul_mulVec]
      nth_rw 2 [hz_sum]
      rw [Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hC₁_dot]
      simp [smul_smul, inv_mul_cancel₀ hck]
    exact Submodule.eq_of_le_of_finrank_eq hsub (by rw [hℓ_dim1 k, hmap_dim1 i])
  have hU_in_ℓ : ∀ i : G, ∃ k : Fin 3, bZ.repr (z_dir i) k ≠ 0 ∧ ∃ x ∈ ℓ k, x ≠ 0 ∧ alg.U i.1 = vecMulVec x (y_dir i) := fun i => by
    have hnz : ∃ k : Fin 3, bZ.repr (z_dir i) k ≠ 0 := by
      by_contra! h0; apply hz_ne i
      have := (bZ.sum_repr (z_dir i)).symm
      rw [this]; exact Finset.sum_eq_zero (fun k _ => by rw [h0 k, zero_smul])
    obtain ⟨k, hk⟩ := hnz
    obtain ⟨C₀, hC₀T, hC₀w⟩ := (hvis_rk i).1
    let C := (trace (alg.W i.1 * C₀))⁻¹ • C₀
    have hCT : C ∈ T := T.smul_mem _ hC₀T
    have hCw : trace (alg.W i.1 * C) = 1 := by
      simp only [C, Matrix.mul_smul, trace_smul, smul_eq_mul, inv_mul_cancel₀ hC₀w]
    have hU : alg.U i.1 = vecMulVec (C *ᵥ z_dir i) (y_dir i) := by
      have hcb := hCB C hCT i; rw [hCw, one_smul, hB_vec i] at hcb
      rw [← hcb]; ext p q; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    have hCx : C *ᵥ z_dir i ∈ ℓ k := by
      rw [hline_lock i k hk]; exact ⟨⟨C, hCT⟩, rfl⟩
    have hCx_ne : C *ᵥ z_dir i ≠ 0 := fun h0 => (hvis_rk i).2.1 (by
      rw [hU, h0]; ext p q; simp [vecMulVec])
    exact ⟨k, hk, C *ᵥ z_dir i, hCx, hCx_ne, hU⟩
  by_cases hcoincide : ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ ℓ k₁ = ℓ k₂
  · obtain ⟨k₁, k₂, hk₁₂, hℓ₁₂⟩ := hcoincide
    obtain ⟨k₃, hk₁₃, hk₂₃⟩ : ∃ k₃ : Fin 3, k₃ ≠ k₁ ∧ k₃ ≠ k₂ := by
      fin_cases k₁ <;> fin_cases k₂ <;> first
        | contradiction
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    have hc3 : ({k₁, k₂, k₃} : Finset (Fin 3)) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_insert_of_notMem (by simp [hk₁₂, hk₁₃.symm]),
        Finset.card_insert_of_notMem (by simp [hk₂₃.symm]), Finset.card_singleton]; simp)
    let L := ℓ k₁
    have hL1 : finrank K L = 1 := hℓ_dim1 k₁
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show L ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hL1; omega)
    have hL_sp : L = Submodule.span K {x₀} := eq_span_singleton_of_mem_of_finrank_eq_one hL1 hx₀_mem hx₀_ne
    let G_L : Set I := {i ∈ G | ∃ y : Fin 3 → K, alg.U i = vecMulVec x₀ y}
    let G_ext : Set G := {i : G | ℓ k₃ ≠ L ∧ z_dir i ∈ Submodule.span K {z k₃}}
    have hGext_card : G_ext.ncard ≤ 3 := by
      have hle := linearIndependent_subset_matricesInto_card_le_w63 B_vee hBvee_li G_ext
        (Submodule.span K {z k₃}) (fun i hi => by
          rw [hB_vec i, transpose_vecMulVec, mem_matricesInto]; rintro _ ⟨v, rfl⟩
          change v ᵥ* vecMulVec (y_dir i) (z_dir i) ∈ _
          have hvv : v ᵥ* vecMulVec (y_dir i) (z_dir i) = (v ⬝ᵥ y_dir i) • z_dir i := by
            ext r; simp [Matrix.vecMul, vecMulVec, dotProduct, Finset.sum_mul, mul_assoc]
          rw [hvv]; exact Submodule.smul_mem _ _ hi.2)
      have hs1 : finrank K (Submodule.span K ({z k₃} : Set (Fin 3 → K))) = 1 :=
        finrank_span_singleton (hz_ne (idx k₃))
      rw [hs1, mul_one] at hle; exact hle
    have hsub_GL : ∀ i : G, i ∉ G_ext → i.1 ∈ G_L := fun i hi_not => by
      obtain ⟨k, hk, x, hx_mem, _, hU⟩ := hU_in_ℓ i
      have hℓk_eq : ℓ k = L := by
        by_contra hneL
        have hk_eq3 : k = k₃ := by
          have hm : k ∈ ({k₁, k₂, k₃} : Finset (Fin 3)) := hc3.symm ▸ Finset.mem_univ k
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact False.elim (hneL rfl)
          · exact False.elim (hneL hℓ₁₂.symm)
          · rfl
        have hneL' : ℓ k₃ ≠ L := hk_eq3 ▸ hneL
        have hk' : bZ.repr (z_dir i) k₃ ≠ 0 := hk_eq3 ▸ hk
        apply hi_not; refine ⟨hneL', ?_⟩
        have hc12 : bZ.repr (z_dir i) k₁ = 0 ∧ bZ.repr (z_dir i) k₂ = 0 := by
          constructor <;> by_contra hc0
          · have h1 := (hline_lock i k₁ hc0).trans (hline_lock i k₃ hk').symm
            exact hneL' h1.symm
          · have h2 := (hline_lock i k₂ hc0).trans (hline_lock i k₃ hk').symm
            exact hneL' (h2.symm.trans hℓ₁₂.symm)
        have hz_eq : z_dir i = bZ.repr (z_dir i) k₃ • z k₃ := by
          have hz_sum := (bZ.sum_repr (z_dir i)).symm
          simp_rw [hbz_eq] at hz_sum
          nth_rw 1 [hz_sum]
          rw [← hc3, Finset.sum_insert (by simp [hk₁₂, hk₁₃.symm]),
            Finset.sum_insert (by simp [hk₂₃.symm]), Finset.sum_singleton, hc12.1, hc12.2, zero_smul, zero_smul, zero_add, zero_add]
        rw [hz_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      rw [hℓk_eq, hL_sp] at hx_mem
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx_mem
      refine ⟨i.2, a • y_dir i, ?_⟩
      rw [hU, ← ha]; ext p q; simp [vecMulVec]; ring
    have hcap4 : G_L.ncard ≤ 4 :=
      (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl x₀ hx₀_ne G_L (by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨y, hy⟩ := hi.2
        exact ⟨y,hy.symm⟩)).1
    have hGL_ge6 : 6 ≤ G_L.ncard := by
      let S_in : Set I := G \ (Subtype.val '' G_ext)
      have hS_sub : S_in ⊆ G_L := fun i ⟨hiG, hi_not⟩ =>
        hsub_GL ⟨i, hiG⟩ (fun hmem => hi_not ⟨⟨i, hiG⟩, hmem, rfl⟩)
      have him_card : (Subtype.val '' G_ext).ncard = G_ext.ncard :=
        Set.ncard_image_of_injective G_ext Subtype.val_injective
      have hsub_set : Subtype.val '' G_ext ⊆ G := by rintro _ ⟨i, _, rfl⟩; exact i.2
      have hS_card : S_in.ncard = G.ncard - (Subtype.val '' G_ext).ncard :=
        Set.ncard_sdiff hsub_set
      have hle := Set.ncard_le_ncard hS_sub (Set.toFinite G_L)
      omega
    omega
  · push Not at hcoincide
    let G_part : Fin 3 → Set I := fun k => {i : I | ∃ hi : i ∈ G, bZ.repr (z_dir ⟨i, hi⟩) k ≠ 0}
    have hG_sub : ∀ k, G_part k ⊆ G := fun k i ⟨hi, _⟩ => hi
    have hG_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (G_part k₁) (G_part k₂) := fun k₁ k₂ hk12 => by
      rw [Set.disjoint_left]; intro i ⟨hi1, hc1⟩ ⟨_, hc2⟩
      exact hk12 (by by_contra hne; exact hcoincide k₁ k₂ hne ((hline_lock ⟨i, hi1⟩ k₁ hc1).trans (hline_lock ⟨i, hi1⟩ k₂ hc2).symm))
    have hG_le3 : ∀ k, (G_part k).ncard ≤ 3 := fun k => by
      let S_k : Set G := {i : G | bZ.repr (z_dir i) k ≠ 0}
      have him : G_part k = Subtype.val '' S_k := by
        ext i; constructor
        · rintro ⟨hi, hck⟩; exact ⟨⟨i, hi⟩, hck, rfl⟩
        · rintro ⟨⟨i, hi⟩, hck, rfl⟩; exact ⟨hi, hck⟩
      rw [him, Set.ncard_image_of_injective S_k Subtype.val_injective]
      have hle := linearIndependent_subset_matricesInto_card_le_w63 B_vee hBvee_li S_k
        (Submodule.span K {z k}) (fun i hck => by
          rw [hB_vec i, transpose_vecMulVec, mem_matricesInto]; rintro _ ⟨v, rfl⟩
          change v ᵥ* vecMulVec (y_dir i) (z_dir i) ∈ _
          have hvv : v ᵥ* vecMulVec (y_dir i) (z_dir i) = (v ⬝ᵥ y_dir i) • z_dir i := by
            ext r; simp [Matrix.vecMul, vecMulVec, dotProduct, Finset.sum_mul, mul_assoc]
          have hz_eq : z_dir i = bZ.repr (z_dir i) k • z k := by
            have h0 : ∀ k', k' ≠ k → bZ.repr (z_dir i) k' = 0 := fun k' hne => by
              by_contra hc'; exact hcoincide k' k hne ((hline_lock i k' hc').trans (hline_lock i k hck).symm)
            have hz_sum := (bZ.sum_repr (z_dir i)).symm
            simp_rw [hbz_eq] at hz_sum
            nth_rw 1 [hz_sum]
            exact Finset.sum_eq_single k (fun k' _ hne => by rw [h0 k' hne, zero_smul]) (fun hm => False.elim (hm (Finset.mem_univ k)))
          rw [hvv, hz_eq]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      rw [finrank_span_singleton (hz_ne (idx k)), mul_one] at hle; exact hle
    have hG_uni : G = G_part 0 ∪ G_part 1 ∪ G_part 2 := by
      ext i; constructor
      · intro hi
        obtain ⟨k, hk, _⟩ := hU_in_ℓ ⟨i, hi⟩
        fin_cases k
        · left; left; exact ⟨hi, hk⟩
        · left; right; exact ⟨hi, hk⟩
        · right; exact ⟨hi, hk⟩
      · rintro ((h0 | h1) | h2)
        · exact hG_sub 0 h0
        · exact hG_sub 1 h1
        · exact hG_sub 2 h2
    have hsum9 : (G_part 0).ncard + (G_part 1).ncard + (G_part 2).ncard = 9 := by
      have h12 : Disjoint (G_part 0 ∪ G_part 1) (G_part 2) :=
        Disjoint.union_left (hG_disj 0 2 (by decide)) (hG_disj 1 2 (by decide))
      have h01 := Set.ncard_union_eq (hG_disj 0 1 (by decide)) (Set.toFinite (G_part 0)) (Set.toFinite (G_part 1))
      have h012 := Set.ncard_union_eq h12 (Set.toFinite (G_part 0 ∪ G_part 1)) (Set.toFinite (G_part 2))
      rw [← hG_uni, hG9] at h012; omega
    have hG_card3 : ∀ k, (G_part k).ncard = 3 := fun k => by
      have h0 := hG_le3 0; have h1 := hG_le3 1; have h2 := hG_le3 2
      fin_cases k <;> dsimp <;> omega
    choose x_dir hx_mem hx_ne using fun k : Fin 3 =>
      Submodule.exists_mem_ne_zero_of_ne_bot (show ℓ k ≠ ⊥ from fun hb => by have := hℓ_dim1 k; rw [hb, finrank_bot] at this; omega)
    let zDual : Fin 3 → (Fin 3 → K) := fun k j => bZ.coord k (Pi.single j 1)
    let C_atom : Fin 3 → Matrix (Fin 3) (Fin 3) K := fun k => vecMulVec (x_dir k) (zDual k)
    have hzDual_dot : ∀ (k : Fin 3) (v : Fin 3 → K), zDual k ⬝ᵥ v = bZ.coord k v := fun k v => by
      have hv_sum : v = ∑ j : Fin 3, v j • Pi.single j (1 : K) := by ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv_sum, map_sum]
      rw [dotProduct]; refine Finset.sum_congr rfl (fun j _ => by rw [map_smul, smul_eq_mul, mul_comm])
    have hCk_dot : ∀ k k' : Fin 3, C_atom k *ᵥ z k' = if k' = k then x_dir k else 0 := fun k k' => by
      have hc : zDual k ⬝ᵥ z k' = if k' = k then 1 else 0 := by
        rw [hzDual_dot, ← hbz_eq k', bZ.coord_apply, bZ.repr_self, Finsupp.single_apply] <;> simp [eq_comm]
      ext p; simp only [C_atom, Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct]
      rw [show (∑ j : Fin 3, x_dir k p * zDual k j * z k' j) = x_dir k p * (zDual k ⬝ᵥ z k') from by
        rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)]
      rw [hc]; split_ifs <;> simp
    have hCk_T : ∀ k, C_atom k ∈ T := fun k => by
      rw [hT_eq_RT]; intro k'; rw [hCk_dot k k']; split_ifs with hkk
      · exact hkk ▸ hx_mem k
      · exact (ℓ k').zero_mem
    have hCk_supp : ∀ k, {i | alg.toCoefficients.gamma (C_atom k) i ≠ 0} = G_part k := fun k => by
      ext i; simp only [Set.mem_ofPred_eq]; constructor
      · intro hne; by_contra hnot
        by_cases hiG : i ∈ G
        · have h0 : bZ.repr (z_dir ⟨i, hiG⟩) k = 0 := by by_contra hne0; exact hnot ⟨hiG, hne0⟩
          have hmul : C_atom k * B_vee ⟨i, hiG⟩ = 0 := by
            rw [hB_vec ⟨i, hiG⟩]
            have hCv : C_atom k *ᵥ z_dir ⟨i, hiG⟩ = 0 := by
              have hval : zDual k ⬝ᵥ z_dir ⟨i, hiG⟩ = 0 := by rw [hzDual_dot]; exact h0
              ext p; simp only [C_atom, Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct]
              rw [show (∑ j : Fin 3, x_dir k p * zDual k j * z_dir ⟨i, hiG⟩ j) =
                  x_dir k p * (zDual k ⬝ᵥ z_dir ⟨i, hiG⟩) from by rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)]
              rw [hval, mul_zero]; rfl
            ext p q; have : (C_atom k * vecMulVec (z_dir ⟨i, hiG⟩) (y_dir ⟨i, hiG⟩)) p q =
                (C_atom k *ᵥ z_dir ⟨i, hiG⟩) p * y_dir ⟨i, hiG⟩ q := by
              simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
            rw [this, hCv, Pi.zero_apply, zero_mul]; rfl
          rw [hCB (C_atom k) (hCk_T k) ⟨i, hiG⟩] at hmul
          exact hne ((smul_eq_zero.mp hmul).resolve_right (hvis_rk ⟨i, hiG⟩).2.1)
        · exact hne ((Coefficients.mem_supportedTests _ _ _).mp (hCk_T k) i hiG)
      · rintro ⟨hiG, hc⟩
        have hcb := hCB (C_atom k) (hCk_T k) ⟨i, hiG⟩
        have hval : zDual k ⬝ᵥ z_dir ⟨i, hiG⟩ = bZ.repr (z_dir ⟨i, hiG⟩) k := hzDual_dot k _
        have hmul : C_atom k * B_vee ⟨i, hiG⟩ ≠ 0 := by
          rw [hB_vec ⟨i, hiG⟩]
          obtain ⟨p, hp⟩ := Function.ne_iff.mp (hx_ne k)
          obtain ⟨q, hq⟩ := Function.ne_iff.mp (hy_ne ⟨i, hiG⟩)
          intro hz0
          have hpq := congrFun (congrFun hz0 p) q
          have hlhs : (C_atom k * vecMulVec (z_dir ⟨i, hiG⟩) (y_dir ⟨i, hiG⟩)) p q =
              (x_dir k p * bZ.repr (z_dir ⟨i, hiG⟩) k) * y_dir ⟨i, hiG⟩ q := by
            rw [← hval, dotProduct]; simp only [C_atom, Matrix.mul_apply, vecMulVec, Matrix.of_apply]
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [hlhs, Matrix.zero_apply] at hpq
          exact hq ((mul_eq_zero.mp hpq).resolve_left (mul_ne_zero hp hc))
        intro hg0; apply hmul; rw [hcb]; change alg.toCoefficients.gamma (C_atom k) i • alg.U i = 0; rw [hg0, zero_smul]
    have hzDual_ne : ∀ k, zDual k ≠ 0 := fun k hz => (one_ne_zero : (1 : K) ≠ 0) (by
      have := hzDual_dot k (z k)
      rw [hz, zero_dotProduct, ← hbz_eq k, bZ.coord_apply, bZ.repr_self, Finsupp.single_eq_same] at this
      exact this.symm)
    have hC_li : LinearIndependent K C_atom := by
      rw [Fintype.linearIndependent_iff]; intro f hf k
      have h0 := congrArg (fun M => M *ᵥ z k) hf
      rw [Matrix.sum_mulVec, Matrix.zero_mulVec] at h0
      simp only [Matrix.smul_mulVec, hCk_dot, smul_ite, smul_zero] at h0
      rw [Finset.sum_ite_eq] at h0; simp only [Finset.mem_univ, ↓reduceIte] at h0
      by_contra hfk; exact hx_ne k (by have := congrArg (fun v => (f k)⁻¹ • v) h0; rwa [smul_smul, inv_mul_cancel₀ hfk, one_smul, smul_zero] at this)
    have hAtom : ∀ k, alg.ThreeTermPhysicalAtom (C_atom k) := fun k => by
      have hboth := alg.three_term_outer_test_both_sides (x_dir k) (zDual k) (hx_ne k) (hzDual_ne k)
        (G_part k) (fun i hi => by by_contra hnz; exact hi ((hCk_supp k) ▸ hnz)) (hG_card3 k)
      refine ⟨x_dir k, zDual k, hx_ne k, hzDual_ne k, rfl, ?_⟩
      change Submodule.span K (alg.U '' {i | alg.toCoefficients.gamma (C_atom k) i ≠ 0}) = fixedColumnSpace (Q := Fin 3) (x_dir k) ∧ _
      rw [hCk_supp k]; exact hboth
    have hx_diff : ∀ k₁ k₂, k₁ ≠ k₂ → Submodule.span K {x_dir k₁} ≠ Submodule.span K {x_dir k₂} := fun k₁ k₂ hne hsp => by
      have hℓ₁ := eq_span_singleton_of_mem_of_finrank_eq_one (hℓ_dim1 k₁) (hx_mem k₁) (hx_ne k₁)
      have hℓ₂ := eq_span_singleton_of_mem_of_finrank_eq_one (hℓ_dim1 k₂) (hx_mem k₂) (hx_ne k₂)
      exact hcoincide k₁ k₂ hne (hℓ₁.trans (hsp.trans hℓ₂.symm))
    have hUx : ∀ k, ∀ i ∈ G_part k, ∃ y : Fin 3 → K, alg.U i = vecMulVec (x_dir k) y := fun k i ⟨hiG, hc⟩ => by
      obtain ⟨k', hk', x, hx_m, _, hU⟩ := hU_in_ℓ ⟨i, hiG⟩
      have hk_eq : k' = k := by
        by_contra hne; exact hcoincide k' k hne ((hline_lock ⟨i, hiG⟩ k' hk').trans (hline_lock ⟨i, hiG⟩ k hc).symm)
      subst hk_eq
      have hℓk := eq_span_singleton_of_mem_of_finrank_eq_one (hℓ_dim1 k') (hx_mem k') (hx_ne k')
      rw [hℓk] at hx_m; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx_m
      exact ⟨a • y_dir ⟨i, hiG⟩, by rw [hU, ← ha]; ext p q; simp [vecMulVec]; ring⟩
    exact h_thm59_5 G_part C_atom x_dir hG_sub hG_disj hG_card3 hCk_T hC_li hCk_supp hAtom
      (fun k => ⟨hx_ne k, hℓ_leF k (hx_mem k)⟩) hx_diff hUx

end NinePlaneH3SaturationAndThreeAtoms
end MMRank.ExactAlgorithm
