import Cap.W58PlaneCapSevenAndTestExtraction

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section DimOneProfileAndSecondModeEightPlane

variable {K I : Type*} [Field K] [Fintype I]

/-- Active-group profile quota (`seven_plane_unique_test_profiles.md`):
    if `∑ d_g = 5`, each `d_g ≤ 2`, `d_g > 0 → r_g = 2`, `∑ r_g ≤ 9`, and `g_size g = r_g + d_g`,
    then there are `3` or `4` active groups (`2+2+1` or `2+1+1+1`), and in particular some group
    `g₀` has `r_{g₀} = 2`, `d_{g₀} = 2`, and `g_size g₀ = 4`. -/
theorem seven_plane_dim_one_active_profile_exists_four_group
    {G_idx : Type*} [Fintype G_idx]
    (r d g_size : G_idx → ℕ)
    (hd_le2 : ∀ g, d g ≤ 2)
    (hd_pos_r2 : ∀ g, 0 < d g → r g = 2)
    (_hr_sum : (∑ g : G_idx, r g) ≤ 9)
    (hd_sum : (∑ g : G_idx, d g) = 5)
    (hsize : ∀ g, g_size g = r g + d g) :
    let act := Finset.univ.filter (fun g : G_idx => 0 < d g)
    (act.card = 3 ∨ act.card = 4) ∧
      ∃ g₀ ∈ act, r g₀ = 2 ∧ d g₀ = 2 ∧ g_size g₀ = 4 := by
  classical
  let act : Finset G_idx := Finset.univ.filter (fun g => 0 < d g)
  have hsum_act : (∑ g ∈ act, d g) = 5 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => 0 < d g) d).symm
    have hz : (∑ g ∈ Finset.univ.filter (fun g => ¬ 0 < d g), d g) = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      have h0 : ¬ 0 < d g := (Finset.mem_filter.mp hg).2
      omega
    rw [hd_sum, hz, add_zero] at hsplit
    exact hsplit.symm
  have hle_two : (∑ g ∈ act, d g) ≤ ∑ _g ∈ act, 2 :=
    Finset.sum_le_sum (fun g _ => hd_le2 g)
  rw [hsum_act, Finset.sum_const, smul_eq_mul] at hle_two
  have hcard_ge3 : 3 ≤ act.card := by omega
  have hr_act : 2 * act.card ≤ (∑ g : G_idx, r g) := by
    have hsub : act ⊆ Finset.univ := Finset.subset_univ act
    have hle := Finset.sum_le_sum_of_subset (f := r) hsub
    have heq : (∑ g ∈ act, r g) = ∑ _g ∈ act, 2 :=
      Finset.sum_congr rfl (fun g hg => hd_pos_r2 g (Finset.mem_filter.mp hg).2)
    rw [heq, Finset.sum_const, smul_eq_mul, mul_comm] at hle
    exact hle
  have hcard_le4 : act.card ≤ 4 := by omega
  have hex2 : ∃ g₀ ∈ act, d g₀ = 2 := by
    by_contra hno
    push Not at hno
    have hle1 : (∑ g ∈ act, d g) ≤ ∑ _g ∈ act, 1 := by
      refine Finset.sum_le_sum (fun g hg => ?_)
      have h2 := hd_le2 g
      have hne := hno g hg
      omega
    rw [hsum_act, Finset.sum_const, smul_eq_mul, mul_one] at hle1
    omega
  obtain ⟨g₀, hg₀, hd₀⟩ := hex2
  have hr₀ : r g₀ = 2 := hd_pos_r2 g₀ (Finset.mem_filter.mp hg₀).2
  have hs₀ : g_size g₀ = 4 := by rw [hsize g₀, hr₀, hd₀]
  refine ⟨?_, g₀, hg₀, hr₀, hd₀, hs₀⟩
  change act.card = 3 ∨ act.card = 4
  omega

/-- Arbitrary-`[Field K]` `seven_plane_unique_test_exclusion.md` 2nd-mode `8`-label plane
    contradiction directly on `MMRank.ExactAlgorithm`:
    given a `7`-label column plane `G`, a disjoint `4`-term group `g₀` with `dim B_{g₀} = 2`,
    observed labels `R_obs ⊆ G` whose first factors lie in row-line `K x_g`, and quotient inclusion
    `W.map B_{g₀}.mkQ ≤ (span (alg.V '' R_obs)).map B_{g₀}.mkQ` where `W = matricesInto E_g`
    (`finrank E_g = 2`, `finrank W = 6`), forces `B_{g₀} ≤ W`, `R_obs.ncard = 4`, and
    `R_obs ∪ g₀` (`ncard = 8`) inside `W`, contradicting `≤ 7` on `alg.rotate.reflect`! -/
theorem seven_plane_dim_one_second_mode_eight_plane_contradiction
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (G g₀ R_obs : Set I) (hdisj : Disjoint G g₀)
    (hg₀_card : g₀.ncard = 4)
    (hR_sub : R_obs ⊆ G)
    (x_g : Fin 3 → K) (hx_g : x_g ≠ 0)
    (hR_row : ∀ i ∈ R_obs, alg.U i ∈ matricesInto (S := Fin 3) (Submodule.span K {x_g}))
    (E_g : Submodule K (Fin 3 → K)) (hEg : finrank K E_g = 2)
    (hBg2 : finrank K (Submodule.span K (alg.V '' g₀)) = 2)
    (hquot_le : (matricesInto (S := Fin 3) E_g).map (Submodule.span K (alg.V '' g₀)).mkQ ≤
      (Submodule.span K (alg.V '' R_obs)).map (Submodule.span K (alg.V '' g₀)).mkQ)
    (hcap7_V : {i : I | ((alg.rotate.reflect.U i)).transpose ∈ matricesInto (S := Fin 3) E_g}.ncard ≤ 7) :
    False := by
  classical
  let Bg := Submodule.span K (alg.V '' g₀)
  let W := matricesInto (S := Fin 3) E_g
  let S_R := Submodule.span K (alg.V '' R_obs)
  have hW6 : finrank K W = 6 := by
    rw [finrank_matricesInto, hEg]; decide
  have hR_le4 : R_obs.ncard ≤ 4 :=
    alg.row_class_card_le_four_at_twenty_one rfl rfl rfl hl x_g hx_g R_obs hR_row
  have hSR_le : finrank K S_R ≤ R_obs.ncard := by
    have h1 := finrank_span_le_card (R := K) (alg.V '' R_obs)
    rw [Set.toFinset_card, Set.fintypeCard_eq_ncard] at h1
    exact h1.trans Set.ncard_image_le
  have hqR_le : finrank K (S_R.map Bg.mkQ) ≤ 4 :=
    (Submodule.finrank_map_le Bg.mkQ S_R).trans (hSR_le.trans hR_le4)
  let qW := Bg.mkQ.domRestrict W
  have hqW_range : qW.range = W.map Bg.mkQ := by
    ext x
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  have hqW_ker : qW.ker.map W.subtype = W ⊓ Bg := by
    ext x
    constructor
    · rintro ⟨⟨w, hw⟩, hker, rfl⟩
      exact ⟨hw, (Submodule.Quotient.mk_eq_zero Bg).mp (LinearMap.mem_ker.mp hker)⟩
    · rintro ⟨hw, hBg⟩
      exact ⟨⟨x, hw⟩, LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero Bg).mpr hBg), rfl⟩
  have hker_dim : finrank K qW.ker = finrank K ↥(W ⊓ Bg) := by
    rw [← hqW_ker, Submodule.finrank_map_subtype_eq]
  have hdim_qW := qW.finrank_range_add_finrank_ker
  rw [hqW_range, hker_dim, hW6] at hdim_qW
  have hinf_le2 : finrank K ↥(W ⊓ Bg) ≤ 2 := by
    rw [← hBg2]; exact Submodule.finrank_mono inf_le_right
  have hWmap_ge4 : 4 ≤ finrank K (W.map Bg.mkQ) := by omega
  have hWmap_le : finrank K (W.map Bg.mkQ) ≤ finrank K (S_R.map Bg.mkQ) :=
    Submodule.finrank_mono hquot_le
  have hinf_eq2 : finrank K ↥(W ⊓ Bg) = 2 := by omega
  have hBg_le_W : Bg ≤ W := by
    have heq : W ⊓ Bg = Bg := Submodule.eq_of_le_of_finrank_eq inf_le_right (hinf_eq2.trans hBg2.symm)
    rw [← heq]
    exact inf_le_left
  have hWmap_eq : W.map Bg.mkQ = S_R.map Bg.mkQ :=
    Submodule.eq_of_le_of_finrank_eq hquot_le (by omega)
  have hSR_le_W : S_R ≤ W := by
    intro v hv
    have hv_map : Bg.mkQ v ∈ W.map Bg.mkQ := by
      rw [hWmap_eq]
      exact ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hweq⟩ := hv_map
    have hdiff : v - w ∈ Bg := by
      rw [← Submodule.Quotient.mk_eq_zero Bg]
      change Bg.mkQ (v - w) = 0
      rw [map_sub, hweq, sub_self]
    have hv_eq : v = w + (v - w) := (add_sub_cancel w v).symm
    rw [hv_eq]
    exact W.add_mem hw (hBg_le_W hdiff)
  have hSR_ge4 : 4 ≤ finrank K S_R := by
    have h1 : finrank K (S_R.map Bg.mkQ) ≤ finrank K S_R := Submodule.finrank_map_le Bg.mkQ S_R
    omega
  have hR_eq4 : R_obs.ncard = 4 := by omega
  have hU_sub : R_obs ∪ g₀ ⊆ {i : I | ((alg.rotate.reflect.U i)).transpose ∈ matricesInto (S := Fin 3) E_g} := by
    intro i hi
    change ((alg.V i).transpose).transpose ∈ W
    rw [Matrix.transpose_transpose]
    rcases hi with hiR | hig
    · exact hSR_le_W (Submodule.subset_span ⟨i, hiR, rfl⟩)
    · exact hBg_le_W (Submodule.subset_span ⟨i, hig, rfl⟩)
  have hdisj_R : Disjoint R_obs g₀ := hdisj.mono_left hR_sub
  have hcard_union : (R_obs ∪ g₀).ncard = 8 := by
    rw [Set.ncard_union_eq hdisj_R (Set.toFinite R_obs) (Set.toFinite g₀), hR_eq4, hg₀_card]
  have hle7 := Set.ncard_le_ncard hU_sub (Set.toFinite _)
  omega

end DimOneProfileAndSecondModeEightPlane

section CommonInputExclusions

variable {K I : Type*} [Field K] [Fintype I]

/-- Arbitrary-`[Field K]` `seven_plane_common_input_defect.md` §1 (`D_y`-invariant `4`-D `Q` at
    `rk(E) = 10` excluded): if `∑ r_g = 10`, `∑ d_g = 4`, and every active (`d_g > 0`) group
    satisfies `3 ≤ r_g` and `d_g ≤ 1`, then `4` active groups contribute `4 * 3 = 12 ≤ 10`, `False`. -/
theorem seven_plane_common_input_invariant_impossible
    {G_idx : Type*} [Fintype G_idx]
    (r d : G_idx → ℕ)
    (hr_sum : (∑ g : G_idx, r g) = 10)
    (hd_sum : (∑ g : G_idx, d g) = 4)
    (hact_r : ∀ g, 0 < d g → 3 ≤ r g)
    (hact_d : ∀ g, d g ≤ 1) :
    False := by
  classical
  let act := Finset.univ.filter (fun g : G_idx => 0 < d g)
  have hsum_d : (∑ g ∈ act, d g) = 4 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => 0 < d g) d).symm
    have hz : (∑ g ∈ Finset.univ.filter (fun g => ¬ 0 < d g), d g) = 0 := by
      apply Finset.sum_eq_zero; intro g hg
      have h0 : ¬ 0 < d g := (Finset.mem_filter.mp hg).2; omega
    rw [hd_sum, hz, add_zero] at hsplit
    exact hsplit.symm
  have hle1 : (∑ g ∈ act, d g) ≤ ∑ _g ∈ act, 1 := Finset.sum_le_sum (fun g _ => hact_d g)
  rw [hsum_d, Finset.sum_const, smul_eq_mul, mul_one] at hle1
  have hr_ge : 3 * act.card ≤ ∑ g : G_idx, r g := by
    have h1 := Finset.sum_le_sum_of_subset (f := r) (Finset.subset_univ act)
    have h2 : ∑ _g ∈ act, 3 ≤ ∑ g ∈ act, r g :=
      Finset.sum_le_sum (fun g hg => hact_r g (Finset.mem_filter.mp hg).2)
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2
    exact h2.trans h1
  omega

/-- Arbitrary-`[Field K]` `seven_plane_common_input_ten_excluded.md`:
    four linearly independent ordinary dual tests `λ_h = α_h ⊗ z_h` (`4 ≤ Fintype.card O`)
    restricted to the `3`-D non-leaking subspace `B_f = span (alg.V '' N)` induce evaluation rows
    `w_h = (λ_h(alg.V i))_{i ∈ N}` whose supports are pairwise disjoint across distinct `K z_h`
    lines (since `λ_h(alg.V i) ≠ 0 ⇒ alg.W i ∈ K z_h ⊗ X^*`), forcing `4` linearly independent
    functionals inside `B_f →ₗ[K] K` (`finrank ≤ 3`), contradiction! -/
theorem seven_plane_common_input_ten_excluded
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (B_f : Submodule K (Matrix (Fin 3) (Fin 3) K)) (hBf3 : finrank K B_f ≤ 3)
    (N : Set I) (hVN : ∀ i ∈ N, alg.V i ∈ B_f)
    (hBf_span : B_f ≤ Submodule.span K (alg.V '' N))
    (O : Type*) [Fintype O] (hO4 : 4 ≤ Fintype.card O)
    (z_O : O → (Fin 3 → K)) (hz_ne : ∀ h : O, z_O h ≠ 0)
    (lam_O : O → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
    (hdisj_support : ∀ h₁ h₂ : O, (∀ c : K, z_O h₁ ≠ c • z_O h₂) →
      ∀ i ∈ N, lam_O h₁ (alg.V i) = 0 ∨ lam_O h₂ (alg.V i) = 0)
    (hclass_indep : ∀ z₀ : Fin 3 → K, z₀ ≠ 0 →
      LinearIndependent K (fun h : {h : O // ∃ c : K, c ≠ 0 ∧ z_O h = c • z₀} =>
        (lam_O h.1).domRestrict B_f)) :
    False := by
  classical
  let ev : (B_f →ₗ[K] K) →ₗ[K] (N → K) := {
    toFun := fun φ i => φ ⟨alg.V i.1, hVN i.1 i.2⟩
    map_add' := fun φ₁ φ₂ => by ext i; rfl
    map_smul' := fun r φ => by ext i; rfl }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hker
    ext ⟨M, hM⟩
    have hMsp : M ∈ Submodule.span K (alg.V '' N) := hBf_span hM
    have hspan_le : Submodule.span K (alg.V '' N) ≤ B_f :=
      Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hVN i hi)
    have hzero : ∀ (x : Matrix (Fin 3) (Fin 3) K) (hx : x ∈ Submodule.span K (alg.V '' N)),
        φ ⟨x, hspan_le hx⟩ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨i, hiN, rfl⟩ := hy
          exact congrFun (LinearMap.mem_ker.mp hker) ⟨i, hiN⟩
      | zero => exact φ.map_zero
      | add x y hx hy ihx ihy =>
          have hadd : (⟨x + y, hspan_le (Submodule.add_mem _ hx hy)⟩ : B_f) =
              ⟨x, hspan_le hx⟩ + ⟨y, hspan_le hy⟩ := rfl
          rw [hadd, map_add, ihx, ihy, add_zero]
      | smul a x hx ihx =>
          have hsm : (⟨a • x, hspan_le (Submodule.smul_mem _ a hx)⟩ : B_f) =
              a • ⟨x, hspan_le hx⟩ := rfl
          rw [hsm, map_smul, ihx, smul_zero]
    exact hzero M hMsp
  let w_O : O → (N → K) := fun h => ev ((lam_O h).domRestrict B_f)
  have hw_li : LinearIndependent K w_O := by
    rw [Fintype.linearIndependent_iff]
    intro c hc h₀
    let z₀ := z_O h₀
    have hz₀ : z₀ ≠ 0 := hz_ne h₀
    let C₀ := {h : O // ∃ r : K, r ≠ 0 ∧ z_O h = r • z₀}
    have hnotC₀ : ∀ h : O, (¬ ∃ r : K, r ≠ 0 ∧ z_O h = r • z₀) →
        ∀ h' : C₀, ∀ i : N, w_O h i = 0 ∨ w_O h'.1 i = 0 := by
      intro h hn h' i
      obtain ⟨r, hr, hzh'⟩ := h'.2
      apply hdisj_support h h'.1 _ i.1 i.2
      intro a heq
      by_cases ha : a = 0
      · rw [ha, zero_smul] at heq; exact hz_ne h heq
      · apply hn
        refine ⟨a * r, mul_ne_zero ha hr, ?_⟩
        rw [heq, hzh', smul_smul]
    have hC₀_zero : (∑ h' : C₀, c h'.1 • w_O h'.1) = 0 := by
      ext i
      by_cases hi_supp : ∃ h' : C₀, w_O h'.1 i ≠ 0
      · obtain ⟨h'₀, hh'₀⟩ := hi_supp
        have hsum_all := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_all ⊢
        have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun h : O => ∃ r : K, r ≠ 0 ∧ z_O h = r • z₀)
          (fun h : O => c h * w_O h i)).symm
        have hrest0 : (∑ h ∈ Finset.univ.filter
            (fun h : O => ¬ ∃ r : K, r ≠ 0 ∧ z_O h = r • z₀), c h * w_O h i) = 0 := by
          apply Finset.sum_eq_zero
          intro h hh
          have hw0 : w_O h i = 0 :=
            (hnotC₀ h (Finset.mem_filter.mp hh).2 h'₀ i).resolve_right hh'₀
          simp [hw0]
        rw [hrest0, add_zero] at hsplit
        have hbij : (∑ h' : C₀, c h'.1 * w_O h'.1 i) =
            ∑ h ∈ Finset.univ.filter (fun h : O => ∃ r : K, r ≠ 0 ∧ z_O h = r • z₀),
              c h * w_O h i := by
          refine Finset.sum_bij (fun (h' : C₀) _ => h'.1)
            (fun h' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.2⟩)
            (fun a b _ _ h => Subtype.ext h)
            (fun h hh => ⟨⟨h, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij, ← hsplit, hsum_all]
      · push Not at hi_supp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro h' _; simp [hi_supp h']
    have hli_C₀ : LinearIndependent K (fun h' : C₀ => w_O h'.1) := by
      have hcomp : (fun h' : C₀ => w_O h'.1) = ev ∘ (fun h' : C₀ => (lam_O h'.1).domRestrict B_f) := rfl
      rw [hcomp]
      exact (hclass_indep z₀ hz₀).map' ev (LinearMap.ker_eq_bot.mpr hev_inj)
    have hcoeff := (Fintype.linearIndependent_iff.mp hli_C₀) (fun h' : C₀ => c h'.1) hC₀_zero
    exact hcoeff ⟨h₀, 1, one_ne_zero, (one_smul K z₀).symm⟩
  have hdom_li : LinearIndependent K (fun h : O => (lam_O h).domRestrict B_f) :=
    LinearIndependent.of_comp ev hw_li
  have hcard_le := hdom_li.fintype_card_le_finrank
  have hdual_dim : finrank K (B_f →ₗ[K] K) = finrank K B_f := by
    rw [Module.finrank_linearMap, finrank_self, mul_one]
  omega

/-- Arbitrary-`[Field K]` `seven_plane_common_input_eleven_excluded.md`:
    combines `W56`'s `cross_capacity_joint_substitution_bound` (`R_rect = 9, r = 11 ⇒ q + u + v ≤ 2`)
    with `2 ≤ q + u` (`F`-span dimension `2`) and `q < 2 → 1 ≤ v` (`π_G(y ⊗ f)` rank `2`) to force
    `q = 2, u = 0, v = 0`, placing `3` non-leaking `I`-labels, `3` ordinary `O`-labels, and `2`
    quotient-killed `G`-labels (`3 + 3 + 2 = 8` disjoint labels) inside the same physical cross
    `C_cross` (`≤ 7`), contradiction! -/
theorem seven_plane_common_input_eleven_excluded
    (q u v : ℕ)
    (hjoint : 9 + u + v + q ≤ 11)
    (hF2 : 2 ≤ q + u)
    (hv_ge : q < 2 → 1 ≤ v)
    (C_cross N_set O_set Q₂_set : Set I)
    (hdisj_NO : Disjoint N_set O_set)
    (hdisj_NQ : Disjoint N_set Q₂_set)
    (hdisj_OQ : Disjoint O_set Q₂_set)
    (hN3 : N_set.ncard = 3) (hO3 : O_set.ncard = 3)
    (hQ2 : q = 2 → Q₂_set.ncard = 2)
    (hsub : q = 2 → N_set ∪ O_set ∪ Q₂_set ⊆ C_cross)
    (hcross7 : C_cross.ncard ≤ 7) :
    False := by
  have hq2 : q = 2 := by
    by_contra hne
    have hqlt : q < 2 := by omega
    have hv1 := hv_ge hqlt
    omega
  have hQcard : Q₂_set.ncard = 2 := hQ2 hq2
  have hdisj_NO_Q : Disjoint (N_set ∪ O_set) Q₂_set := Disjoint.union_left hdisj_NQ hdisj_OQ
  have hcard_union : (N_set ∪ O_set ∪ Q₂_set).ncard = 8 := by
    rw [Set.ncard_union_eq hdisj_NO_Q (Set.toFinite (N_set ∪ O_set)) (Set.toFinite Q₂_set),
      Set.ncard_union_eq hdisj_NO (Set.toFinite N_set) (Set.toFinite O_set),
      hN3, hO3, hQcard]
  have hle := Set.ncard_le_ncard (hsub hq2) (Set.toFinite C_cross)
  omega

end CommonInputExclusions
end MMRank.ExactAlgorithm
