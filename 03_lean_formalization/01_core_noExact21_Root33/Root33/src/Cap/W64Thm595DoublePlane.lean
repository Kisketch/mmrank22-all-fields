import Cap.W64PlaneCapThm595Aux

set_option autoImplicit false


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
universe uK
section DoublePlaneCoreW64
variable {K : Type uK} {I : Type*} [Field K] [Fintype I]
private lemma trace_mul_vecMulVec_w64 {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix P Q K) (y : Q → K) (x₀ : P → K) : trace (M * vecMulVec y x₀) = x₀ ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
private lemma dotProduct_mulVec_eq_vecMul_w64 {P Q : Type*} [Fintype P] [Fintype Q] (x₀ : P → K) (M : Matrix P Q K) (y : Q → K) : x₀ ⬝ᵥ (M *ᵥ y) = (x₀ ᵥ* M) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
private lemma trace_vecMulVec_mul_w64 {P Q : Type*} [Fintype P] [Fintype Q] (a : P → K) (b : Q → K) (C : Matrix Q P K) : trace (vecMulVec a b * C) = b ⬝ᵥ (C *ᵥ a) := by rw [trace_mul_comm, trace_mul_vecMulVec_w64]
private lemma trace_vecMulVec_mul_vecMul_w64 {P Q : Type*} [Fintype P] [Fintype Q] (a : P → K) (b : Q → K) (C : Matrix Q P K) : trace (vecMulVec a b * C) = a ⬝ᵥ (b ᵥ* C) := by rw [trace_vecMulVec_mul_w64, dotProduct_mulVec_eq_vecMul_w64, dotProduct_comm]
private noncomputable def lagrangeListW64 {J : Type*} (α : J → Fin 3 → K) (y_sep : Fin 3 → K)
    (g : Fin 3 → K) : List (Fin 3 → K) → (J → K) →ₗ[K] (J → K)
  | [] => LinearMap.id
  | h :: hs =>
    if h = g then lagrangeListW64 α y_sep g hs
    else ((h ⬝ᵥ y_sep - g ⬝ᵥ y_sep)⁻¹ •
      ((h ⬝ᵥ y_sep) • (LinearMap.id : (J → K) →ₗ[K] (J → K)) - sevenPlaneDiagOp α y_sep)).comp
        (lagrangeListW64 α y_sep g hs)
private lemma lagrangeList_inv_w64 {J : Type*} (α : J → Fin 3 → K) (y_sep : Fin 3 → K)
    (S : Submodule K (J → K)) (hinv : ∀ y, ∀ s ∈ S, sevenPlaneDiagOp α y s ∈ S)
    (g : Fin 3 → K) : ∀ hs s, s ∈ S → lagrangeListW64 α y_sep g hs s ∈ S
  | [], _, hsS => hsS
  | h :: hs, s, hsS => by
    unfold lagrangeListW64; split_ifs with heq
    · exact lagrangeList_inv_w64 α y_sep S hinv g hs s hsS
    · have ht := lagrangeList_inv_w64 α y_sep S hinv g hs s hsS
      exact S.smul_mem _ (S.sub_mem (S.smul_mem _ ht) (hinv y_sep _ ht))
private lemma lagrangeList_self_w64 {J : Type*} (α : J → Fin 3 → K) (y_sep : Fin 3 → K)
    (g : Fin 3 → K) (j : J) (hj : α j = g) (s : J → K) :
    ∀ hs, (∀ h ∈ hs, h ≠ g → h ⬝ᵥ y_sep - g ⬝ᵥ y_sep ≠ 0) →
      (lagrangeListW64 α y_sep g hs s) j = s j
  | [], _ => rfl
  | h :: hs, hsep => by
    unfold lagrangeListW64; split_ifs with heq
    · exact lagrangeList_self_w64 α y_sep g j hj s hs fun k hk => hsep k (List.mem_cons_of_mem _ hk)
    · have ih := lagrangeList_self_w64 α y_sep g j hj s hs fun k hk => hsep k (List.mem_cons_of_mem _ hk)
      have hnz := hsep h List.mem_cons_self heq
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sevenPlaneDiagOp, LinearMap.coe_mk, AddHom.coe_mk, hj, ih]
      rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
private lemma lagrangeList_zero_w64 {J : Type*} (α : J → Fin 3 → K) (y_sep : Fin 3 → K)
    (g : Fin 3 → K) (j : J) (hneq : α j ≠ g) (s : J → K) :
    ∀ hs, α j ∈ hs → (lagrangeListW64 α y_sep g hs s) j = 0
  | [], hm => False.elim (List.not_mem_nil hm)
  | h :: hs, hm => by
    unfold lagrangeListW64; split_ifs with heq
    · rcases List.mem_cons.mp hm with rfl | htail
      · exact False.elim (hneq heq)
      · exact lagrangeList_zero_w64 α y_sep g j hneq s hs htail
    · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sevenPlaneDiagOp]
      rcases List.mem_cons.mp hm with rfl | htail
      · simp
      · simp [lagrangeList_zero_w64 α y_sep g j hneq s hs htail]
private lemma trace_z1_slice_w64 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    {G J : Set I} (hJ_def : J = Gᶜ) {G_idx : Type*} (grp : J → G_idx) (g : G_idx)
    (z₁ : Fin 3 → K) (hV_out_Z : ∀ i ∈ G, alg.V i *ᵥ z₁ = 0)
    (C : Matrix (Fin 3) (Fin 3) K) (hvan : ∀ j : J, grp j ≠ g → trace (alg.W j.1 * C) = 0)
    (A : Matrix (Fin 3) (Fin 3) K) (c : Fin 3) :
    (A *ᵥ (C *ᵥ z₁)) c = ∑ j : {j : J // grp j = g},
      (trace (alg.U j.1.1 * A) * trace (alg.W j.1.1 * C)) * (alg.V j.1.1 *ᵥ z₁) c := by
  classical
  have he := congrArg (fun M => trace (M * C)) (alg.exact_formula A (vecMulVec z₁ (Pi.single c 1)))
  have hlhs : trace ((vecMulVec z₁ (Pi.single c 1) * A) * C) = (A *ᵥ (C *ᵥ z₁)) c := by
    rw [trace_mul_comm _ C, ← Matrix.mul_assoc C, show C * vecMulVec z₁ (Pi.single c 1) =
      vecMulVec (C *ᵥ z₁) (Pi.single c 1) from by ext r k; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc],
      trace_vecMulVec_mul_w64, single_dotProduct, one_mul]
  rw [hlhs, Coefficients.evaluate, Matrix.sum_mul, trace_sum] at he
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => ∃ hj : i ∈ J, grp ⟨i, hj⟩ = g)] at he
  have hrest0 : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ ∃ hj : i ∈ J, grp ⟨i, hj⟩ = g),
      trace (((trace (alg.U i * A) * trace (alg.V i * vecMulVec z₁ (Pi.single c 1))) • alg.W i) * C)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hn := (Finset.mem_filter.mp hi).2
      by_cases hiG : i ∈ G
      · have hVz : trace (alg.V i * vecMulVec z₁ (Pi.single c 1)) = 0 := by
          rw [trace_mul_vecMulVec_w64, hV_out_Z i hiG, dotProduct_zero]
        simp [hVz]
      · have hiJ : i ∈ J := by rw [hJ_def]; exact hiG
        simp [trace_smul, hvan ⟨i, hiJ⟩ (fun h => hn ⟨hiJ, h⟩)]
  rw [hrest0, add_zero] at he; rw [he]
  symm; refine Finset.sum_bij (fun j _ => j.1.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1.2, j.2⟩)
    (fun j₁ _ j₂ _ h => Subtype.ext (Subtype.ext h))
    (fun x hx => have h := (Finset.mem_filter.mp hx).2; ⟨⟨⟨x, h.1⟩, h.2⟩, Finset.mem_univ _, rfl⟩) (fun j _ => ?_)
  have hV0 : trace (alg.V j.1.1 * vecMulVec z₁ (Pi.single c 1)) = (alg.V j.1.1 *ᵥ z₁) c := by
    rw [trace_mul_vecMulVec_w64, single_dotProduct, one_mul]
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, hV0]; ring
private lemma group_four_all_nonzero_w64 {g_set : Type*} [Fintype g_set] (hcard4 : Fintype.card g_set = 4)
    (v : g_set → (Fin 3 → K)) (k : g_set → K) (hk_ne : ∃ j, k j ≠ 0) (hk_rel : (∑ j : g_set, k j • v j) = 0)
    (hcov : ∀ a : Fin 3 → K, ∃ μ : g_set → K, (∀ j, k j = 0 → μ j = 0) ∧ a = ∑ j, μ j • v j) :
    ∀ j, k j ≠ 0 := fun j hkj0 => by
  classical
  let nzSub := Finset.univ.filter (fun x : g_set => k x ≠ 0)
  have hss : nzSub ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq => by
    have hm : j ∈ nzSub := heq ▸ Finset.mem_univ j; exact (Finset.mem_filter.mp hm).2 hkj0
  have hlt4 : nzSub.card ≤ 3 := by have hc := Finset.card_lt_card hss; rw [Finset.card_univ, hcard4] at hc; omega
  obtain ⟨x₀, hx₀_nz⟩ := hk_ne
  have hx₀ : x₀ ∈ nzSub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_nz⟩
  have hrel_nz : (∑ x ∈ nzSub, k x • v x) = 0 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => by
      simp only [nzSub, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx; rw [hx, zero_smul]).trans hk_rel
  have hx₀_sp : v x₀ ∈ Submodule.span K (v '' ↑(nzSub.erase x₀)) := by
    rw [← Finset.add_sum_erase nzSub _ hx₀] at hrel_nz; have h1 := eq_neg_of_add_eq_zero_left hrel_nz
    have h_eq : v x₀ = ∑ x ∈ nzSub.erase x₀, (-(k x₀)⁻¹ * k x) • v x :=
      calc v x₀ = (k x₀)⁻¹ • (k x₀ • v x₀) := by rw [smul_smul, inv_mul_cancel₀ hx₀_nz, one_smul]
        _ = (k x₀)⁻¹ • (-∑ x ∈ nzSub.erase x₀, k x • v x) := by rw [h1]
        _ = _ := by rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by rw [← neg_smul, smul_smul, neg_mul]
    rw [h_eq]; exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ Submodule.span K (v '' ↑(nzSub.erase x₀)) := by
    intro a _; obtain ⟨μ, hμ0, rfl⟩ := hcov a; apply Submodule.sum_mem; intro x _
    by_cases hx : x ∈ nzSub
    · by_cases hxx : x = x₀; subst hxx; exact Submodule.smul_mem _ _ hx₀_sp; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, Finset.mem_erase.mpr ⟨hxx, hx⟩, rfl⟩)
    · rw [hμ0 x (by_contra fun hne => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)), zero_smul]; exact Submodule.zero_mem _
  have hdim_3 := Submodule.finrank_mono htop_le
  have hdim_le2 : finrank K (Submodule.span K (v '' ↑(nzSub.erase x₀))) ≤ (nzSub.erase x₀).card := by
    rw [Set.image_eq_range]; exact (finrank_range_le_card (fun x : ↥(nzSub.erase x₀) => v x.1)).trans (by rw [Fintype.card_coe])
  have hcer := Finset.card_erase_of_mem hx₀; rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_3; omega
private lemma double_plane_g0_bipartite_w64 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) {G J : Set I} (hJ_def : J = Gᶜ) {G_idx : Type uK}
    (grp : J → G_idx) (g₀ : G_idx) (z₁ : Fin 3 → K) (hV_out_Z : ∀ i ∈ G, alg.V i *ᵥ z₁ = 0) (x₀ : Fin 3 → K)
    (hS_le : ∀ s ∈ (sevenPlaneMapB alg J).ker, (∑ j : J, s j • alg.V j.1) = 0) (S_sub : Submodule K (J → K)) (hSub_le : S_sub ≤ (sevenPlaneMapB alg J).ker)
    (c_y : J → K) (hc_nz : ∀ j, c_y j ≠ 0) (qMap_cod : oldOutSubspace x₀ →ₗ[K] S_sub) (hq_form : ∀ C j, (qMap_cod C).1 j = c_y j * trace (alg.W j.1 * C.1))
    (σ : S_sub →ₗ[K] oldOutSubspace x₀) (hqσ : qMap_cod.comp σ = LinearMap.id) (P_map : (Fin 3 → K) →ₗ[K] Module.Dual K S_sub)
    (hP_qMap : ∀ (f : Fin 3 → K) (C : oldOutSubspace x₀), P_map f (qMap_cod C) = f ⬝ᵥ (C.1 *ᵥ z₁)) (K_g0 : Submodule K S_sub)
    (hKg_supp : ∀ τ : K_g0, ∀ j : J, grp j ≠ g₀ → τ.1.1 j = 0) (hdK1 : finrank K K_g0 = 1) (proj_g0 : S_sub →ₗ[K] K_g0)
    (hPn0 : ∃ s₀ f₀, P_map f₀ (proj_g0 s₀).1 ≠ 0) (hcard4 : (Finset.univ.filter (fun j : J => grp j = g₀)).card = 4) :
    Submodule.span K (Set.range (fun j : {j : J // grp j = g₀} => alg.V j.1.1 *ᵥ z₁)) = ⊤ ∧
    ∃ k : {j : J // grp j = g₀} → K, (∀ j, k j ≠ 0) ∧ (∑ j : {j : J // grp j = g₀}, k j • (alg.V j.1.1 *ᵥ z₁)) = 0 := by
  classical
  obtain ⟨s₀, f₀, hf₀⟩ := hPn0; obtain ⟨s_₀, hs₀_mem, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show K_g0 ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hdK1; omega)
  let τ₀ : K_g0 := ⟨s_₀, hs₀_mem⟩; have hτ₀_ne : τ₀ ≠ 0 := fun h => hs₀_ne (congrArg Subtype.val h)
  let C₀ := σ τ₀.1; have hC₀_q : qMap_cod C₀ = τ₀.1 := LinearMap.congr_fun hqσ τ₀.1
  have hw₀_ne : C₀.1 *ᵥ z₁ ≠ 0 := fun hw => by
    have : ∀ f, P_map f τ₀.1 = 0 := fun f => by rw [← hC₀_q, hP_qMap, hw, dotProduct_zero]
    have hsp := eq_span_singleton_of_mem_of_finrank_eq_one hdK1 hs₀_mem hs₀_ne
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ (proj_g0 s₀).2 : (proj_g0 s₀).1 ∈ Submodule.span K {s_₀})
    exact hf₀ (by rw [← hc, map_smul, smul_eq_mul, this f₀, mul_zero])
  have hV_rel : (∑ j : {j : J // grp j = g₀}, τ₀.1.1 j.1 • (alg.V j.1.1 *ᵥ z₁)) = 0 := by
    have hS := hS_le τ₀.1.1 (hSub_le τ₀.1.2); have hV0 : (∑ j : J, τ₀.1.1 j • alg.V j.1) *ᵥ z₁ = 0 := by rw [hS, Matrix.zero_mulVec]
    rw [Matrix.sum_mulVec] at hV0
    have hrest0 : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g₀), (τ₀.1.1 j • alg.V j.1) *ᵥ z₁) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hKg_supp τ₀ j (Finset.mem_filter.mp hj).2, zero_smul, Matrix.zero_mulVec]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp j = g₀), hrest0, add_zero] at hV0; rw [← hV0]
    exact Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩) (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩) (fun j _ => (Matrix.smul_mulVec _ _ _).symm)
  have hC₀_v : ∀ a : Fin 3 → K, ∃ μ : {j : J // grp j = g₀} → K, (∀ j, τ₀.1.1 j.1 = 0 → μ j = 0) ∧ a = ∑ j : {j : J // grp j = g₀}, μ j • (alg.V j.1.1 *ᵥ z₁) := fun a => by
    obtain ⟨w_star, hw_star⟩ := exists_dotProduct_eq_one (C₀.1 *ᵥ z₁) hw₀_ne
    have hvan : ∀ j : J, grp j ≠ g₀ → trace (alg.W j.1 * C₀.1) = 0 := fun j hj =>
      (mul_eq_zero.mp (by rw [← hq_form C₀ j, hC₀_q]; exact hKg_supp τ₀ j hj)).resolve_left (hc_nz j)
    refine ⟨fun j => trace (alg.U j.1.1 * vecMulVec a w_star) * trace (alg.W j.1.1 * C₀.1),
      fun j hj0 => by dsimp only; have h1 : c_y j.1 * trace (alg.W j.1.1 * C₀.1) = 0 := by rw [← hq_form C₀ j.1, hC₀_q]; exact hj0
                      rw [(mul_eq_zero.mp h1).resolve_left (hc_nz j.1), mul_zero], by
      ext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ j : {j : J // grp j = g₀}, (trace (alg.U j.1.1 * vecMulVec a w_star) * trace (alg.W j.1.1 * C₀.1)) * (alg.V j.1.1 *ᵥ z₁) c) =
        (vecMulVec a w_star *ᵥ (C₀.1 *ᵥ z₁)) c from by convert (trace_z1_slice_w64 alg hJ_def grp g₀ z₁ hV_out_Z C₀.1 hvan (vecMulVec a w_star) c).symm]
      simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, mul_assoc, ← Finset.mul_sum]; have hdot : (∑ i : Fin 3, w_star i * ∑ x : Fin 3, C₀.1 i x * z₁ x) = 1 := hw_star; rw [hdot, mul_one]⟩
  have hspan_all : Submodule.span K (Set.range (fun j : {j : J // grp j = g₀} => alg.V j.1.1 *ᵥ z₁)) = ⊤ := by
    rw [eq_top_iff]; intro a _; obtain ⟨μ, _, rfl⟩ := hC₀_v a; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hne_nz : ∃ j : {j : J // grp j = g₀}, τ₀.1.1 j.1 ≠ 0 := by
    by_contra! h_empty; apply hτ₀_ne; apply Subtype.ext; apply Subtype.ext; ext x; by_cases hx : grp x = g₀; exact h_empty ⟨x, hx⟩; exact hKg_supp τ₀ x hx
  have hcard_gs : Fintype.card {j : J // grp j = g₀} = 4 := by rw [Fintype.card_subtype]; convert hcard4
  exact ⟨hspan_all, fun j => τ₀.1.1 j.1, group_four_all_nonzero_w64 hcard_gs
    (fun j : {j : J // grp j = g₀} => alg.V j.1.1 *ᵥ z₁) (fun j : {j : J // grp j = g₀} => τ₀.1.1 j.1) hne_nz hV_rel hC₀_v, hV_rel⟩
private theorem dp_image_bound (k X Y : Type*) [Field k]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X] [AddCommGroup Y] [Module k Y]
    (f : X →ₗ[k] Y) (P : Submodule k X) (hle : P ≤ f.ker)
    (hs : Function.Surjective f) : finrank k Y + finrank k P ≤ finrank k X := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
  exact (Nat.add_le_add_left (Submodule.finrank_mono hle) _).trans h.le

private theorem dp_kernel_injective (k : Type*) (X Y : Type*) [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (f : X →ₗ[k] Y) (h : ∀ x ∈ f.ker, x = 0) : Function.Injective f := by
  exact LinearMap.ker_eq_bot.mp (le_antisymm (fun x hx => h x hx) bot_le)

private theorem dp_dual_finrank
    (k : Type*) (v : Type*) [Field k] [AddCommGroup v] [Module k v] [Module.Finite k v] :
    finrank k (Module.Dual k v) = finrank k v := by
  rw [Subspace.dual_finrank_eq]

private noncomputable def dp_fin_basis
    (k : Type*) (v : Type*) [Field k] [AddCommGroup v] [Module k v] [Module.Finite k v]
    {n : ℕ} (h : finrank k v = n) : Basis (Fin n) k v :=
  Module.finBasisOfFinrankEq k v h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- `[Infinite K]` one-sided `(3, 1, 4)` spectral grouping on a `9`-label plane with `h = 2`. -/
theorem double_plane_nine_one_sided_w64 [Infinite K] (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F Z0star : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G J : Set I)
    (hG_def : G = {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) (hJ_def : J = Gᶜ) (hG9 : G.ncard = 9)
    (hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3) (x₀ : Fin 3 → K) (hx₀_ne : x₀ ≠ 0) (hx₀_mem : x₀ ∈ coordinateOrthogonal F)
    (z₁ : Fin 3 → K) (hz₁_ne : z₁ ≠ 0) (hZ_kill_T : ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z₁ = 0)
    (_hV_in_Z : ∀ i ∈ G, alg.V i ∈ matricesInto (S := Fin 3) Z0star) (hV_out_Z : ∀ i ∈ G, alg.V i *ᵥ z₁ = 0)
    (hcross7 : {i : I | alg.W i ∈ crossSubspace x₀ z₁}.ncard ≤ 7) :
    ∃ (G_idx : Type uK) (_ : Fintype G_idx) (dirs : G_idx → Fin 3 → K) (grp : J → G_idx) (act : Finset G_idx),
      act.card = 3 ∧ (∀ g ∈ act, (Finset.univ.filter (fun j : J => grp j = g)).card = 4) ∧
      (∀ j : J, ∃ c : K, c ≠ 0 ∧ x₀ ᵥ* alg.U j.1 = c • dirs (grp j)) ∧
      (∀ g₀ ∈ act, Submodule.span K (Set.range (fun j : {j : J // grp j = g₀} => alg.V j.1.1 *ᵥ z₁)) = ⊤ ∧
        ∃ k : {j : J // grp j = g₀} → K, (∀ j, k j ≠ 0) ∧ (∑ j : {j : J // grp j = g₀}, k j • (alg.V j.1.1 *ᵥ z₁)) = 0) := by
  classical
  have hx₀_U : ∀ i ∈ G, x₀ ᵥ* alg.U i = 0 := fun i hi => by
    rw [hG_def] at hi; exact (mem_matricesInto F _).mp hi |> fun h => by
      ext c; have hm := h ⟨Pi.single c 1, rfl⟩; have hd2 : (alg.U i).transpose.vecMulLinear (Pi.single c (1 : K)) ⬝ᵥ x₀ = 0 := hx₀_mem _ hm
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hd2
  have hα_raw_ne : ∀ j : J, x₀ ᵥ* alg.U j.1 ≠ 0 := fun j hz => by
    have hj_notG : j.1 ∉ G := hJ_def ▸ j.2; apply hj_notG; rw [hG_def]; change (alg.U j.1).transpose ∈ matricesInto (S := Fin 3) F
    rw [mem_matricesInto]; rintro _ ⟨y, rfl⟩
    have hdot : ((alg.U j.1).transpose.vecMulLinear y) ⬝ᵥ x₀ = 0 := by
      have h1 : ((alg.U j.1).transpose.vecMulLinear y) ⬝ᵥ x₀ = (x₀ ᵥ* alg.U j.1) ⬝ᵥ y := by
        simp only [Matrix.vecMulLinear_apply, Matrix.mulVec, Matrix.vecMul, Matrix.transpose_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hz, zero_dotProduct]
    have hdouble : F = coordinateOrthogonal (coordinateOrthogonal F) :=
      Submodule.eq_of_le_of_finrank_eq (fun v hv w hw => by change w ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hw v hv)
        (by rw [finrank_coordinateOrthogonal, finrank_coordinateOrthogonal, Fintype.card_fin, hF])
    rw [hdouble]; intro w hw; have horth : finrank K (coordinateOrthogonal F) = 1 := by rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
    rw [eq_span_singleton_of_mem_of_finrank_eq_one horth hx₀_mem hx₀_ne] at hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change (c • x₀) ⬝ᵥ ((alg.U j.1).transpose.vecMulLinear y) = 0; rw [smul_dotProduct, smul_eq_mul, dotProduct_comm x₀, hdot, mul_zero]
  let evalForm : J → (Fin 3 → K) →ₗ[K] K := fun j =>
    { toFun := fun y => (x₀ ᵥ* alg.U j.1) ⬝ᵥ y, map_add' := dotProduct_add _, map_smul' := fun r y => dotProduct_smul r _ y }
  obtain ⟨y₀, _, hy₀_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (⊤ : Submodule K (Fin 3 → K)) evalForm fun j => by
    obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (x₀ ᵥ* alg.U j.1) (hα_raw_ne j)
    exact ⟨y, Submodule.mem_top, by change (x₀ ᵥ* alg.U j.1) ⬝ᵥ y ≠ 0; rw [dotProduct_comm, hy]; exact one_ne_zero⟩
  let α : I → (Fin 3 → K) := fun i => if i ∈ J then (((x₀ ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U i) else 0
  have hy₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1 := fun j hj => by
    simp only [α, hj, ↓reduceIte, smul_dotProduct, smul_eq_mul]; exact inv_mul_cancel₀ (hy₀_nz ⟨j, hj⟩)
  have hB9 : finrank K (sevenPlaneMapB alg J).range = 9 := by
    rw [hJ_def, hG_def]; exact alg.seven_plane_mapB_range_eq_nine F hF
  have hJcard_set : J.ncard = 12 := by
    have hs := Set.ncard_add_ncard_compl G; rw [← hJ_def, hG9, Nat.card_eq_fintype_card, hl] at hs; omega
  have hJcard : Fintype.card J = 12 := by rw [Set.fintypeCard_eq_ncard, hJcard_set]
  have hKB3 : finrank K (sevenPlaneMapB alg J).ker = 3 := by
    have hd := (sevenPlaneMapB alg J).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, hJcard, hB9] at hd; omega
  let S := (sevenPlaneMapB alg J).ker
  obtain ⟨hCold6, hT_le_Cold⟩ := by
    have := alg.seven_plane_old_output_subspace_le F x₀ hx₀_ne hx₀_mem; rwa [← hG_def] at this
  let qMap : oldOutSubspace x₀ →ₗ[K] (J → K) :=
    { toFun := fun C j => ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) * trace (alg.W j.1 * C.1)
      map_add' := fun _ _ => by ext j; simp [trace_add, mul_add]
      map_smul' := fun _ _ => by ext j; simp [trace_smul, smul_eq_mul]; ring }
  have hQ_le : qMap.range ≤ (sevenPlaneExtMapE alg α J).ker := by
    rintro _ ⟨C, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro y; ext r c
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.single c r (1 : K)
    have hBtr : ∀ M : Matrix (Fin 3) (Fin 3) K, trace (M * B) = M r c := fun M => by
      fin_cases r <;> fin_cases c <;> simp [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
    rw [← hBtr ((sevenPlaneExtMapE alg α J (qMap C)) y)]
    have he := congrArg (fun M => trace (M * C.1)) (alg.exact_formula (vecMulVec y x₀) B)
    have hlhs0 : trace ((B * vecMulVec y x₀) * C.1) = 0 := by
      have hm : (B * vecMulVec y x₀) * C.1 = vecMulVec (B *ᵥ y) (x₀ ᵥ* C.1) := by
        rw [show B * vecMulVec y x₀ = vecMulVec (B *ᵥ y) x₀ from by
          ext p q; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring]
        ext p q; simp [Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
      have hCx : x₀ ᵥ* C.1 = 0 := C.2; rw [hm, hCx]
      simp [Matrix.trace, vecMulVec]
    rw [hlhs0, Coefficients.evaluate, Matrix.sum_mul, trace_sum] at he
    change 0 = ∑ i : I, trace (((trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) • alg.W i) * C.1) at he
    have hsumJ : (∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1)) = 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ J)) (by intro i; simp)
        (fun i => (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) * trace (alg.W i * C.1))]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ J)] at he
      have hg0 : (∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ J), trace (((trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) • alg.W i) * C.1)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hiG : i ∈ G := by have hn := (Finset.mem_filter.mp hi).2; rw [hJ_def] at hn; exact not_not.mp hn
          have htr : trace (alg.U i * vecMulVec y x₀) = 0 := by
            rw [trace_mul_vecMulVec_w64, dotProduct_mulVec_eq_vecMul_w64, hx₀_U i hiG, zero_dotProduct]
          simp [htr]
      rw [hg0, add_zero] at he; simpa [Matrix.smul_mul, trace_smul, smul_eq_mul] using he.symm
    have hEeq : trace (((sevenPlaneExtMapE alg α J (qMap C)) y) * B) =
        ∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1) := by
      simp only [sevenPlaneExtMapE, Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, Matrix.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change trace ((qMap C j • ((α j.1 ⬝ᵥ y) • alg.V j.1)) * B) = _
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, qMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hαj : α j.1 = (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U j.1) := by simp [α, j.2]
      have hU_tr : trace (alg.U j.1 * vecMulVec y x₀) = (x₀ ᵥ* alg.U j.1) ⬝ᵥ y := by
        rw [trace_mul_vecMulVec_w64, dotProduct_mulVec_eq_vecMul_w64]
      rw [hαj, smul_dotProduct, smul_eq_mul, hU_tr,
        show ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀ * trace (alg.W j.1 * C.1)) *
            ((((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹ * ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y)) * trace (alg.V j.1 * B)) =
          (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) * ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) *
            (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1)) from by ring,
        mul_inv_cancel₀ (show (x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀ ≠ 0 from hy₀_nz j), one_mul]
    rw [hEeq, hsumJ]; simp
  have hker_q : qMap.ker.map (oldOutSubspace x₀).subtype = alg.toCoefficients.supportedTests G := by
    ext C; constructor
    · rintro ⟨⟨C, hC_old⟩, hkerC, rfl⟩; rw [Coefficients.mem_supportedTests]; intro j hjG
      have hjJ : j ∈ J := by rw [hJ_def]; exact hjG
      exact (mul_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hkerC) ⟨j, hjJ⟩)).resolve_left (hy₀_nz ⟨j, hjJ⟩)
    · intro hC; refine ⟨⟨C, hT_le_Cold hC⟩, ?_, rfl⟩; ext j
      have hj_notG : j.1 ∉ G := hJ_def ▸ j.2
      exact mul_eq_zero_of_right _ ((Coefficients.mem_supportedTests _ _ _).mp hC j.1 hj_notG)
  have hQ_dim3 : finrank K qMap.range = 3 := by
    have hd := qMap.finrank_range_add_finrank_ker
    rw [← (oldOutSubspace x₀).finrank_map_subtype_eq qMap.ker, hker_q, hT3, hCold6] at hd; omega
  have hker_le_B : (sevenPlaneExtMapE alg α J).ker ≤ S := seven_plane_ext_kernel_le_B_kernel alg α J y₀ hy₀
  have hq_eq_S : qMap.range = S :=
    Submodule.eq_of_le_of_finrank_eq (hQ_le.trans hker_le_B) (by rw [hQ_dim3, hKB3])
  have hE_eq_S : (sevenPlaneExtMapE alg α J).ker = S := by
    have h1 := Submodule.finrank_mono hQ_le; have h2 := Submodule.finrank_mono hker_le_B
    exact Submodule.eq_of_le_of_finrank_eq hker_le_B (by rw [hKB3] at h2 ⊢; rw [hQ_dim3] at h1; omega)
  have hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ S := fun y s hs => by
    rw [← hE_eq_S] at hs; exact (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J s).mp hs y
  let G_dirs : Finset (Fin 3 → K) := Finset.univ.image (fun j : J => α j.1)
  let pairType := {p : G_dirs × G_dirs // p.1 ≠ p.2}
  let diffForm : pairType → (Fin 3 → K) →ₗ[K] K := fun p =>
    { toFun := fun y => (p.1.1.1 - p.1.2.1) ⬝ᵥ y, map_add' := dotProduct_add _, map_smul' := fun r y => dotProduct_smul r _ y }
  obtain ⟨y_sep, _, hy_sep⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (⊤ : Submodule K (Fin 3 → K)) diffForm fun p => by
    have hne : p.1.1.1 - p.1.2.1 ≠ 0 := sub_ne_zero.mpr (fun h => p.2 (Subtype.ext h))
    obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (p.1.1.1 - p.1.2.1) hne
    exact ⟨y, Submodule.mem_top, by change (p.1.1.1 - p.1.2.1) ⬝ᵥ y ≠ 0; rw [dotProduct_comm, hy]; exact one_ne_zero⟩
  have hsep_list : ∀ g ∈ G_dirs, ∀ h ∈ G_dirs.toList, h ≠ g → h ⬝ᵥ y_sep - g ⬝ᵥ y_sep ≠ 0 := fun g hg h hh hne => by
    have hz := hy_sep ⟨(⟨h, Finset.mem_toList.mp hh⟩, ⟨g, hg⟩), fun heq => hne (congrArg Subtype.val heq)⟩
    change (h - g) ⬝ᵥ y_sep ≠ 0 at hz; rwa [sub_dotProduct] at hz
  let K_g : G_dirs → Submodule K S := fun g =>
    { carrier := {s : S | ∀ j : J, α j.1 ≠ g.1 → s.1 j = 0}
      zero_mem' := fun _ _ => rfl, add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      smul_mem' := fun r a ha j hj => by simp [ha j hj] }
  let proj : ∀ g : G_dirs, S →ₗ[K] K_g g := fun g =>
    { toFun := fun s => ⟨⟨lagrangeListW64 (fun j : J => α j.1) y_sep g.1 G_dirs.toList s.1,
          lagrangeList_inv_w64 _ y_sep S hinv g.1 G_dirs.toList s.1 s.2⟩,
        fun j hj => lagrangeList_zero_w64 _ y_sep g.1 j hj s.1 G_dirs.toList
          (Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))⟩
      map_add' := fun s₁ s₂ => Subtype.ext (Subtype.ext (map_add _ s₁.1 s₂.1))
      map_smul' := fun r s => Subtype.ext (Subtype.ext (map_smul _ r s.1)) }
  have hproj_sum : ∀ s : S, (∑ g : G_dirs, (proj g s : S)) = s := fun s => Subtype.ext (funext fun j => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    have hj : α j.1 ∈ G_dirs := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [Finset.sum_eq_single ⟨α j.1, hj⟩]
    · exact lagrangeList_self_w64 _ y_sep (α j.1) j rfl s.1 G_dirs.toList (hsep_list _ hj)
    · intro g _ hne; exact (proj g s).2 j (fun h => hne (Subtype.ext h.symm))
    · intro hm; exact False.elim (hm (Finset.mem_univ _)))
  have hproj_self : ∀ (g : G_dirs) (y : K_g g), proj g y.1 = y := fun g y => Subtype.ext (Subtype.ext (funext fun j => by
    dsimp [proj]; by_cases hj : α j.1 = g.1
    · exact lagrangeList_self_w64 _ y_sep g.1 j hj y.1.1 G_dirs.toList (hsep_list g.1 g.2)
    · rw [lagrangeList_zero_w64 _ y_sep g.1 j hj y.1.1 G_dirs.toList (Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)), y.2 j hj]))
  have hproj_orth : ∀ (g h : G_dirs), g ≠ h → ∀ (y : K_g h), proj g y.1 = 0 := fun g h hne y => Subtype.ext (Subtype.ext (funext fun j => by
    dsimp [proj]; by_cases hj : α j.1 = g.1
    · rw [lagrangeList_self_w64 _ y_sep g.1 j hj y.1.1 G_dirs.toList (hsep_list g.1 g.2)]
      exact y.2 j (fun h2 => hne (Subtype.ext (hj.symm.trans h2)))
    · exact lagrangeList_zero_w64 _ y_sep g.1 j hj y.1.1 G_dirs.toList (Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))))
  let Q_out := Module.Dual K S
  have hQ3 : finrank K Q_out = 3 := by rw [Subspace.dual_finrank_eq]; exact hKB3
  let Q_g : G_dirs → Submodule K Q_out := fun g => ((K_g g).subtype.comp (proj g)).dualMap.range
  let proj_out : ∀ g : G_dirs, Q_out →ₗ[K] Q_g g := fun g =>
    (((K_g g).subtype.comp (proj g)).dualMap).codRestrict (Q_g g) fun φ => ⟨φ, rfl⟩
  have hpsum : ∀ q : Q_out, (∑ g : G_dirs, (proj_out g q : Q_out)) = q := fun q => LinearMap.ext fun s => by
    have hpo : ∀ x : G_dirs, (proj_out x q : Q_out) s = q (proj x s).1 := fun x => rfl
    rw [LinearMap.sum_apply]; simp_rw [hpo]; rw [← map_sum, hproj_sum s]
  have hpself : ∀ (g : G_dirs) (y : Q_g g), proj_out g y.1 = y := fun g y => by
    obtain ⟨φ, hy⟩ := y.2; apply Subtype.ext; apply LinearMap.ext; intro s
    change y.1 (proj g s).1 = y.1 s; rw [← hy]
    change φ (proj g (proj g s).1).1 = φ (proj g s).1; rw [hproj_self g (proj g s)]
  have hporth : ∀ (g h : G_dirs), g ≠ h → ∀ (y : Q_g h), proj_out g y.1 = 0 := fun g h hne y => by
    obtain ⟨φ, hy⟩ := y.2; apply Subtype.ext; apply LinearMap.ext; intro s
    change y.1 (proj g s).1 = 0; rw [← hy]
    change φ (proj h (proj g s).1).1 = 0; rw [hproj_orth h g hne.symm (proj g s), Submodule.coe_zero, map_zero]
  let grp : J → G_dirs := fun j => ⟨α j.1, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  let c_out : J → Q_out := fun j => { toFun := fun s => s.1 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hc_mem : ∀ j : J, c_out j ∈ Q_g (grp j) := fun j => ⟨c_out j, LinearMap.ext fun s => by
    dsimp [c_out]
    have hs := congrArg (fun x : S => x.1 j) (hproj_sum s).symm
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single (grp j)] at hs
    · exact hs.symm
    · intro g _ hne; exact (proj g s).2 j (fun heq => hne (Subtype.ext heq.symm))
    · intro hm; exact False.elim (hm (Finset.mem_univ _))⟩
  let qMap_cod : oldOutSubspace x₀ →ₗ[K] S := qMap.codRestrict S fun C => hq_eq_S ▸ ⟨C, rfl⟩
  have hq_surj : Function.Surjective qMap_cod := fun s => by
    obtain ⟨C, hC⟩ := (hq_eq_S.symm ▸ s.2 : s.1 ∈ qMap.range); exact ⟨C, Subtype.ext hC⟩
  let bS := Module.finBasis K S
  choose C_b hC_b using fun k => hq_surj (bS k)
  let σ : S →ₗ[K] oldOutSubspace x₀ := bS.constr K C_b
  have hqσ : qMap_cod.comp σ = LinearMap.id := bS.ext fun k => by simp [σ, hC_b k]
  let P_map : (Fin 3 → K) →ₗ[K] Q_out :=
    { toFun := fun f =>
        { toFun := fun s => f ⬝ᵥ ((σ s).1 *ᵥ z₁), map_add' := fun _ _ => by rw [map_add, Submodule.coe_add, Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun _ _ => by rw [map_smul, Submodule.coe_smul, Matrix.smul_mulVec, dotProduct_smul]; rfl }
      map_add' := fun f₁ f₂ => LinearMap.ext fun s => add_dotProduct f₁ f₂ _
      map_smul' := fun r f => LinearMap.ext fun s => smul_dotProduct r f _ }
  have hP_qMap : ∀ (f : Fin 3 → K) (C : oldOutSubspace x₀), P_map f (qMap_cod C) = f ⬝ᵥ (C.1 *ᵥ z₁) := fun f C => by
    have hdiff : C.1 - (σ (qMap_cod C)).1 ∈ alg.toCoefficients.supportedTests G := by
      rw [← hker_q]
      have hqm : qMap_cod (C - σ (qMap_cod C)) = 0 := by
        rw [map_sub, show qMap_cod (σ (qMap_cod C)) = qMap_cod C from LinearMap.congr_fun hqσ (qMap_cod C), sub_self]
      exact ⟨C - σ (qMap_cod C), LinearMap.mem_ker.mpr (congrArg Subtype.val hqm), rfl⟩
    have hkill := hZ_kill_T _ hdiff
    change f ⬝ᵥ ((σ (qMap_cod C)).1 *ᵥ z₁) = f ⬝ᵥ (C.1 *ᵥ z₁); rw [Matrix.sub_mulVec, sub_eq_zero] at hkill; rw [hkill]
  have hP_ker : P_map.ker = Submodule.span K {x₀} := by
    apply le_antisymm
    · intro f hf
      have hF_orth : f ∈ coordinateOrthogonal F := fun w hw => by
        have hwx : w ⬝ᵥ x₀ = 0 := hx₀_mem w hw
        obtain ⟨z_ex, hz_ex⟩ := exists_dotProduct_eq_one z₁ hz₁_ne
        let Cw : oldOutSubspace x₀ := ⟨vecMulVec w z_ex, by
          ext c; simp [Matrix.vecMul, vecMulVec, dotProduct]; simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, show (∑ p, x₀ p * w p) = w ⬝ᵥ x₀ from by simp [dotProduct, mul_comm], hwx, zero_mul]⟩
        have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hf) (qMap_cod Cw); rw [hP_qMap] at h0
        have hCwz : Cw.1 *ᵥ z₁ = w := by
          ext r; simp only [Cw, Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct]; simp_rw [mul_assoc]
          rw [← Finset.mul_sum]; change w r * (z_ex ⬝ᵥ z₁) = w r; rw [hz_ex, mul_one]
        rw [hCwz, dotProduct_comm] at h0; exact h0
      have horth1 : finrank K (coordinateOrthogonal F) = 1 := by rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
      rwa [← eq_span_singleton_of_mem_of_finrank_eq_one horth1 hx₀_mem hx₀_ne]
    · rw [Submodule.span_le]; rintro x hx; rw [Set.mem_singleton_iff.mp hx]
      change P_map x₀ = 0; apply LinearMap.ext; intro s
      change x₀ ⬝ᵥ ((σ s).1 *ᵥ z₁) = 0; rw [dotProduct_mulVec_eq_vecMul_w64, (σ s).2, zero_dotProduct]
  let P_out := P_map.range
  have hP2 : finrank K P_out = 2 := by
    have hd := P_map.finrank_range_add_finrank_ker
    rw [hP_ker, finrank_span_singleton hx₀_ne, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    change finrank K P_map.range = 2; omega
  have hcross_sub : {j : J | c_out j ∈ P_out} ⊆ {j : J | alg.W j.1 ∈ crossSubspace x₀ z₁} := fun j hj => by
    obtain ⟨f, hf⟩ := hj
    let γj := (x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀; have hγj : γj ≠ 0 := hy₀_nz j
    let M := γj • alg.W j.1 - vecMulVec z₁ f
    have hM_ann : ∀ C ∈ oldOutSubspace x₀, trace (M * C) = 0 := fun C hC => by
      have hev := LinearMap.congr_fun hf (qMap_cod ⟨C, hC⟩); rw [hP_qMap] at hev
      change f ⬝ᵥ (C *ᵥ z₁) = γj * trace (alg.W j.1 * C) at hev
      rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_vecMulVec_mul_w64, hev, sub_self]
    let trAnn : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
      { toFun := fun g => vecMulVec g x₀, map_add' := fun _ _ => by ext r c; simp [vecMulVec, add_mul],
        map_smul' := fun _ _ => by ext r c; simp [vecMulVec, smul_eq_mul, mul_assoc] }
    have hM_in_ann : M ∈ trAnn.range := by
      let evOldX : Matrix (Fin 3) (Fin 3) K → Module.Dual K (oldOutSubspace x₀) := fun X =>
        { toFun := fun C => trace (X * C.1), map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
          map_smul' := fun _ _ => by simp [Matrix.mul_smul, trace_smul] }
      let evOld : Matrix (Fin 3) (Fin 3) K →ₗ[K] Module.Dual K (oldOutSubspace x₀) :=
        { toFun := evOldX
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [evOldX, Matrix.add_mul, trace_add]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [evOldX, Matrix.smul_mul, trace_smul] }
      have htr_le : trAnn.range ≤ evOld.ker := by
        rintro _ ⟨g, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro C
        change trace (vecMulVec g x₀ * C.1) = 0
        rw [trace_vecMulVec_mul_vecMul_w64, C.2, dotProduct_zero]
      have htr_inj : Function.Injective trAnn := fun g₁ g₂ heq => by
        obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx₀_ne; ext r
        exact mul_right_cancel₀ hc₀ (by simpa [trAnn, vecMulVec] using congrFun (congrFun heq r) c₀)
      have hdim_ker : finrank K evOld.ker ≤ 3 := by
        obtain ⟨C_sub, hC_sub⟩ := Submodule.exists_isCompl (oldOutSubspace x₀)
        have hsurj : Function.Surjective evOld := fun ψ => by
          obtain ⟨X, hX⟩ := trace_repr_w62 (ψ.comp ((oldOutSubspace x₀).projectionOnto C_sub hC_sub))
          exact ⟨X, LinearMap.ext fun C => (hX C.1).symm.trans (congrArg ψ ((oldOutSubspace x₀).projectionOnto_apply_left hC_sub C))⟩
        have hd := evOld.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hCold6,
          Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at hd; omega
      have htr_eq : trAnn.range = evOld.ker := Submodule.eq_of_le_of_finrank_eq htr_le (by
        have hle := Submodule.finrank_mono htr_le
        rw [LinearMap.finrank_range_of_inj htr_inj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle ⊢; omega)
      rw [htr_eq, LinearMap.mem_ker]; exact LinearMap.ext fun C => hM_ann C.1 C.2
    obtain ⟨g, hg⟩ := hM_in_ann
    have hg' : γj • alg.W j.1 - vecMulVec z₁ f = vecMulVec g x₀ := hg.symm
    exact ⟨γj⁻¹ • f, γj⁻¹ • g, by
      have hW : alg.W j.1 = γj⁻¹ • (vecMulVec g x₀ + vecMulVec z₁ f) := by
        rw [← sub_eq_iff_eq_add.mp hg', smul_smul, inv_mul_cancel₀ hγj, one_smul]
      rw [hW]; ext a b; simp [vecMulVec, smul_eq_mul, mul_add]; ring⟩
  have hchi5 : 5 ≤ {j : J | c_out j ∉ P_out}.ncard := by
    let S_in : Set J := {j : J | c_out j ∈ P_out}
    have hle7 : S_in.ncard ≤ 7 := by
      have himg_sub : Subtype.val '' S_in ⊆ {i : I | alg.W i ∈ crossSubspace x₀ z₁} := by
        rintro _ ⟨j, hj, rfl⟩; exact hcross_sub hj
      rw [← Set.ncard_image_of_injective S_in Subtype.val_injective]
      exact (Set.ncard_le_ncard himg_sub (Set.toFinite _)).trans hcross7
    have hcomp := Set.ncard_add_ncard_compl S_in
    have hSc : S_inᶜ = {j : J | c_out j ∉ P_out} := rfl
    rw [hSc, Nat.card_eq_fintype_card, hJcard] at hcomp; omega
  let B_g : G_dirs → Submodule K (Matrix (Fin 3) (Fin 3) K) := fun g =>
    Submodule.span K (Set.range (fun j : {j : J // grp j = g} => alg.V j.1.1))
  let r : G_dirs → ℕ := fun g => finrank K (B_g g)
  let mapBg : ∀ g : G_dirs, ({j : J // grp j = g} → K) →ₗ[K] (Matrix (Fin 3) (Fin 3) K) := fun g =>
    { toFun := fun x => ∑ j : {j : J // grp j = g}, x j • alg.V j.1.1
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have hBg_rng : ∀ g, (mapBg g).range = B_g g := fun g => by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, by simp [mapBg]⟩
  have hKg_equiv : ∀ g : G_dirs, (mapBg g).ker ≃ₗ[K] K_g g := fun g => by
    let fKg : (mapBg g).ker →ₗ[K] K_g g :=
      { toFun := fun x => ⟨⟨fun j => if hj : grp j = g then x.1 ⟨j, hj⟩ else 0, by
            rw [LinearMap.mem_ker]; ext a b; simp only [sevenPlaneMapB, Fintype.linearCombination_apply,
              Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
            have hx0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M a b) (LinearMap.mem_ker.mp x.2)
            simp only [mapBg, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hx0
            have hsum_eq : (∑ j : J, (if hj : grp j = g then x.1 ⟨j, hj⟩ else 0) * alg.V j.1 a b) =
                ∑ j : {j : J // grp j = g}, x.1 j * alg.V j.1.1 a b := by
              have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g),
                  (if hj : grp j = g then x.1 ⟨j, hj⟩ else 0) * alg.V j.1 a b) = 0 :=
                Finset.sum_eq_zero fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2, zero_mul]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp j = g), h0_not, add_zero]
              exact Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
                (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
            rw [hsum_eq, hx0]⟩,
          fun j hj => by dsimp; simp [show grp j ≠ g from fun h => hj (congrArg Subtype.val h)]⟩
        map_add' := fun x₁ x₂ => Subtype.ext (Subtype.ext (funext fun j => by dsimp; split_ifs <;> simp))
        map_smul' := fun r x => Subtype.ext (Subtype.ext (funext fun j => by dsimp; split_ifs <;> simp)) }
    refine LinearEquiv.ofBijective fKg
      ⟨fun x₁ x₂ heq => Subtype.ext (funext fun j => by
          have h := congrFun (congrArg (fun z : K_g g => z.1.1) heq) j.1
          dsimp [fKg] at h; simpa [j.2] using h),
       fun y => ⟨⟨fun j => y.1.1 j.1, by
          rw [LinearMap.mem_ker]; ext a b
          have hy0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M a b) (LinearMap.mem_ker.mp y.1.2)
          simp only [sevenPlaneMapB, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hy0
          simp only [mapBg, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          have hy0_split : (∑ j : {j : J // grp j = g}, y.1.1 j.1 * alg.V j.1.1 a b) = 0 := by
            rw [← Finset.sum_subtype (Finset.univ.filter (fun j : J => grp j = g))
              (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) (fun j => y.1.1 j * alg.V j.1 a b)]
            have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g), y.1.1 j * alg.V j.1 a b) = 0 :=
              Finset.sum_eq_zero fun j hj => by rw [y.2 j (fun hh => (Finset.mem_filter.mp hj).2 (Subtype.ext hh)), zero_mul]
            rw [← hy0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp j = g), h0_not, add_zero]
          exact hy0_split⟩,
          Subtype.ext (Subtype.ext (funext fun j => by
            dsimp [fKg]; split_ifs with h <;> [rfl; exact (y.2 j (fun heq => h (Subtype.ext heq))).symm]))⟩⟩
  have hQg_dim : ∀ g, finrank K (Q_g g) = finrank K (K_g g) := fun g => by
    let evKg : Q_g g →ₗ[K] Module.Dual K (K_g g) :=
      { toFun := fun q => q.1.comp (K_g g).subtype, map_add' := fun _ _ => LinearMap.ext fun _ => rfl,
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    have hbij : Function.Bijective evKg :=
      ⟨fun q₁ q₂ heq => by
        obtain ⟨φ₁, h1⟩ := q₁.2; obtain ⟨φ₂, h2⟩ := q₂.2
        apply Subtype.ext; apply LinearMap.ext; intro s
        have hp := LinearMap.congr_fun heq (proj g s)
        dsimp [evKg, LinearMap.comp_apply, Submodule.coe_subtype] at hp
        rw [← h1, ← h2]; dsimp [LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        rw [← hproj_self g (proj g s)]; rw [← h1, ← h2] at hp; exact hp,
       fun ψ => ⟨proj_out g (ψ.comp (proj g)), LinearMap.ext fun y => by
         change (ψ.comp (proj g)) ((K_g g).subtype (proj g y.1)) = ψ y
         simp [hproj_self g y]⟩⟩
    exact (LinearEquiv.ofBijective evKg hbij).finrank_eq.trans (dp_dual_finrank K (K_g g))
  have hsize : ∀ g : G_dirs, (Finset.univ.filter (fun j : J => grp j = g)).card = r g + finrank K (Q_g g) := fun g => by
    have hd := (mapBg g).finrank_range_add_finrank_ker
    rw [hBg_rng g, (hKg_equiv g).finrank_eq, ← hQg_dim g, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at hd; exact hd.symm
  have hr_le3 : ∀ g : G_dirs, r g ≤ 3 := fun g => by
    let B_notg : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
      Submodule.span K (Set.range (fun j : {j : J // grp j ≠ g} => alg.V j.1.1))
    have hdir : B_g g ⊓ B_notg = ⊥ := by
      rw [eq_bot_iff]; rintro M ⟨hgM, hngM⟩; obtain ⟨x₁, hx₁⟩ := (hBg_rng g).symm ▸ hgM
      have hex2 : ∃ x₂ : J → K, (∀ j, grp j = g → x₂ j = 0) ∧ (∑ j : J, x₂ j • alg.V j.1) = M := by
        clear hgM hx₁; induction hngM using Submodule.span_induction with
        | mem _ h => obtain ⟨j, rfl⟩ := h; exact ⟨Pi.single j.1 1, fun i hi => by simp [Pi.single_apply, show i ≠ j.1 from fun h => j.2 (h ▸ hi)], by simp⟩
        | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
        | add _ _ _ _ ih₁ ih₂ =>
          obtain ⟨y₁, hy₁, hs₁⟩ := ih₁; obtain ⟨y₂, hy₂, hs₂⟩ := ih₂
          exact ⟨y₁ + y₂, fun j hj => by simp [hy₁ j hj, hy₂ j hj], by simp [add_smul, Finset.sum_add_distrib, hs₁, hs₂]⟩
        | smul s _ _ ih =>
          obtain ⟨y, hy, hs⟩ := ih
          refine ⟨s • y, fun j hj => by simp [hy j hj], ?_⟩
          rw [← hs, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [smul_smul]
      obtain ⟨x₂, hx₂_0, hx₂_sum⟩ := hex2
      let x_tot : J → K := fun j => (if h : grp j = g then x₁ ⟨j, h⟩ else 0) - x₂ j
      have hx_ker : x_tot ∈ S := by
        rw [LinearMap.mem_ker]; simp only [sevenPlaneMapB, Fintype.linearCombination_apply, x_tot, sub_smul, Finset.sum_sub_distrib, hx₂_sum]
        have heq : (∑ j : J, (if h : grp j = g then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = M := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp j = g)]
          have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g), (if h : grp j = g then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2, zero_smul]
          rw [h0_not, add_zero, ← hx₁]
          exact Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
            (fun j hj => by simp only [(Finset.mem_filter.mp hj).2, ↓reduceDIte])
        rw [heq, sub_self]
      have h0 : ∀ j : {j : J // grp j = g}, x₁ j = (proj g ⟨x_tot, hx_ker⟩).1.1 j.1 := fun j => by
        have hp_sum := congrArg (fun z : S => z.1 j.1) (hproj_sum ⟨x_tot, hx_ker⟩)
        rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single g] at hp_sum
        · rw [hp_sum]; simp [x_tot, j.2, hx₂_0 j.1 j.2]
        · intro h _ hne; exact (proj h ⟨x_tot, hx_ker⟩).2 j.1 (fun hh => hne (Subtype.ext ((congrArg Subtype.val j.2).symm.trans hh).symm))
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hsum_V : (∑ j : J, (proj g ⟨x_tot, hx_ker⟩).1.1 j • alg.V j.1) = 0 := LinearMap.mem_ker.mp (proj g ⟨x_tot, hx_ker⟩).1.2
      rw [Submodule.mem_bot, ← hx₁]; change (∑ j : {j : J // grp j = g}, x₁ j • alg.V j.1.1) = 0; rw [← hsum_V]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp j = g)]
      have hrest0 : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g), (proj g ⟨x_tot, hx_ker⟩).1.1 j • alg.V j.1) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [(proj g ⟨x_tot, hx_ker⟩).2 j (fun he => (Finset.mem_filter.mp hj).2 (Subtype.ext he)), zero_smul]
      rw [hrest0, add_zero]
      exact (Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
        (fun j hj => by rw [← h0 ⟨j, (Finset.mem_filter.mp hj).2⟩])).symm
    have hsup_top : B_g g ⊔ B_notg = ⊤ := by
      rw [eq_top_iff]; intro M _
      have htop : (sevenPlaneMapB alg J).range = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hB9, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one])
      obtain ⟨x, rfl⟩ := (htop ▸ Submodule.mem_top : M ∈ (sevenPlaneMapB alg J).range)
      simp only [sevenPlaneMapB, Fintype.linearCombination_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp j = g)]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩)))
        (Submodule.mem_sup_right (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩)))
    have hcpl : IsCompl (B_g g) B_notg := ⟨disjoint_iff.mpr hdir, codisjoint_iff.mpr hsup_top⟩
    let P_proj : Matrix (Fin 3) (Fin 3) K →ₗ[K] B_g g := (B_g g).projectionOnto B_notg hcpl
    have hPg_kill : ∀ w : Fin 3 → K, g.1 ⬝ᵥ w = 0 → ∀ z : Fin 3 → K, P_proj (vecMulVec w z) = 0 := fun w hw z => by
      have hmem_notg : vecMulVec w z ∈ B_notg := by
        by_contra hnot
        let bQ := Module.finBasis K (Matrix (Fin 3) (Fin 3) K ⧸ B_notg)
        have hqn0 : B_notg.mkQ (vecMulVec w z) ≠ 0 := fun hq => hnot ((Submodule.Quotient.mk_eq_zero B_notg).mp hq)
        obtain ⟨k₀, hk₀⟩ : ∃ k₀, bQ.repr (B_notg.mkQ (vecMulVec w z)) k₀ ≠ 0 := by
          by_contra! h0; exact hqn0 (bQ.repr.injective (by ext k; exact (h0 k).trans (by simp)))
        obtain ⟨B_t, hBt⟩ := trace_repr_w62 ((bQ.coord k₀).comp B_notg.mkQ)
        have hB_notg0 : ∀ j : J, grp j ≠ g → trace (alg.V j.1 * B_t) = 0 := fun j hj => by
          rw [trace_mul_comm, ← hBt]
          change bQ.coord k₀ (B_notg.mkQ ((fun x : {x : J // grp x ≠ g} => alg.V x.1.1) ⟨j, hj⟩)) = 0
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B_notg).mpr (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩), map_zero]
        have hB_w0 : B_t * vecMulVec w x₀ = 0 := by
          rw [alg.exact_formula (vecMulVec w x₀) B_t]; apply Finset.sum_eq_zero; intro i _
          by_cases hiG : i ∈ G
          · rw [show trace (alg.U i * vecMulVec w x₀) = 0 from by
              rw [trace_mul_vecMulVec_w64, dotProduct_mulVec_eq_vecMul_w64, hx₀_U i hiG, zero_dotProduct],
              zero_mul, zero_smul]
          · have hiJ : i ∈ J := by rw [hJ_def]; exact hiG
            by_cases hig : grp ⟨i, hiJ⟩ = g
            · have hαi : α i = (((x₀ ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U i) := if_pos hiJ
              have hxU : x₀ ᵥ* alg.U i = ((x₀ ᵥ* alg.U i) ⬝ᵥ y₀) • g.1 := by
                rw [← congrArg Subtype.val hig]; change _ = ((x₀ ᵥ* alg.U i) ⬝ᵥ y₀) • α i; rw [hαi, smul_smul, mul_inv_cancel₀ (show (x₀ ᵥ* alg.U i) ⬝ᵥ y₀ ≠ 0 from hy₀_nz ⟨i, hiJ⟩), one_smul]
              rw [show trace (alg.U i * vecMulVec w x₀) = 0 from by
                rw [trace_mul_vecMulVec_w64, dotProduct_mulVec_eq_vecMul_w64, hxU, smul_dotProduct, smul_eq_mul, hw, mul_zero],
                zero_mul, zero_smul]
            · simp [hB_notg0 ⟨i, hiJ⟩ hig]
        have hBt_w : B_t *ᵥ w = 0 := by
          obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx₀_ne; ext r
          have hrc := congrFun (congrFun hB_w0 r) c₀
          rw [show (B_t * vecMulVec w x₀) r c₀ = (B_t *ᵥ w) r * x₀ c₀ from by
            simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring] at hrc
          exact (mul_eq_zero.mp hrc).resolve_right hc₀
        apply hk₀; change ((bQ.coord k₀).comp B_notg.mkQ) (vecMulVec w z) = 0
        rw [hBt, trace_mul_vecMulVec_w64, hBt_w, dotProduct_zero]
      exact (B_g g).projectionOnto_apply_right hcpl ⟨vecMulVec w z, hmem_notg⟩
    let zMap : (Fin 3 → K) →ₗ[K] B_g g :=
      { toFun := fun z => P_proj (vecMulVec y₀ z),
        map_add' := fun z₁ z₂ => by rw [show vecMulVec y₀ (z₁ + z₂) = vecMulVec y₀ z₁ + vecMulVec y₀ z₂ from by ext r c; simp [vecMulVec, mul_add], map_add]
        map_smul' := fun r z => by rw [show vecMulVec y₀ (r • z) = r • vecMulVec y₀ z from by ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm], map_smul]; rfl }
    have hrng_eq : B_g g ≤ (zMap.range.map (B_g g).subtype) := by
      rintro M hM
      have hM_dec : M = ∑ a : Fin 3, ∑ b : Fin 3, M a b • vecMulVec (Pi.single a 1) (Pi.single b 1) := by
        ext r c; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Pi.single_apply]
      have hPM : P_proj M = ⟨M, hM⟩ := (B_g g).projectionOnto_apply_left hcpl ⟨M, hM⟩
      have hMz : P_proj M ∈ zMap.range := by
        rw [hM_dec]; simp only [map_sum, map_smul]; apply Submodule.sum_mem; intro a _; apply Submodule.sum_mem; intro b _
        apply Submodule.smul_mem
        let w := Pi.single a (1 : K) - (g.1 ⬝ᵥ Pi.single a 1) • y₀
        have hw_dot : g.1 ⬝ᵥ w = 0 := by
          have hg1 : g.1 ⬝ᵥ y₀ = 1 := by obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp g.2; rw [← hj₀]; exact hy₀ j₀.1 j₀.2
          simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hg1]
        have hsplit : vecMulVec (Pi.single a 1) (Pi.single b 1) =
            vecMulVec w (Pi.single b 1) + (g.1 ⬝ᵥ Pi.single a 1) • vecMulVec y₀ (Pi.single b 1) := by
          ext r c; simp [w, vecMulVec, sub_mul, add_mul]; ring
        rw [hsplit, map_add, map_smul, hPg_kill w hw_dot, zero_add]
        exact Submodule.smul_mem _ _ ⟨Pi.single b 1, rfl⟩
      rw [hPM] at hMz; exact ⟨⟨M, hM⟩, hMz, rfl⟩
    have hfin := Submodule.finrank_mono hrng_eq; rw [Submodule.finrank_map_subtype_eq] at hfin
    exact hfin.trans (zMap.finrank_range_le.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
  have hP_nonvanish : ∀ g : G_dirs, P_out.map (proj_out g) ≠ ⊥ → r g = 3 ∧ finrank K (Q_g g) = 1 := fun g hPne => by
    have hex_τ : ∃ (s : S) (f : Fin 3 → K), P_map f (proj g s).1 ≠ 0 := by
      by_contra! h0; apply hPne; rw [eq_bot_iff]; rintro _ ⟨q, ⟨f, rfl⟩, rfl⟩
      rw [Submodule.mem_bot]; apply Subtype.ext; apply LinearMap.ext; intro s; exact h0 s f
    obtain ⟨s₀, f₀, hf₀⟩ := hex_τ; let τ := proj g s₀; let C_τ := σ τ.1
    have hCτ_q : qMap_cod C_τ = τ.1 := LinearMap.congr_fun hqσ τ.1
    have hwτ_ne : C_τ.1 *ᵥ z₁ ≠ 0 := fun hw => hf₀ (by
      have h1 := hP_qMap f₀ C_τ; rw [hCτ_q, hw, dotProduct_zero] at h1; exact h1)
    have hτ_van : ∀ j : J, grp j ≠ g → trace (alg.W j.1 * C_τ.1) = 0 := fun j hj => by
      have h1 : (qMap_cod C_τ).1 j = 0 := by rw [hCτ_q]; exact τ.2 j (fun he => hj (Subtype.ext he))
      exact (mul_eq_zero.mp h1).resolve_left (hy₀_nz j)
    let colZMap : B_g g →ₗ[K] (Fin 3 → K) :=
      { toFun := fun M => M.1 *ᵥ z₁, map_add' := fun _ _ => Matrix.add_mulVec _ _ _, map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
    have hcolZ_surj : Function.Surjective colZMap := fun a => by
      obtain ⟨w_star, hw_star⟩ := exists_dotProduct_eq_one (C_τ.1 *ᵥ z₁) hwτ_ne
      let M_a : Matrix (Fin 3) (Fin 3) K := ∑ j : {j : J // grp j = g},
        (trace (alg.U j.1.1 * vecMulVec a w_star) * trace (alg.W j.1.1 * C_τ.1)) • alg.V j.1.1
      refine ⟨⟨M_a, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩, by
        ext c; change (M_a *ᵥ z₁) c = a c
        simp only [M_a, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [show (∑ j : {j : J // grp j = g}, (trace (alg.U j.1.1 * vecMulVec a w_star) * trace (alg.W j.1.1 * C_τ.1)) * (alg.V j.1.1 *ᵥ z₁) c) =
          (vecMulVec a w_star *ᵥ (C_τ.1 *ᵥ z₁)) c from by
            convert (trace_z1_slice_w64 alg hJ_def grp g z₁ hV_out_Z C_τ.1 hτ_van (vecMulVec a w_star) c).symm]
        have hmul : (vecMulVec a w_star *ᵥ (C_τ.1 *ᵥ z₁)) c = a c := by
          simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, mul_assoc, ← Finset.mul_sum]
          have hdot : (∑ i : Fin 3, w_star i * ∑ x : Fin 3, C_τ.1 i x * z₁ x) = 1 := hw_star
          rw [hdot, mul_one]
        exact hmul⟩
    have hrg3 : r g = 3 := by
      have h3 := LinearMap.finrank_le_finrank_of_surjective hcolZ_surj
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3; have h1 : r g = finrank K (B_g g) := rfl; have := hr_le3 g; omega
    have hcolZ_bij : Function.Bijective colZMap :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by change r g = _; rw [hrg3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])).mpr hcolZ_surj, hcolZ_surj⟩
    let resP : K_g g →ₗ[K] Module.Dual K P_out :=
      { toFun := fun τ' => { toFun := fun p => p.1 τ'.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        map_add' := fun _ _ => LinearMap.ext fun _ => by simp, map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
    have hresP_inj : Function.Injective resP := by
      refine dp_kernel_injective K (K_g g) (Module.Dual K P_out) resP ?_
      intro τ' hker
      let C' := σ τ'.1
      have hC'_q : qMap_cod C' = τ'.1 := LinearMap.congr_fun hqσ τ'.1
      have hC'_z : C'.1 *ᵥ z₁ = 0 := by
        by_contra hne; obtain ⟨f, hf⟩ := exists_dotProduct_eq_one (C'.1 *ᵥ z₁) hne
        have hp0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨P_map f, ⟨f, rfl⟩⟩
        change P_map f τ'.1 = 0 at hp0; rw [← hC'_q, hP_qMap, hf] at hp0; exact one_ne_zero hp0
      have hτ'_van : ∀ j : J, grp j ≠ g → trace (alg.W j.1 * C'.1) = 0 := fun j hj => by
        have h1 : (qMap_cod C').1 j = 0 := by rw [hC'_q]; exact τ'.2 j (fun hh => hj (Subtype.ext hh))
        exact (mul_eq_zero.mp h1).resolve_left (hy₀_nz j)
      have hMA0 : ∀ A : Matrix (Fin 3) (Fin 3) K,
          (∑ j : {j : J // grp j = g}, (trace (alg.U j.1.1 * A) * trace (alg.W j.1.1 * C'.1)) • alg.V j.1.1) = 0 := fun A => by
        let M_A := ∑ j : {j : J // grp j = g}, (trace (alg.U j.1.1 * A) * trace (alg.W j.1.1 * C'.1)) • alg.V j.1.1
        have hMa_mem : M_A ∈ B_g g := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hMz0 : M_A *ᵥ z₁ = 0 := by
          ext c; simp only [M_A, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [show (∑ j : {j : J // grp j = g}, (trace (alg.U j.1.1 * A) * trace (alg.W j.1.1 * C'.1)) * (alg.V j.1.1 *ᵥ z₁) c) =
            (A *ᵥ (C'.1 *ᵥ z₁)) c from by convert (trace_z1_slice_w64 alg hJ_def grp g z₁ hV_out_Z C'.1 hτ'_van A c).symm,
            hC'_z, Matrix.mulVec_zero, Pi.zero_apply]
        exact congrArg Subtype.val (hcolZ_bij.1 (show colZMap ⟨M_A, hMa_mem⟩ = colZMap 0 from by
          change M_A *ᵥ z₁ = 0 *ᵥ z₁; rw [hMz0, Matrix.zero_mulVec]))
      have hτ'_0 : ∀ j : J, grp j = g → trace (alg.W j.1 * C'.1) = 0 := fun j hj => by
        by_contra hnz; let μ : I → K := fun i => if hi : ∃ hj : i ∈ J, grp ⟨i, hj⟩ = g then trace (alg.W i * C'.1) else 0
        have hsum0 : ∀ A B : Matrix (Fin 3) (Fin 3) K, (∑ i : I, μ i * (trace (alg.U i * A) * trace (alg.V i * B))) = 0 := fun A B => by
          have hm := congrArg (fun M => trace (M * B)) (hMA0 A); rw [Matrix.sum_mul, trace_sum, Matrix.zero_mul, trace_zero] at hm
          have h0_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ ∃ hj : i ∈ J, grp ⟨i, hj⟩ = g),
              μ i * (trace (alg.U i * A) * trace (alg.V i * B))) = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [μ, (Finset.mem_filter.mp hi).2]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => ∃ hj : i ∈ J, grp ⟨i, hj⟩ = g), h0_not, add_zero, ← hm]
          exact Finset.sum_bij (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2.1⟩, (Finset.mem_filter.mp hi).2.2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg (fun z : {j : J // grp j = g} => z.1.1) h)
            (fun y _ => ⟨y.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2⟩, rfl⟩)
            (fun i hi => by simp only [μ, (Finset.mem_filter.mp hi).2, ↓reduceDIte, Matrix.smul_mul, trace_smul, smul_eq_mul]; ring)
        exact pair_col_elim_false_w64 alg hl μ j.1 (by simp [μ, j.2, hj, hnz]) hsum0
      apply Subtype.ext; apply Subtype.ext; ext j
      by_cases hj : grp j = g
      · rw [← hC'_q]; change ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) * trace (alg.W j.1 * C'.1) = 0; rw [hτ'_0 j hj, mul_zero]
      · exact τ'.2 j (fun he => hj (Subtype.ext he))
    have hKg_pos : 1 ≤ finrank K (K_g g) := Nat.pos_of_ne_zero fun hz =>
      (fun h0 => hf₀ (by rw [show (proj g s₀).1 = (τ : S) from rfl, h0]; simp)) ((Submodule.finrank_eq_zero.mp hz ▸ Submodule.mem_bot K).mp τ.2)
    have hKg_le2 : finrank K (K_g g) ≤ 2 := by have h1 := LinearMap.finrank_le_finrank_of_injective hresP_inj; exact h1.trans_eq ((dp_dual_finrank K P_out).trans hP2)
    have hKg_ne2 : finrank K (K_g g) ≠ 2 := fun h2 => by
      have hcard5 : (Finset.univ.filter (fun j : J => grp j = g)).card = 5 := by rw [hsize g, hrg3, hQg_dim g, h2]
      let bK := dp_fin_basis K (K_g g) h2
      let wK : Fin 2 → (Fin 3 → K) := fun k => (σ (bK k).1).1 *ᵥ z₁
      have hwK_li : LinearIndependent K ![wK 0, wK 1] := by
        rw [Fintype.linearIndependent_iff]; intro f hf
        have hker : f 0 • bK 0 + f 1 • bK 1 ∈ resP.ker := by
          rw [LinearMap.mem_ker]; apply LinearMap.ext; rintro ⟨q, ⟨p, rfl⟩⟩
          change P_map p (f 0 • (bK 0).1 + f 1 • (bK 1).1) = 0
          rw [show f 0 • (bK 0).1 + f 1 • (bK 1).1 = qMap_cod (σ (f 0 • (bK 0).1 + f 1 • (bK 1).1)) from
            (LinearMap.congr_fun hqσ _).symm, hP_qMap]
          have hsum_w : (σ (f 0 • (bK 0).1 + f 1 • (bK 1).1)).1 *ᵥ z₁ = f 0 • wK 0 + f 1 • wK 1 := by
            simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, Matrix.add_mulVec, Matrix.smul_mulVec]; rfl
          rw [hsum_w, show f 0 • wK 0 + f 1 • wK 1 = ∑ i : Fin 2, f i • ![wK 0, wK 1] i from by simp [Fin.sum_univ_two], hf, dotProduct_zero]
        have hz : f 0 • bK 0 + f 1 • bK 1 = 0 :=
          hresP_inj ((LinearMap.mem_ker.mp hker).trans (map_zero resP).symm)
        exact Fintype.linearIndependent_iff.mp bK.linearIndependent f
          (by simpa [Fin.sum_univ_two] using hz)
      obtain ⟨U_w, hUw0, hUw1⟩ := exists_unit_cols_from_pair_w62 (wK 0) (wK 1) hwK_li
      let eval2 : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 2 × Fin 3 → K) :=
        { toFun := fun A kr => (A *ᵥ wK kr.1) kr.2, map_add' := fun _ _ => funext fun _ => by simp [Matrix.add_mulVec],
          map_smul' := fun _ _ => funext fun _ => by simp [Matrix.smul_mulVec] }
      have hev_surj : Function.Surjective eval2 := fun y => by
        let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c => match c.1 with | 0 => y (0, r) | 1 => y (1, r) | _ => 0
        refine ⟨M * (↑(U_w⁻¹) : Matrix (Fin 3) (Fin 3) K), funext fun ⟨k, r⟩ => ?_⟩
        have hUw_col : wK k = (↑U_w : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single ⟨k.1, by omega⟩ (1 : K) := by
          ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          fin_cases k <;> [exact (congrFun hUw0 i).symm; exact (congrFun hUw1 i).symm]
        change ((M * (↑(U_w⁻¹) : Matrix (Fin 3) (Fin 3) K)) *ᵥ wK k) r = y (k, r)
        rw [hUw_col, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
        fin_cases k <;> simp [M, Matrix.mulVec, dotProduct, Pi.single_apply]
      let fact : Matrix (Fin 3) (Fin 3) K →ₗ[K] ({j : J // grp j = g} → K) :=
        { toFun := fun A j => trace (alg.U j.1.1 * A), map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add],
          map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
      let post : ({j : J // grp j = g} → K) →ₗ[K] (Fin 2 × Fin 3 → K) :=
        { toFun := fun x kr => ∑ j : {j : J // grp j = g}, x j * ((alg.V j.1.1 *ᵥ z₁) kr.2 * trace (alg.W j.1.1 * (σ (bK kr.1).1).1))
          map_add' := fun _ _ => funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => funext fun _ => by simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring }
      have hev_fac : eval2 = post.comp fact := LinearMap.ext fun A => funext fun ⟨k, r⟩ => by
        have hvan : ∀ j : J, grp j ≠ g → trace (alg.W j.1 * (σ (bK k).1).1) = 0 := fun j hj => by
          have hσk : qMap_cod (σ (bK k).1) = (bK k).1 := LinearMap.congr_fun hqσ (bK k).1
          have h1 : (qMap_cod (σ (bK k).1)).1 j = 0 := by rw [hσk]; exact (bK k).2 j (fun hh => hj (Subtype.ext hh))
          exact (mul_eq_zero.mp h1).resolve_left (hy₀_nz j)
        change (A *ᵥ ((σ (bK k).1).1 *ᵥ z₁)) r = ∑ j : {j : J // grp j = g},
          trace (alg.U j.1.1 * A) * ((alg.V j.1.1 *ᵥ z₁) r * trace (alg.W j.1.1 * (σ (bK k).1).1))
        convert (trace_z1_slice_w64 alg hJ_def grp g z₁ hV_out_Z _ hvan A r).trans (Finset.sum_congr rfl fun j _ => by rw [mul_assoc, mul_comm (trace (alg.W j.1.1 * (σ (bK k).1).1))])
      have h6 : 6 ≤ 5 := by
        have hfr : finrank K eval2.range = 6 := by
          rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        have hle := Submodule.finrank_mono (show eval2.range ≤ post.range from by rw [hev_fac]; rintro _ ⟨x, rfl⟩; exact ⟨fact x, rfl⟩)
        have hle5 : finrank K post.range ≤ 5 := post.finrank_range_le.trans (by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, hcard5])
        omega
      omega
    exact ⟨hrg3, by rw [hQg_dim g]; omega⟩
  have hP_vanish : ∀ g : G_dirs, P_out.map (proj_out g) = ⊥ → finrank K (Q_g g) ≤ 1 := fun g hP0 => by
    have hker_le : P_out ≤ (proj_out g).ker := fun p hp => by
      rw [LinearMap.mem_ker]; have hmem : proj_out g p ∈ P_out.map (proj_out g) := ⟨p, hp, rfl⟩; rwa [hP0, Submodule.mem_bot] at hmem
    have hle := dp_image_bound K Q_out (Q_g g) (proj_out g) P_out hker_le
      (fun y => ⟨y.1,hpself g y⟩)
    omega
  obtain ⟨hcard3, hact⟩ := double_plane_nine_one_sided_three_four_groups hQ3 P_out hP2 Q_g proj_out
    hpsum hpself hporth grp c_out hc_mem r hr_le3 (fun g => by convert hsize g) hP_nonvanish hP_vanish hchi5
  let act := Finset.univ.filter (fun g : G_dirs => 0 < finrank K (Q_g g))
  refine ⟨G_dirs, inferInstance, Subtype.val, grp, act, hcard3, fun g hg => (hact g hg).2.2.2,
    fun j => ⟨(x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀, hy₀_nz j, ?_⟩, fun g₀ hg₀ => ?_⟩
  · have hαj : α j.1 = (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U j.1) := if_pos j.2
    change _ = ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) • α j.1; rw [hαj, smul_smul, mul_inv_cancel₀ (show (x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀ ≠ 0 from hy₀_nz j), one_smul]
  · obtain ⟨hPn0, _, hdQ1, hcard4⟩ := hact g₀ hg₀
    have hex : ∃ s₀ f₀, P_map f₀ (proj g₀ s₀).1 ≠ 0 := by
      by_contra! h0; apply hPn0; rw [eq_bot_iff]; rintro _ ⟨q, ⟨f, rfl⟩, rfl⟩
      rw [Submodule.mem_bot]; apply Subtype.ext; apply LinearMap.ext; intro s; exact h0 s f
    exact double_plane_g0_bipartite_w64 alg hJ_def grp g₀ z₁ hV_out_Z x₀
      (fun s hs => by simpa only [sevenPlaneMapB, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hs)
      S le_rfl (fun j => (x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) hy₀_nz qMap_cod (fun _ _ => rfl) σ hqσ P_map hP_qMap (K_g g₀)
      (fun τ j hj => τ.2 j (fun he => hj (Subtype.ext he))) (by rw [← hQg_dim g₀, hdQ1]) (proj g₀) hex hcard4
end DoublePlaneCoreW64
end MMRank.ExactAlgorithm
