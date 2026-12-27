import Cap.WP1A_ExtSpectralGrouping
import Cap.W61PlaneCapEightSixSevenSubcases
import Cap.W62PlaneCapSevenDefectAndNinePlaneH3

set_option autoImplicit false




set_option autoImplicit false

open MMRank Matrix Module
open scoped Classical BigOperators

namespace MMRank.ExactAlgorithm

universe u v uK

private theorem leaf23_inj (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    (f : X →ₗ[k] (Fin 3 → k)) (h : ∀ x : X, f x = 0 → x = 0) : Function.Injective f := by
  intro x y he
  exact sub_eq_zero.mp (h _ (by rw [map_sub,he,sub_self]))

private theorem leaf23_rank (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    [Module.Finite k X] (f : X →ₗ[k] (Fin 3 → k)) :
    finrank k f.range + finrank k f.ker = finrank k X := f.finrank_range_add_finrank_ker

private theorem leaf23_full (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    (f : X →ₗ[k] (Fin 3 → k)) (h : Function.Injective f) :
    finrank k f.range = finrank k X := LinearMap.finrank_range_of_inj h

private theorem leaf23_pi (k : Type*) (ι : Type*) (v : ι → Type*) [Field k] [Fintype ι]
    [∀ i, AddCommGroup (v i)] [∀ i, Module k (v i)] [∀ i, Module.Finite k (v i)] :
    finrank k (∀ i, v i) = ∑ i, finrank k (v i) := by
  rw [Module.finrank_pi_fintype]

section SharedPlaneSubspaceHelpers

variable {K I : Type*} [Field K] [Fintype I]

lemma ncard_eq_two_w7 {α : Type*} [Fintype α] {A : Set α} (hA : A.ncard = 2) :
    ∃ x y : α, x ≠ y ∧ A = {x, y} := by
  classical
  have hf : (Set.toFinite A).toFinset.card = 2 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hA
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hf
  refine ⟨x, y, hxy, ?_⟩
  ext z
  have hz : z ∈ A ↔ z ∈ (Set.toFinite A).toFinset := (Set.Finite.mem_toFinset _).symm
  rw [hz, heq]; simp

lemma pair_set_eq_range_w7 {V : Type*} (u v : V) :
    ({u, v} : Set V) = Set.range ![u, v] := by
  ext w; constructor
  · rintro (rfl | hw)
    · exact ⟨0, rfl⟩
    · rw [Set.mem_singleton_iff.mp hw]; exact ⟨1, rfl⟩
  · rintro ⟨k, rfl⟩; fin_cases k <;> simp

lemma triple_set_eq_range_w7 {V : Type*} (u v w : V) :
    ({u, v, w} : Set V) = Set.range ![u, v, w] := by
  ext x; constructor
  · rintro (rfl | rfl | hx)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact ⟨2, rfl⟩
  · rintro ⟨k, rfl⟩; fin_cases k <;> simp

/-- Every nonzero exterior group on a regular `8`-label plane satisfies `r g ≤ 2` whenever every
    group has `finrank (K_g g) ≤ 2` (by `plane_card_le_eight_unconditional` and
    `ext_full_group_d2_impossible`). -/
theorem ext_no_full_group_of_d_le_two [IsAlgClosed K]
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
    (hd_le2 : ∀ g : d.G_idx, finrank K (d.K_g g) ≤ 2) :
    ∀ g : d.G_idx, d.r g ≤ 2 := by
  intro g
  by_contra hgt2
  have hr3 : d.r g = 3 := by have := d.hr_le3 g; omega
  have hd_le := hd_le2 g
  by_cases hd2 : finrank K (d.K_g g) = 2
  · exact ext_full_group_d2_impossible hl hF hG8 hGF d x₀ x₁ f₀ f₁ z₀ z₁
      hx₀F hx₁F hF_span hf00 hf01 hf10 hf11 hξ₀ hξ₁ g hr3 hd2
  · have hd1 : finrank K (d.K_g g) ≤ 1 := by omega
    let J_out : Set I := Gᶜ \ d.g_set g
    have hg_sub : d.g_set g ⊆ Gᶜ := fun i hi => by
      rw [d.hg_def g] at hi
      exact hi.1
    have hGc13 : (Gᶜ : Set I).ncard = 13 := by
      have hs := Set.ncard_add_ncard_compl G
      rw [hG8, Nat.card_eq_fintype_card, hl] at hs; omega
    have hg_le4 : (d.g_set g).ncard ≤ 4 := by rw [d.hg_size g, hr3]; omega
    have hJ9 : 9 ≤ J_out.ncard := by
      rw [Set.ncard_sdiff hg_sub, hGc13]; omega
    have hdir_ne : d.dirs g ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := d.hdirs_nonempty g
      intro hz; have := d.hy₀ j₀.1 j₀.2; rw [hj₀, hz, zero_dotProduct] at this; exact one_ne_zero this.symm
    let F' : Submodule K (Fin 3 → K) := coordinateHyperplane (d.dirs g)
    have hF'2 : finrank K F' = 2 := by
      have hh := finrank_coordinateHyperplane_add_one (d.dirs g) hdir_ne
      rw [Fintype.card_fin] at hh
      change finrank K (coordinateHyperplane (d.dirs g)) = 2
      omega
    have hJ_in : J_out ⊆ {j : I | (alg.rotate.U j).transpose ∈ matricesInto (S := Fin 3) F'} := by
      intro j hj
      have hj_not : d.α j ≠ d.dirs g := fun heq => hj.2 (d.hg_def g ▸ ⟨hj.1, heq⟩)
      exact d.hRg3_orth g hr3 j hj.1 hj_not
    have hle8 := (Set.ncard_le_ncard hJ_in (Set.toFinite _)).trans
      (plane_card_le_eight_unconditional alg.rotate hl F' hF'2)
    omega

/-- Common row-`s` projection helper: when `W ⊗ K φ_s ≤ B_g ⊔ D_s` (`finrank D_s ≤ 3 + eps`,
    `matricesInto (span {f_s}) ≤ D_s`), a `2`-D row-`s` projection forces `6 ≤ r_g + eps`. -/
lemma ext_row_proj_dim_le_one
    {K : Type uK} [Field K]
    {S : Type*} [AddCommGroup S] [Module K S]
    (K_g : Submodule K S)
    (row_s : S →ₗ[K] (Fin 3 → K))
    (z_s f_s : Fin 3 → K) (hfz : f_s ⬝ᵥ z_s = 1)
    (hrow_ann : ∀ y : K_g, row_s y.1 ∈ coordinateHyperplane z_s)
    (B_g D_s : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (r_g eps : ℕ) (hr : finrank K B_g = r_g) (hD : finrank K D_s ≤ 3 + eps)
    (hDs_base : matricesInto (S := Fin 3) (Submodule.span K {f_s}) ≤ D_s)
    (hinc : ∀ y : K_g, ∀ w : Fin 3 → K, vecMulVec w (row_s y.1) ∈ B_g ⊔ D_s)
    (h_small : r_g + eps ≤ 5) :
    finrank K (K_g.map row_s) ≤ 1 := by
  by_contra! hgt1
  have hge2 : 2 ≤ finrank K (K_g.map row_s) := by omega
  obtain ⟨y₁, hy₁_mem, y₂, hy₂_mem, hli12⟩ :
      ∃ v₁ ∈ K_g.map row_s, ∃ v₂ ∈ K_g.map row_s, LinearIndependent K ![v₁, v₂] := by
    let bM := Module.finBasis K (K_g.map row_s)
    have hpos0 : (0 : ℕ) < finrank K (K_g.map row_s) := by omega
    have hpos1 : (1 : ℕ) < finrank K (K_g.map row_s) := by omega
    refine ⟨(bM ⟨0, hpos0⟩).1, (bM ⟨0, hpos0⟩).2, (bM ⟨1, hpos1⟩).1, (bM ⟨1, hpos1⟩).2, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : (c 0 • bM ⟨0, hpos0⟩ + c 1 • bM ⟨1, hpos1⟩ : K_g.map row_s) = 0 := by
      apply Subtype.ext; simpa [Fin.sum_univ_two] using hc
    have hrel := Fintype.linearIndependent_iff.mp bM.linearIndependent
      (fun k : Fin (finrank K (K_g.map row_s)) =>
        if k.1 = 0 then c 0 else if k.1 = 1 then c 1 else 0) (by
        have hs : (∑ k : Fin (finrank K (K_g.map row_s)),
            (if k.1 = 0 then c 0 else if k.1 = 1 then c 1 else 0) • bM k) =
            c 0 • bM ⟨0, hpos0⟩ + c 1 • bM ⟨1, hpos1⟩ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hpos0⟩)]
          have hrest : ∑ x ∈ Finset.univ.erase ⟨0, hpos0⟩,
              (if x.1 = 0 then c 0 else if x.1 = 1 then c 1 else 0) • bM x =
              c 1 • bM ⟨1, hpos1⟩ := by
            rw [Finset.sum_eq_single ⟨1, hpos1⟩]
            · simp
            · intro k hk hne
              have hk0 : k ≠ ⟨0, hpos0⟩ := (Finset.mem_erase.mp hk).1
              have hk0n : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
              have hk1n : k.1 ≠ 1 := fun h => hne (Fin.ext h)
              simp [hk0n, hk1n]
            · intro hm; exfalso; apply hm
              exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
          rw [hrest]; simp
        rw [hs, hc'])
    intro i; fin_cases i
    · simpa using hrel ⟨0, hpos0⟩
    · simpa using hrel ⟨1, hpos1⟩
  obtain ⟨s₁, hs₁, rfl⟩ := hy₁_mem
  obtain ⟨s₂, hs₂, rfl⟩ := hy₂_mem
  have hli3 : LinearIndependent K ![f_s, row_s s₁, row_s s₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : c 0 = 0 := by
      have hdot := congrArg (fun v => v ⬝ᵥ z_s) hc
      have ha1 : row_s s₁ ⬝ᵥ z_s = 0 := by rw [dotProduct_comm]; exact hrow_ann ⟨s₁, hs₁⟩
      have ha2 : row_s s₂ ⬝ᵥ z_s = 0 := by rw [dotProduct_comm]; exact hrow_ann ⟨s₂, hs₂⟩
      rw [Fin.sum_univ_three, add_dotProduct, add_dotProduct,
        smul_dotProduct, smul_dotProduct, smul_dotProduct,
        show (![f_s, row_s s₁, row_s s₂] : Fin 3 → Fin 3 → K) 0 = f_s from rfl,
        show (![f_s, row_s s₁, row_s s₂] : Fin 3 → Fin 3 → K) 1 = row_s s₁ from rfl,
        show (![f_s, row_s s₁, row_s s₂] : Fin 3 → Fin 3 → K) 2 = row_s s₂ from rfl,
        hfz, ha1, ha2, zero_dotProduct] at hdot
      simpa using hdot
    have hc' : c 1 • row_s s₁ + c 2 • row_s s₂ = 0 := by
      simpa [Fin.sum_univ_three, hc0] using hc
    have h12 := Fintype.linearIndependent_iff.mp hli12 ![c 1, c 2] (by simpa [Fin.sum_univ_two] using hc')
    intro i; fin_cases i <;> [exact hc0; exact h12 0; exact h12 1]
  have hspan3 : Submodule.span K ({f_s, row_s s₁, row_s s₂} : Set (Fin 3 → K)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [triple_set_eq_range_w7, finrank_span_eq_card hli3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have htop_le : (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K)) ≤ B_g ⊔ D_s := by
    intro M _
    have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
      ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
    rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
    have hmr : M r ∈ Submodule.span K ({f_s, row_s s₁, row_s s₂} : Set (Fin 3 → K)) := hspan3 ▸ Submodule.mem_top
    generalize M r = m_r at hmr ⊢
    induction hmr using Submodule.span_induction with
    | mem v hv =>
      rcases hv with hvf | hvr | hv2
      · rw [hvf]; refine Submodule.mem_sup_right (hDs_base ?_)
        rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
        have heq : (vecMulVec (Pi.single r (1 : K)) f_s).vecMulLinear q = (q r) • f_s := by
          ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [hvr]; exact hinc ⟨s₁, hs₁⟩ (Pi.single r 1)
      · rw [Set.mem_singleton_iff.mp hv2]; exact hinc ⟨s₂, hs₂⟩ (Pi.single r 1)
    | zero =>
      have : vecMulVec (Pi.single r (1 : K)) (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
      rw [this]; exact Submodule.zero_mem _
    | add u v _ _ ih1 ih2 =>
      have : vecMulVec (Pi.single r (1 : K)) (u + v) =
          vecMulVec (Pi.single r (1 : K)) u + vecMulVec (Pi.single r (1 : K)) v := by
        ext a b; simp [vecMulVec, mul_add]
      rw [this]; exact Submodule.add_mem _ ih1 ih2
    | smul c v _ ih =>
      have : vecMulVec (Pi.single r (1 : K)) (c • v) =
          c • vecMulVec (Pi.single r (1 : K)) v := by
        ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm]
      rw [this]; exact Submodule.smul_mem _ _ ih
  have hdim_top := Submodule.finrank_mono htop_le
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq B_g D_s
  rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at hdim_top
  omega

/-- Helper extracting dual vector `f_star` orthogonal to `z₀, z₁` with `f_star ⬝ᵥ z_star = 1`
    whenever `f₀ ⬝ᵥ z_t = δ₀ₜ, f₁ ⬝ᵥ z_t = δ₁ₜ, f_s ⬝ᵥ z_star = 0, z_star ≠ 0` (char-free!). -/
lemma exists_dual_third_of_axis
    (f₀ f₁ z₀ z₁ z_star : Fin 3 → K)
    (hz_ne : z_star ≠ 0)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hf0z : f₀ ⬝ᵥ z_star = 0) (hf1z : f₁ ⬝ᵥ z_star = 0) :
    ∃ f_star : Fin 3 → K,
      f_star ⬝ᵥ z₀ = 0 ∧ f_star ⬝ᵥ z₁ = 0 ∧ f_star ⬝ᵥ z_star = 1 := by
  have hli : LinearIndependent K ![z₀, z₁, z_star] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : c 0 = 0 := by
      have hd := congrArg (fun v => f₀ ⬝ᵥ v) hc
      rw [Fin.sum_univ_three, dotProduct_add, dotProduct_add,
        dotProduct_smul, dotProduct_smul, dotProduct_smul,
        show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 0 = z₀ from rfl,
        show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 1 = z₁ from rfl,
        show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 2 = z_star from rfl,
        hf00, hf01, hf0z, dotProduct_zero] at hd
      simpa using hd
    have hc1 : c 1 = 0 := by
      have hd := congrArg (fun v => f₁ ⬝ᵥ v) hc
      rw [Fin.sum_univ_three, dotProduct_add, dotProduct_add,
        dotProduct_smul, dotProduct_smul, dotProduct_smul,
        show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 0 = z₀ from rfl,
        show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 1 = z₁ from rfl,
        show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 2 = z_star from rfl,
        hf10, hf11, hf1z, dotProduct_zero] at hd
      simpa using hd
    have hc2 : c 2 = 0 := by
      have hc' : c 2 • z_star = 0 := by simpa [Fin.sum_univ_three, hc0, hc1] using hc
      exact (smul_eq_zero.mp hc').resolve_right hz_ne
    intro i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]
  let S2 : Submodule K (Fin 3 → K) := Submodule.span K ({z₀, z₁} : Set (Fin 3 → K))
  have hz_not : z_star ∉ S2 := fun hm => by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
    have h1 := Fintype.linearIndependent_iff.mp hli ![a, b, -1] (by
      simpa [Fin.sum_univ_three, sub_eq_add_neg] using sub_eq_zero.mpr hab)
    exact one_ne_zero (neg_eq_zero.mp (h1 2))
  let qS := S2.mkQ
  have hqz : qS z_star ≠ 0 := fun hz => hz_not ((Submodule.Quotient.mk_eq_zero S2).mp hz)
  have ⟨ψ, hψ⟩ : ∃ ψ : ((Fin 3 → K) ⧸ S2) →ₗ[K] K, ψ (qS z_star) ≠ 0 := by
    let f0 : Submodule.span K {qS z_star} →ₗ[K] K :=
      (LinearEquiv.toSpanNonzeroSingleton K _ (qS z_star) hqz).symm.toLinearMap
    obtain ⟨ψ, hψ_ext⟩ := f0.exists_extend
    refine ⟨ψ, fun hz => ?_⟩
    have h1 : ψ (qS z_star) = 1 := by
      have h0 := LinearMap.congr_fun hψ_ext ⟨qS z_star, Submodule.mem_span_singleton_self _⟩
      change ψ (qS z_star) = (LinearEquiv.toSpanNonzeroSingleton K _ (qS z_star) hqz).symm ⟨qS z_star, _⟩ at h0
      rw [h0]
      exact (LinearEquiv.toSpanNonzeroSingleton K _ (qS z_star) hqz).symm_apply_eq.mpr (by ext; simp)
    exact one_ne_zero (h1.symm.trans hz)
  let φ : (Fin 3 → K) →ₗ[K] K := (ψ (qS z_star))⁻¹ • (ψ.comp qS)
  let f_star : Fin 3 → K := fun j => φ (Pi.single j 1)
  have hf_eval : ∀ v : Fin 3 → K, f_star ⬝ᵥ v = φ v := fun v => by
    have hv : v = ∑ j : Fin 3, v j • Pi.single j (1 : K) := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp only [f_star, dotProduct, map_smul, smul_eq_mul, mul_comm]
  refine ⟨f_star, ?_, ?_, ?_⟩
  · rw [hf_eval]; dsimp [φ]; rw [
      show qS z₀ = 0 from (Submodule.Quotient.mk_eq_zero S2).mpr (Submodule.subset_span (by simp)),
      map_zero, mul_zero]
  · rw [hf_eval]; dsimp [φ]; rw [
      show qS z₁ = 0 from (Submodule.Quotient.mk_eq_zero S2).mpr (Submodule.subset_span (by simp)),
      map_zero, mul_zero]
  · rw [hf_eval]; dsimp [φ]; rw [inv_mul_cancel₀ hψ]

/-- Helper deriving `matricesInto (span {f_s}) ≤ span (alg.V '' I_s)` whenever `I_s ⊆ fixedColumnSpace x_s`,
    all `i ∈ G \ I_s` lie in `fixedColumnSpace x_{1-s}`, and `vecMulVec x_s f_s ∈ supportedTests G`. -/
lemma pure_row_slice_D_base_le
    {alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I}
    (G I₀ I₁ : Set I)
    (hG_part : G = I₀ ∪ I₁)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ _z₀ _z₁ : Fin 3 → K)
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h10 : x'₁ ⬝ᵥ x₀ = 0)
    (h01 : x'₀ ⬝ᵥ x₁ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ _z₀ = 1) (hf11 : f₁ ⬝ᵥ _z₁ = 1)
    (hξ₀ : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁ : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁) :
    matricesInto (S := Fin 3) (Submodule.span K {f₀}) ≤ Submodule.span K (alg.V '' I₀) ∧
    matricesInto (S := Fin 3) (Submodule.span K {f₁}) ≤ Submodule.span K (alg.V '' I₁) := by
  have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf00; exact one_ne_zero hf00.symm
  have hf₁_ne : f₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf11; exact one_ne_zero hf11.symm
  constructor
  · intro B hB
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hf₀_ne
    have hM_eq : ∃ v : Fin 3 → K, B = vecMulVec v f₀ := by
      refine ⟨fun r => B r c₀ * (f₀ c₀)⁻¹, ?_⟩
      ext r c
      have hr : B.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({f₀} : Set (Fin 3 → K)) :=
        (mem_matricesInto _ B).mp hB ⟨Pi.single r 1, rfl⟩
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hr
      have hrc : ∀ j, B r j = k * f₀ j := fun j => by
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul] using
          (congrFun hk j).symm
      calc B r c = k * f₀ c := hrc c
        _ = (k * f₀ c₀ * (f₀ c₀)⁻¹) * f₀ c := by rw [mul_inv_cancel_right₀ hc₀]
        _ = (B r c₀ * (f₀ c₀)⁻¹) * f₀ c := by rw [hrc c₀]
    obtain ⟨v, rfl⟩ := hM_eq
    have hex := alg.rotate.rotate.exact_formula (vecMulVec x₀ f₀) (vecMulVec v x'₀)
    have hlhs : vecMulVec v x'₀ * vecMulVec x₀ f₀ = vecMulVec v f₀ := by
      rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, h00, one_smul]
    rw [hlhs] at hex; rw [hex]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi0 : i ∈ I₀
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi0, rfl⟩)
    · by_cases hi1 : i ∈ I₁
      · obtain ⟨u, hu⟩ := hI₁_pure i hi1
        have htr0 : trace (alg.rotate.rotate.V i * vecMulVec v x'₀) = 0 := by
          change trace (alg.U i * vecMulVec v x'₀) = 0
          change vecMulVec x₁ u = alg.U i at hu
          rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7,
            h01, zero_smul, zero_dotProduct]
        rw [htr0, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · have hiG : i ∉ G := fun hiG => by rw [hG_part] at hiG; exact hiG.elim hi0 hi1
        have htr0 : trace (alg.rotate.rotate.U i * vecMulVec x₀ f₀) = 0 :=
          (Coefficients.mem_supportedTests _ _ _).mp hξ₀ i hiG
        rw [htr0, zero_mul, zero_smul]; exact Submodule.zero_mem _
  · intro B hB
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hf₁_ne
    have hM_eq : ∃ v : Fin 3 → K, B = vecMulVec v f₁ := by
      refine ⟨fun r => B r c₀ * (f₁ c₀)⁻¹, ?_⟩
      ext r c
      have hr : B.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({f₁} : Set (Fin 3 → K)) :=
        (mem_matricesInto _ B).mp hB ⟨Pi.single r 1, rfl⟩
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hr
      have hrc : ∀ j, B r j = k * f₁ j := fun j => by
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul] using
          (congrFun hk j).symm
      calc B r c = k * f₁ c := hrc c
        _ = (k * f₁ c₀ * (f₁ c₀)⁻¹) * f₁ c := by rw [mul_inv_cancel_right₀ hc₀]
        _ = (B r c₀ * (f₁ c₀)⁻¹) * f₁ c := by rw [hrc c₀]
    obtain ⟨v, rfl⟩ := hM_eq
    have hex := alg.rotate.rotate.exact_formula (vecMulVec x₁ f₁) (vecMulVec v x'₁)
    have hlhs : vecMulVec v x'₁ * vecMulVec x₁ f₁ = vecMulVec v f₁ := by
      rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, h11, one_smul]
    rw [hlhs] at hex; rw [hex]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi1 : i ∈ I₁
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
    · by_cases hi0 : i ∈ I₀
      · obtain ⟨u, hu⟩ := hI₀_pure i hi0
        have htr0 : trace (alg.rotate.rotate.V i * vecMulVec v x'₁) = 0 := by
          change trace (alg.U i * vecMulVec v x'₁) = 0
          change vecMulVec x₀ u = alg.U i at hu
          rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7,
            h10, zero_smul, zero_dotProduct]
        rw [htr0, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · have hiG : i ∉ G := fun hiG => by rw [hG_part] at hiG; exact hiG.elim hi0 hi1
        have htr0 : trace (alg.rotate.rotate.U i * vecMulVec x₁ f₁) = 0 :=
          (Coefficients.mem_supportedTests _ _ _).mp hξ₁ i hiG
        rw [htr0, zero_mul, zero_smul]; exact Submodule.zero_mem _

set_option maxHeartbeats 1000000 in
/-- Pure `(4, 4)` two-row exclusion on an `8`-label plane (`G = I₀ ∪ I₁`, `I₀ ⊆ x₀ ⊗ Y*`,
    `I₁ ⊆ x₁ ⊗ Y*`, basis `{x₀ ⊗ f₀, x₁ ⊗ f₁}`) over `[IsAlgClosed K]`. -/
theorem ext_four_four_pure_excluded [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G I₀ I₁ : Set I)
    (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hξ₀ : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁ : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hG_part : G = I₀ ∪ I₁) (hdisj01 : Disjoint I₀ I₁)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁) :
    False := by
  have hx₀_ne : x₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h00; exact one_ne_zero h00.symm
  have hx₁_ne : x₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h11; exact one_ne_zero h11.symm
  have hz₀_ne : z₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf00; exact one_ne_zero hf00.symm
  have hz₁_ne : z₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf11; exact one_ne_zero hf11.symm
  have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf00; exact one_ne_zero hf00.symm
  have hI₀_le4 : I₀.ncard ≤ 4 :=
    (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl x₀ hx₀_ne I₀
      (Submodule.span_le.mpr fun _ ⟨i, hi, hxi⟩ => hxi ▸ hI₀_pure i hi)).1
  have hI₁_le4 : I₁.ncard ≤ 4 :=
    (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl x₁ hx₁_ne I₁
      (Submodule.span_le.mpr fun _ ⟨i, hi, hxi⟩ => hxi ▸ hI₁_pure i hi)).1
  have hsum8 : I₀.ncard + I₁.ncard = 8 := by
    rw [← Set.ncard_union_eq hdisj01 (Set.toFinite I₀) (Set.toFinite I₁), ← hG_part, hG8]
  have hI₀_card : I₀.ncard = 4 := by omega
  have hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G :=
    Submodule.span_le.mpr fun M hM => by
      rcases hM with rfl | hM1
      · exact hξ₀
      · rw [Set.mem_singleton_iff.mp hM1]; exact hξ₁
  let d := buildEightPlaneRegularExtData alg hl F hF G hG8 hGF
  let Cnorm := extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub
  have hprops := extNormMatrix_props d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let ePair := extNormPairEquiv d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hz₀_ne hz₁_ne
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let D₀ : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K (alg.V '' I₀)
  let D₁ : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K (alg.V '' I₁)
  have hD₀_le4 : finrank K D₀ ≤ 4 := by
    have h := finrank_span_le_card (R := K) (alg.V '' I₀)
    rw [← Set.ncard_eq_toFinset_card'] at h
    exact h.trans ((Set.ncard_image_le (Set.toFinite _)).trans (by rw [hI₀_card]))
  have hD₁_le4 : finrank K D₁ ≤ 4 := by
    have h := finrank_span_le_card (R := K) (alg.V '' I₁)
    rw [← Set.ncard_eq_toFinset_card'] at h
    exact h.trans ((Set.ncard_image_le (Set.toFinite _)).trans (by omega))
  obtain ⟨hD₀_base, hD₁_base⟩ := pure_row_slice_D_base_le G I₀ I₁ hG_part
    x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ h00 h10 h01 h11 hf00 hf11 hξ₀ hξ₁ hI₀_pure hI₁_pure
  let row0 : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => x'₀ ᵥ* (Cnorm s).1
      map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
      map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
  let row1 : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => x'₁ ᵥ* (Cnorm s).1
      map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
      map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
  have hrow0_inc : ∀ g : d.G_idx, ∀ y : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row0 y.1) ∈ d.B_g g ⊔ D₀ := fun g y w => by
    refine ext_row_slice_inclusion_w7 d g y (Cnorm y.1) (hprops.1 y.1) x'₀ ⊤ D₀ ?_ w Submodule.mem_top
    intro i hiG _ _
    rw [hG_part] at hiG
    rcases hiG with hi0 | hi1
    · exact Or.inr (Submodule.subset_span ⟨i, hi0, rfl⟩)
    · obtain ⟨u, hu⟩ := hI₁_pure i hi1
      change vecMulVec x₁ u = alg.U i at hu
      exact Or.inl (by rw [← hu, vecMul_vecMulVec_w7, h01, zero_smul, zero_dotProduct])
  have hrow1_inc : ∀ g : d.G_idx, ∀ y : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row1 y.1) ∈ d.B_g g ⊔ D₁ := fun g y w => by
    refine ext_row_slice_inclusion_w7 d g y (Cnorm y.1) (hprops.1 y.1) x'₁ ⊤ D₁ ?_ w Submodule.mem_top
    intro i hiG _ _
    rw [hG_part] at hiG
    rcases hiG with hi0 | hi1
    · obtain ⟨u, hu⟩ := hI₀_pure i hi0
      change vecMulVec x₀ u = alg.U i at hu
      exact Or.inl (by rw [← hu, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct])
    · exact Or.inr (Submodule.subset_span ⟨i, hi1, rfl⟩)
  have hrow0_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row0) ≤ 1 := fun g =>
    ext_row_proj_dim_le_one (d.K_g g) row0 z₀ f₀ hf00 (fun y => hprops.2.1 y.1)
      (d.B_g g) D₀ (d.r g) 1 (d.hr_def g).symm hD₀_le4 hD₀_base (hrow0_inc g) (by have := d.hr_le3 g; omega)
  have hrow1_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row1) ≤ 1 := fun g =>
    ext_row_proj_dim_le_one (d.K_g g) row1 z₁ f₁ hf11 (fun y => hprops.2.2.1 y.1)
      (d.B_g g) D₁ (d.r g) 1 (d.hr_def g).symm hD₁_le4 hD₁_base (hrow1_inc g) (by have := d.hr_le3 g; omega)
  have hd_le2 : ∀ g : d.G_idx, finrank K (d.K_g g) ≤ 2 := fun g => by
    have hinj : Function.Injective (fun y : d.K_g g => (row0 y.1, row1 y.1)) := fun y₁ y₂ heq =>
      Subtype.ext (hprops.2.2.2 (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
    let ψ : d.K_g g →ₗ[K] ((d.K_g g).map row0 × (d.K_g g).map row1) :=
      { toFun := fun y => (⟨row0 y.1, ⟨y.1, y.2, rfl⟩⟩, ⟨row1 y.1, ⟨y.1, y.2, rfl⟩⟩)
        map_add' := fun _ _ => by ext <;> simp [map_add]
        map_smul' := fun _ _ => by ext <;> simp [map_smul] }
    have hψ_inj : Function.Injective ψ := fun _ _ h => hinj
      (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h)))
    have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Module.finrank_prod] at h1
    have := hrow0_le1 g; have := hrow1_le1 g; omega
  have hr_le2 : ∀ g : d.G_idx, d.r g ≤ 2 :=
    ext_no_full_group_of_d_le_two hl hF hG8 hGF d x₀ x₁ f₀ f₁ z₀ z₁
      hx₀F hx₁F hF_span hf00 hf01 hf10 hf11 hξ₀ hξ₁ hd_le2
  let D0_sub : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₀})
  have hD₀_sub_dim3 : finrank K D0_sub = 3 := by
    rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hf₀_ne]
  have hD₀_eq4 : finrank K D₀ = 4 := by
    by_contra hne
    have hD0_eq3 : finrank K D₀ = 3 := by
      have h3 : 3 ≤ finrank K D₀ := le_trans (le_of_eq hD₀_sub_dim3.symm) (Submodule.finrank_mono hD₀_base)
      omega
    have hrow0_0 : ∀ g : d.G_idx, (d.K_g g).map row0 = ⊥ := fun g => by
      by_contra hnb
      obtain ⟨_, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
      obtain ⟨s, hs, rfl⟩ := hv
      have hB_le2 : finrank K (d.B_g g) ≤ 2 := hr_le2 g
      have hli2 : LinearIndependent K ![f₀, row0 s] := by
        rw [linearIndependent_fin2]; refine ⟨hv0, fun a ha => ?_⟩
        have hd : a * (row0 s ⬝ᵥ z₀) = f₀ ⬝ᵥ z₀ := by
          simpa [smul_dotProduct, smul_eq_mul] using congrArg (fun w => w ⬝ᵥ z₀) ha
        rw [hf00, show row0 s ⬝ᵥ z₀ = 0 from by rw [dotProduct_comm]; exact hprops.2.1 s, mul_zero] at hd
        exact one_ne_zero hd.symm
      let W2 : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
        matricesInto (S := Fin 3) (Submodule.span K ({f₀, row0 s} : Set (Fin 3 → K)))
      have hW2_le : W2 ≤ d.B_g g ⊔ D₀ := by
        intro M hM
        have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
          ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
        rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
        have hmr : M r ∈ Submodule.span K ({f₀, row0 s} : Set (Fin 3 → K)) := by
          have h' := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩
          have heq : M.vecMulLinear (Pi.single r 1) = M r := by
            ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
          rwa [heq] at h'
        generalize M r = m_r at hmr ⊢
        induction hmr using Submodule.span_induction with
        | mem v hv =>
          rcases hv with hvf | hv1
          · rw [hvf]; refine Submodule.mem_sup_right (hD₀_base ?_)
            rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
            have heq : (vecMulVec (Pi.single r (1 : K)) f₀).vecMulLinear q = (q r) • f₀ := by
              ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          · rw [Set.mem_singleton_iff.mp hv1]; exact hrow0_inc g ⟨s, hs⟩ (Pi.single r 1)
        | zero =>
          have : vecMulVec (Pi.single r (1 : K)) (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
          rw [this]; exact Submodule.zero_mem _
        | add u v _ _ ih1 ih2 =>
          have : vecMulVec (Pi.single r (1 : K)) (u + v) =
              vecMulVec (Pi.single r (1 : K)) u + vecMulVec (Pi.single r (1 : K)) v := by
            ext a b; simp [vecMulVec, mul_add]
          rw [this]; exact Submodule.add_mem _ ih1 ih2
        | smul c v _ ih =>
          have : vecMulVec (Pi.single r (1 : K)) (c • v) = c • vecMulVec (Pi.single r (1 : K)) v := by
            ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm]
          rw [this]; exact Submodule.smul_mem _ _ ih
      have hdimW : finrank K W2 = 6 := by
        rw [finrank_matricesInto, Fintype.card_fin, pair_set_eq_range_w7, finrank_span_eq_card hli2]; decide
      have hm := Submodule.finrank_mono hW2_le
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) D₀
      rw [hdimW] at hm; omega
    have hbot0 : (⊤ : Submodule K d.S).map row0 = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨s, _, rfl⟩
      rw [← d.hproj_sum s, map_sum]
      refine Submodule.sum_mem _ fun g _ => ?_
      have : row0 (d.proj g s).1 ∈ (d.K_g g).map row0 := ⟨(d.proj g s).1, (d.proj g s).2, rfl⟩
      rwa [hrow0_0 g, Submodule.mem_bot] at this
    have hf₁_ne : f₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf11; exact one_ne_zero hf11.symm
    obtain ⟨s₀, hs₀⟩ := ePair.surjective (⟨f₁, by change z₀ ⬝ᵥ f₁ = 0; rw [dotProduct_comm]; exact hf10⟩, 0)
    have hmem : row0 s₀ ∈ (⊤ : Submodule K d.S).map row0 := ⟨s₀, Submodule.mem_top, rfl⟩
    rw [hbot0, Submodule.mem_bot] at hmem
    exact hf₁_ne ((congrArg Subtype.val (congrArg Prod.fst hs₀)).symm.trans hmem)
  have hex_H0 : ∃ H₀ ∈ D₀, H₀ ∉ D0_sub := by
    by_contra! hall
    have hm := Submodule.finrank_mono hall
    omega
  obtain ⟨H₀, hH₀_D0, hH₀_not⟩ := hex_H0
  have hD₀_eq_span : D₀ = D0_sub ⊔ Submodule.span K {H₀} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hD₀_base (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hH₀_D0)))
    have hinf : D0_sub ⊓ Submodule.span K {H₀} = ⊥ := by
      rw [eq_bot_iff]; rintro M ⟨hM1, hM2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hM2
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; apply hH₀_not; simpa [hc] using D0_sub.smul_mem c⁻¹ hM1
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq D0_sub (Submodule.span K {H₀})
    have hH0_ne : H₀ ≠ 0 := fun hz => hH₀_not (hz ▸ D0_sub.zero_mem)
    rw [hinf, finrank_bot, add_zero, hD₀_sub_dim3, finrank_span_singleton hH0_ne] at hsup
    rw [hD₀_eq4]; omega
  have hex_r0 : ∃ r₀ : Fin 3, ¬ (H₀.vecMulLinear (Pi.single r₀ 1) ∈ Submodule.span K ({f₀} : Set (Fin 3 → K))) := by
    by_contra! hall; apply hH₀_not; rw [mem_matricesInto]; rintro _ ⟨w, rfl⟩
    have hw : w = ∑ r₀ : Fin 3, w r₀ • Pi.single r₀ (1 : K) := by ext j; simp [Pi.single_apply]
    rw [hw, map_sum]; refine Submodule.sum_mem _ fun r₀ _ => ?_
    rw [map_smul]; exact Submodule.smul_mem _ _ (hall r₀)
  obtain ⟨r₀, hr₀⟩ := hex_r0
  let v₀ : Fin 3 → K := H₀.vecMulLinear (Pi.single r₀ 1)
  let L_line : Submodule K (Fin 3 → K) := coordinateHyperplane z₀ ⊓ Submodule.span K {f₀, v₀}
  have hL_le1 : finrank K L_line ≤ 1 := by
    have hnot_sub : ¬ Submodule.span K ({f₀, v₀} : Set (Fin 3 → K)) ≤ coordinateHyperplane z₀ := fun hle => by
      have hf0_in : f₀ ∈ coordinateHyperplane z₀ := hle (Submodule.subset_span (by simp))
      change z₀ ⬝ᵥ f₀ = 0 at hf0_in
      rw [dotProduct_comm, hf00] at hf0_in; exact one_ne_zero hf0_in
    have hlt : L_line < Submodule.span K ({f₀, v₀} : Set (Fin 3 → K)) :=
      lt_of_le_of_ne inf_le_right fun heq => hnot_sub (heq ▸ inf_le_left)
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hdim2 : finrank K (Submodule.span K ({f₀, v₀} : Set (Fin 3 → K))) ≤ 2 := by
      have h := finrank_span_le_card (R := K) ({f₀, v₀} : Set (Fin 3 → K))
      rw [← Set.ncard_eq_toFinset_card'] at h
      exact h.trans ((Set.ncard_insert_le f₀ {v₀}).trans (by simp))
    omega
  have hrow0_in_L : ∀ s : d.S, row0 s ∈ L_line := fun s => by
    rw [← d.hproj_sum s, map_sum]
    refine Submodule.sum_mem _ fun g _ => ?_
    let sg := (d.proj g s).1
    change row0 sg ∈ L_line
    refine ⟨hprops.2.1 sg, ?_⟩
    by_contra hnot_mem
    let q0_map := D0_sub.mkQ
    have hrow_sg_ne : row0 sg ≠ 0 := fun hz => hnot_mem (hz ▸ Submodule.zero_mem _)
    have hY_inj : Disjoint (matricesInto (S := Fin 3) (Submodule.span K {row0 sg})) D0_sub := by
      rw [disjoint_iff, eq_bot_iff]; rintro M ⟨hM1, hM2⟩
      ext r c
      have hmr1 : M.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({row0 sg} : Set (Fin 3 → K)) :=
        (mem_matricesInto _ M).mp hM1 ⟨Pi.single r 1, rfl⟩
      have hmr2 : M.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({f₀} : Set (Fin 3 → K)) :=
        (mem_matricesInto _ M).mp hM2 ⟨Pi.single r 1, rfl⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmr1
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmr2
      have ha0 : a = 0 := by
        have hdot := congrArg (fun v => v ⬝ᵥ z₀) (hb.trans ha.symm)
        rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf00,
          show row0 sg ⬝ᵥ z₀ = 0 from by rw [dotProduct_comm]; exact hprops.2.1 sg,
          mul_one, mul_zero] at hdot
        have h0_eq : M.vecMulLinear (Pi.single r 1) = 0 := by rw [← hb, hdot, zero_smul]
        rw [h0_eq] at ha; exact (smul_eq_zero.mp ha).resolve_right hrow_sg_ne
      have h0_eq : M.vecMulLinear (Pi.single r 1) = 0 := by rw [← ha, ha0, zero_smul]
      simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun h0_eq c
    let Ysg := matricesInto (S := Fin 3) (Submodule.span K {row0 sg})
    have hYsg_le : Ysg ≤ d.B_g g ⊔ D₀ := by
      intro M hM
      have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
        ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
      rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
      have hmr : M r ∈ Submodule.span K ({row0 sg} : Set (Fin 3 → K)) := by
        have h' := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩
        have heq : M.vecMulLinear (Pi.single r 1) = M r := by
          ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
        rwa [heq] at h'
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr
      rw [show M r = k • row0 sg from hk.symm]
      have hsc : vecMulVec (Pi.single r (1 : K)) (k • row0 sg) = k • vecMulVec (Pi.single r 1) (row0 sg) := by
        ext a b; simp only [vecMulVec, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsc]; exact Submodule.smul_mem _ _ (hrow0_inc g (d.proj g s) (Pi.single r 1))
    have hYsg_dim3 : finrank K Ysg = 3 := by
      rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hrow_sg_ne]
    have hquot_Ysg : finrank K (Ysg.map q0_map) = 3 := by
      have hk : (q0_map.domRestrict Ysg).ker = ⊥ := by
        rw [eq_bot_iff]; rintro ⟨M, hM⟩ hm
        change q0_map M = 0 at hm
        have hMD0 : M ∈ D0_sub := (Submodule.Quotient.mk_eq_zero D0_sub).mp hm
        have hmem_inf : M ∈ matricesInto (S := Fin 3) (Submodule.span K {row0 sg}) ⊓ D0_sub := ⟨hM, hMD0⟩
        rw [disjoint_iff.mp hY_inj, Submodule.mem_bot] at hmem_inf
        exact Subtype.ext hmem_inf
      have hd := (q0_map.domRestrict Ysg).finrank_range_add_finrank_ker
      rw [hk, finrank_bot, add_zero, show (q0_map.domRestrict Ysg).range = Ysg.map q0_map from by
        ext x; simp [LinearMap.domRestrict]] at hd
      rw [hd, hYsg_dim3]
    have hquot_rhs : finrank K ((d.B_g g ⊔ D₀).map q0_map) ≤ 3 := by
      rw [Submodule.map_sup, hD₀_eq_span, Submodule.map_sup]
      have hbot : (D0_sub.map q0_map) = ⊥ := by
        rw [eq_bot_iff]; rintro _ ⟨M, hM, rfl⟩; exact (Submodule.Quotient.mk_eq_zero D0_sub).mpr hM
      rw [hbot, bot_sup_eq]
      have hm := Submodule.finrank_sup_add_finrank_inf_eq ((d.B_g g).map q0_map) ((Submodule.span K {H₀}).map q0_map)
      have h1 : finrank K ((d.B_g g).map q0_map) ≤ 2 := (Submodule.finrank_map_le _ _).trans (by rw [← d.hr_def g]; exact hr_le2 g)
      have h2 : finrank K ((Submodule.span K {H₀}).map q0_map) ≤ 1 :=
        (Submodule.finrank_map_le _ _).trans ((finrank_span_le_card (R := K) _).trans (by simp))
      omega
    have hmap_eq : Ysg.map q0_map = (d.B_g g ⊔ D₀).map q0_map := by
      have hle_map : Ysg.map q0_map ≤ (d.B_g g ⊔ D₀).map q0_map := Submodule.map_mono (f := q0_map) hYsg_le
      have hmono := Submodule.finrank_mono hle_map
      exact Submodule.eq_of_le_of_finrank_eq hle_map (by omega)
    have hH0_mem : q0_map H₀ ∈ Ysg.map q0_map := by rw [hmap_eq]; exact ⟨H₀, Submodule.mem_sup_right hH₀_D0, rfl⟩
    obtain ⟨M_sg, hM_sg, hMeq⟩ := hH0_mem
    have hdiff : H₀ - M_sg ∈ D0_sub := (Submodule.Quotient.mk_eq_zero D0_sub).mp (sub_eq_zero.mpr hMeq.symm)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ (H₀ - M_sg)).mp hdiff ⟨Pi.single r₀ 1, rfl⟩)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M_sg).mp hM_sg ⟨Pi.single r₀ 1, rfl⟩)
    have hv0_comb : v₀ = a • f₀ + b • row0 sg := by
      calc v₀ = (H₀ - M_sg).vecMulLinear (Pi.single r₀ 1) + M_sg.vecMulLinear (Pi.single r₀ 1) := by
            ext j; simp [v₀, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
        _ = a • f₀ + b • row0 sg := by rw [← ha, ← hb]
    have hb_ne : b ≠ 0 := fun hb0 => hr₀ (by
      change v₀ ∈ _
      rw [hv0_comb, hb0, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    apply hnot_mem
    rw [show row0 sg = b⁻¹ • v₀ + (-(b⁻¹ * a)) • f₀ from by
      rw [hv0_comb, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
      ext j; simp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have htop_row0 : coordinateHyperplane z₀ ≤ L_line := fun v hv => by
    obtain ⟨s, hs⟩ := ePair.surjective (⟨v, hv⟩, 0)
    have hv_eq : row0 s = v := congrArg Subtype.val (congrArg Prod.fst hs)
    rw [← hv_eq]; exact hrow0_in_L s
  have hdim_z0 : finrank K (coordinateHyperplane z₀) = 2 := by
    have hh := finrank_coordinateHyperplane_add_one z₀ hz₀_ne
    rw [Fintype.card_fin] at hh; omega
  have hmono := Submodule.finrank_mono htop_row0
  omega

end SharedPlaneSubspaceHelpers

section Leaf3SixVisibleExterior

variable {K I : Type*} [Field K] [Fintype I]

set_option maxHeartbeats 3000000 in
private lemma p6_ext_case1_axspan1
    {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K] [UpstreamW64Capacities K I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv6_le : (alg.visibleTestLabels G).ncard ≤ 6)
    (x₀ f₀ x₁ f₁ x'₀ x'₁ z₀ z₁ f_star z_star : Fin 3 → K)
    (I₀ I₁ : Set I) (H₁ H₂ : I)
    (hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G)
    (d : EightPlaneRegularExtData alg F G)
    (hx₀_ne : x₀ ≠ 0)
    (hli_x : LinearIndependent K ![x₀, x₁])
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (hli_f : LinearIndependent K ![f₀, f₁])
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hz₀_ne : z₀ ≠ 0) (hz₁_ne : z₁ ≠ 0)
    (hf0z : f₀ ⬝ᵥ z_star = 0) (hf1z : f₁ ⬝ᵥ z_star = 0)
    (hfs0 : f_star ⬝ᵥ z₀ = 0) (hfs1 : f_star ⬝ᵥ z₁ = 0) (hfsz : f_star ⬝ᵥ z_star = 1)
    (hv_eq6 : (alg.visibleTestLabels G).ncard = 6)
    (hdisj : Disjoint I₀ I₁)
    (huni : I₀ ∪ I₁ = alg.visibleTestLabels G)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁)
    (hHne : H₁ ≠ H₂)
    (hH_eq : G \ alg.visibleTestLabels G = {H₁, H₂})
    (hH1_G : H₁ ∈ G) (hH2_G : H₂ ∈ G)
    (hH1_nvis : H₁ ∉ alg.visibleTestLabels G) (hH2_nvis : H₂ ∉ alg.visibleTestLabels G)
    (hG_split : G = I₀ ∪ I₁ ∪ {H₁, H₂})
    (hvis_kill : ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0) :
    let D0_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₀})
    let D1_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₁})
    let H_B : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {alg.V H₁, alg.V H₂}
    let D0_hat := D0_base ⊔ H_B
    let D1_hat := D1_base ⊔ H_B
    let Cnorm := extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub
    let ePair := extNormPairEquiv d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hz₀_ne hz₁_ne
      h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
    let row0 : d.S →ₗ[K] (Fin 3 → K) :=
      { toFun := fun s => x'₀ ᵥ* (Cnorm s).1
        map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
        map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
    let row1 : d.S →ₗ[K] (Fin 3 → K) :=
      { toFun := fun s => x'₁ ᵥ* (Cnorm s).1
        map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
        map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
    let eZ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
      { toFun := fun M => M *ᵥ z_star
        map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ z_star
        map_smul' := fun c M => Matrix.smul_mulVec c M z_star }
    let β₁ : Fin 3 → K := alg.V H₁ *ᵥ z_star
    let β₂ : Fin 3 → K := alg.V H₂ *ᵥ z_star
    let AxSpan : Submodule K (Fin 3 → K) := Submodule.span K {β₁, β₂}
    let η : d.S →ₗ[K] (Fin 3 → K) :=
      { toFun := fun s => (row0 s ⬝ᵥ z_star) • x₀ + (row1 s ⬝ᵥ z_star) • x₁
        map_add' := fun s₁ s₂ => by simp only [map_add, add_dotProduct, add_smul]; abel
        map_smul' := fun c s => by simp only [map_smul, smul_dotProduct, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
    (hHB_le2 : finrank K H_B ≤ 2) →
    (hD0_b_dim3 : finrank K D0_base = 3) →
    (hD1_b_dim3 : finrank K D1_base = 3) →
    (hV_I₀_D0 : ∀ i ∈ I₀, alg.V i ∈ D0_base) →
    (hV_I₁_D1 : ∀ i ∈ I₁, alg.V i ∈ D1_base) →
    (hprops : (∀ s : d.S, d.qMap_cod (Cnorm s) = s) ∧
      (∀ s : d.S, (x'₀ ᵥ* (Cnorm s).1) ∈ coordinateHyperplane z₀) ∧
      (∀ s : d.S, (x'₁ ᵥ* (Cnorm s).1) ∈ coordinateHyperplane z₁) ∧
      Function.Injective (fun s : d.S => (x'₀ ᵥ* (Cnorm s).1, x'₁ ᵥ* (Cnorm s).1))) →
    (hrow0_inc : ∀ g : d.G_idx, ∀ y : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row0 y.1) ∈ d.B_g g ⊔ D0_hat) →
    (hrow1_inc : ∀ g : d.G_idx, ∀ y : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row1 y.1) ∈ d.B_g g ⊔ D1_hat) →
    (hrow0_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row0) ≤ 1) →
    (hrow1_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row1) ≤ 1) →
    (hd_le2 : ∀ g : d.G_idx, finrank K (d.K_g g) ≤ 2) →
    (hr_le2 : ∀ g : d.G_idx, d.r g ≤ 2) →
    (hD0_eZ : D0_base ≤ eZ.ker) →
    (hD1_eZ : D1_base ≤ eZ.ker) →
    (hHB_eZ : H_B.map eZ = AxSpan) →
    (hAx_pos : 1 ≤ finrank K AxSpan) →
    (hCnorm_z : ∀ s : d.S, (Cnorm s).1 *ᵥ z_star = η s) →
    (hη_surj : ∀ x ∈ F, ∃ s : d.S, η s = x) →
    (haxis_slice : ∀ (g : d.G_idx) (τ : d.K_g g) (ρ : Fin 3 → K),
      (∀ b ∈ d.B_g g, (b *ᵥ z_star) ⬝ᵥ ρ = 0) →
      vecMulVec (η τ.1) ρ =
        (((alg.V H₁ *ᵥ z_star) ⬝ᵥ ρ) * trace (alg.W H₁ * (Cnorm τ.1).1)) • alg.U H₁ +
        (((alg.V H₂ *ᵥ z_star) ⬝ᵥ ρ) * trace (alg.W H₂ * (Cnorm τ.1).1)) • alg.U H₂) →
    (hvec_expand' : ∀ (v : Fin 3 → K),
      v = (v ⬝ᵥ z₀) • f₀ + (v ⬝ᵥ z₁) • f₁ + (v ⬝ᵥ z_star) • f_star) →
    (hanti_dim3 : ∀ (g : d.G_idx) (τ : d.K_g g),
      ((row0 τ.1 ≠ 0 ∧ row0 τ.1 ⬝ᵥ z_star = 0) ∨ (row1 τ.1 ≠ 0 ∧ row1 τ.1 ⬝ᵥ z_star = 0)) →
      3 ≤ finrank K ↥((d.B_g g ⊔ H_B) ⊓ eZ.ker)) →
    (hactive_group_r2_and_d1_when_eta :
      ∀ g : d.G_idx, (∃ τ : d.K_g g, η τ.1 ≠ 0) → finrank K ↥((d.B_g g).map eZ ⊔ AxSpan) = 3) →
    (hAx1 : finrank K AxSpan = 1) →
    (∀ g : d.G_idx, d.K_g g ≠ ⊥ → d.r g = 2 ∧ finrank K (d.K_g g) = 1) ∧
    (∃ (L : Submodule K (Fin 3 → K)) (g₁ g₂ : d.G_idx),
      finrank K L ≤ 2 ∧
      (∀ g : d.G_idx, d.K_g g ≠ ⊥ → (∃ τ : d.K_g g, η τ.1 ≠ 0) → 2 ≤ finrank K ((d.B_g g).map eZ)) ∧
      (finrank K AxSpan = 1 →
        (∃ β : Fin 3 → K, β ≠ 0 ∧ AxSpan = Submodule.span K {β} ∧
          (∃ h ∈ L, h ⬝ᵥ β = 1) ∧
          (∀ g : d.G_idx, d.K_g g ≠ ⊥ → (∀ τ : d.K_g g, η τ.1 = 0) →
            ∃ b ∈ d.B_g g, b *ᵥ z_star = β))) ∧
      (finrank K AxSpan = 2 →
        ∀ g : d.G_idx, d.K_g g ≠ ⊥ → 2 ≤ finrank K ((d.B_g g).map eZ)) ∧
      (∀ g : d.G_idx, d.K_g g ≠ ⊥ → d.dirs g ∉ L →
        (∀ s_idx : Fin 2, finrank K (↥(⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ g),
          ((d.K_g g').map (if s_idx = 0 then row0 else row1) : Submodule K (Fin 3 → K)))) ≤ 1))) := by
  intro D0_base D1_base H_B D0_hat D1_hat Cnorm ePair row0 row1 eZ β₁ β₂ AxSpan η
    hHB_le2 hD0_b_dim3 hD1_b_dim3 hV_I₀_D0 hV_I₁_D1 hprops
    hrow0_inc hrow1_inc hrow0_le1 hrow1_le1 hd_le2 hr_le2
    hD0_eZ hD1_eZ hHB_eZ hAx_pos hCnorm_z hη_surj haxis_slice hvec_expand' hanti_dim3
    hactive_group_r2_and_d1_when_eta hAx1
  obtain ⟨β, hβ_mem, hβ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := AxSpan)
    (fun hb => by rw [hb, finrank_bot] at hAx1; omega)
  have hAx_eq : AxSpan = Submodule.span K {β} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hAx1 hβ_mem hβ_ne
  have hη_r2_and_d2_excl : ∀ g : d.G_idx,
      (d.K_g g ≠ ⊥ → d.r g = 2) ∧
      (∀ τ : d.K_g g, η τ.1 ≠ 0 → 2 ≤ finrank K ((d.B_g g).map eZ)) ∧
      (¬ (∃ τ₁ : d.K_g g, η τ₁.1 ≠ 0) ∨ ¬ (∃ τ₀ : d.K_g g, τ₀ ≠ 0 ∧ η τ₀.1 = 0)) := by
    intro g
    have h_no_mix : ¬ ((∃ τ₁ : d.K_g g, η τ₁.1 ≠ 0) ∧ (∃ τ₀ : d.K_g g, τ₀ ≠ 0 ∧ η τ₀.1 = 0)) := by
      rintro ⟨⟨τ₁, h1⟩, ⟨τ₀, h0_ne, h0⟩⟩
      have hsup3 := hactive_group_r2_and_d1_when_eta g ⟨τ₁, h1⟩
      have him_eZ : finrank K ((d.B_g g ⊔ H_B).map eZ) = 3 := by
        apply le_antisymm
        · have hm := Submodule.finrank_le ((d.B_g g ⊔ H_B).map eZ)
          rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
        · have hseq : (d.B_g g ⊔ H_B).map eZ = (d.B_g g).map eZ ⊔ AxSpan := by
            rw [Submodule.map_sup, hHB_eZ]
          rw [hseq, hsup3]
      have hker_le1 : finrank K ↥((d.B_g g ⊔ H_B) ⊓ eZ.ker) ≤ 1 := by
        let fZ := eZ.domRestrict (d.B_g g ⊔ H_B)
        have hd := fZ.finrank_range_add_finrank_ker
        have hrng : fZ.range = (d.B_g g ⊔ H_B).map eZ := by
          ext x; constructor
          · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        have hker : fZ.ker.map (d.B_g g ⊔ H_B).subtype = (d.B_g g ⊔ H_B) ⊓ eZ.ker := by
          ext M; constructor
          · rintro ⟨⟨y, hy⟩, hkerM, rfl⟩; exact ⟨hy, hkerM⟩
          · rintro ⟨hy, hkerM⟩; exact ⟨⟨M, hy⟩, hkerM, rfl⟩
        have hker_dim : finrank K fZ.ker = finrank K ↥((d.B_g g ⊔ H_B) ⊓ eZ.ker) := by
          rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
        have hsum_le4 := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) H_B
        have hB_le2 : finrank K (d.B_g g) ≤ 2 := by rw [← d.hr_def g]; exact hr_le2 g
        rw [hrng, him_eZ, hker_dim] at hd; omega
      have hnz0 : (row0 τ₀.1 ≠ 0 ∧ row0 τ₀.1 ⬝ᵥ z_star = 0) ∨ (row1 τ₀.1 ≠ 0 ∧ row1 τ₀.1 ⬝ᵥ z_star = 0) := by
        have hpair_ne : row0 τ₀.1 ≠ 0 ∨ row1 τ₀.1 ≠ 0 := by
          by_contra hboth; push Not at hboth
          exact h0_ne (Subtype.ext (hprops.2.2.2 (Prod.ext (hboth.1.trans (map_zero row0).symm) (hboth.2.trans (map_zero row1).symm))))
        have hzs0 : row0 τ₀.1 ⬝ᵥ z_star = 0 ∧ row1 τ₀.1 ⬝ᵥ z_star = 0 := by
          have hc := Fintype.linearIndependent_iff.mp hli_x ![row0 τ₀.1 ⬝ᵥ z_star, row1 τ₀.1 ⬝ᵥ z_star]
            (by simpa [η, Fin.sum_univ_two] using h0)
          exact ⟨hc 0, hc 1⟩
        rcases hpair_ne with r0 | r1
        · exact Or.inl ⟨r0, hzs0.1⟩
        · exact Or.inr ⟨r1, hzs0.2⟩
      have h3le := hanti_dim3 g τ₀ hnz0
      omega
    refine ⟨?_, ?_, by tauto⟩
    · intro hne
      by_cases heta : ∃ τ : d.K_g g, η τ.1 ≠ 0
      · have hsup3 := hactive_group_r2_and_d1_when_eta g heta
        have hsupeq := Submodule.finrank_sup_add_finrank_inf_eq ((d.B_g g).map eZ) AxSpan
        have hB_le := Submodule.finrank_map_le eZ (d.B_g g)
        have hB_le2 : finrank K (d.B_g g) ≤ 2 := by rw [← d.hr_def g]; exact hr_le2 g
        rw [hsup3, hAx1] at hsupeq
        rw [d.hr_def g]; omega
      · push Not at heta
        obtain ⟨τ₀, hτ0_mem, hτ0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hnz0 : (row0 τ₀ ≠ 0 ∧ row0 τ₀ ⬝ᵥ z_star = 0) ∨ (row1 τ₀ ≠ 0 ∧ row1 τ₀ ⬝ᵥ z_star = 0) := by
          have hpair_ne : row0 τ₀ ≠ 0 ∨ row1 τ₀ ≠ 0 := by
            by_contra hboth; push Not at hboth
            exact hτ0_ne (hprops.2.2.2 (Prod.ext (hboth.1.trans (map_zero row0).symm) (hboth.2.trans (map_zero row1).symm)))
          have hzs0 : row0 τ₀ ⬝ᵥ z_star = 0 ∧ row1 τ₀ ⬝ᵥ z_star = 0 := by
            have hc := Fintype.linearIndependent_iff.mp hli_x ![row0 τ₀ ⬝ᵥ z_star, row1 τ₀ ⬝ᵥ z_star]
              (by simpa [η, Fin.sum_univ_two] using heta ⟨τ₀, hτ0_mem⟩)
            exact ⟨hc 0, hc 1⟩
          rcases hpair_ne with r0 | r1
          · exact Or.inl ⟨r0, hzs0.1⟩
          · exact Or.inr ⟨r1, hzs0.2⟩
        have h3le := hanti_dim3 g ⟨τ₀, hτ0_mem⟩ hnz0
        have hm := Submodule.finrank_mono (show ((d.B_g g ⊔ H_B) ⊓ eZ.ker) ≤ d.B_g g ⊔ H_B from inf_le_left)
        let fZ := eZ.domRestrict (d.B_g g ⊔ H_B)
        have hd := fZ.finrank_range_add_finrank_ker
        have hrng_pos : 1 ≤ finrank K fZ.range := by
          have hsub : AxSpan ≤ fZ.range := by
            rw [← hHB_eZ]; rintro _ ⟨M, hM, rfl⟩; exact ⟨⟨M, Submodule.mem_sup_right hM⟩, rfl⟩
          exact hAx_pos.trans (Submodule.finrank_mono hsub)
        have hker_dim : finrank K fZ.ker = finrank K ↥((d.B_g g ⊔ H_B) ⊓ eZ.ker) := by
          have hker : fZ.ker.map (d.B_g g ⊔ H_B).subtype = (d.B_g g ⊔ H_B) ⊓ eZ.ker := by
            ext M; constructor
            · rintro ⟨⟨y, hy⟩, hkerM, rfl⟩; exact ⟨hy, hkerM⟩
            · rintro ⟨hy, hkerM⟩; exact ⟨⟨M, hy⟩, hkerM, rfl⟩
          rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
        have hsum_le := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) H_B
        have hB_le2 : finrank K (d.B_g g) ≤ 2 := by rw [← d.hr_def g]; exact hr_le2 g
        rw [hker_dim] at hd
        rw [d.hr_def g]; omega
    · intro τ hη_ne
      have hsup3 := hactive_group_r2_and_d1_when_eta g ⟨τ, hη_ne⟩
      have hsupeq := Submodule.finrank_sup_add_finrank_inf_eq ((d.B_g g).map eZ) AxSpan
      rw [hsup3, hAx1] at hsupeq; omega
  -- Now exclude `finrank K (d.K_g g) = 2` in Case 1:
  have hd_le1 : ∀ g : d.G_idx, finrank K (d.K_g g) ≤ 1 := fun g => by
    by_contra! hgt1
    have hgd2 : finrank K (d.K_g g) = 2 := by have := hd_le2 g; omega
    have hgr2 : d.r g = 2 := (hη_r2_and_d2_excl g).1 (fun hb => by rw [hb, finrank_bot] at hgd2; omega)
    by_cases heta : ∃ τ : d.K_g g, η τ.1 ≠ 0
    · -- `η` is injective on `K_g g` (`h_no_mix`!), hence `η(K_g g) = F`:
      have hinj_η : Function.Injective (fun τ : d.K_g g => η τ.1) := by
        let fη := η.domRestrict (d.K_g g)
        refine leaf23_inj K (d.K_g g) fη ?_
        intro τ hker; by_contra hne
        exact ((hη_r2_and_d2_excl g).2.2.resolve_left (not_not.mpr heta)) ⟨τ, hne, hker⟩
      have hη_F : (d.K_g g).map η = F := Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨s, _, rfl⟩; exact F.add_mem (F.smul_mem _ hx₀F) (F.smul_mem _ hx₁F))
        (by
          let fη := η.domRestrict (d.K_g g)
          have hrng : fη.range = (d.K_g g).map η := by ext x; simp [fη, LinearMap.domRestrict]
          have hd := leaf23_full K (d.K_g g) fη hinj_η
          rw [hrng,hgd2] at hd; rw [hd,hF])
      -- Every `vecMulVec x ρ` (`x ∈ F, ρ ∈ β^⊥`) lies in `span (alg.U '' d.g_set g)`:
      let W4 : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
        Submodule.span K {M | ∃ x ∈ F, ∃ ρ ∈ coordinateHyperplane β, M = vecMulVec x ρ}
      have hW4_le : W4 ≤ Submodule.span K (alg.U '' d.g_set g) := by
        rw [Submodule.span_le]; rintro _ ⟨x, hxF, ρ, hρ_mem, rfl⟩
        have hx_im : x ∈ (d.K_g g).map η := hη_F.symm ▸ hxF
        obtain ⟨τ, hτ_mem, hητ⟩ := hx_im
        have hex := alg.rotate.exact_formula (vecMulVec z_star ρ) (Cnorm τ).1
        have hlhs : (Cnorm τ).1 * vecMulVec z_star ρ = vecMulVec x ρ := by
          rw [matrix_mul_vecMulVec_w7, hCnorm_z, hητ]
        rw [hlhs] at hex; rw [hex]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hiG : i ∈ G
        · by_cases hiV : i ∈ alg.visibleTestLabels G
          · have htr0 : trace (alg.V i * vecMulVec z_star ρ) = 0 := by
              rw [trace_mul_vecMulVec_w7, hvis_kill i hiV, dotProduct_zero]
            change (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ).1)) • alg.U i ∈ _
            rw [htr0, zero_mul, zero_smul]
            exact Submodule.zero_mem _
          · have him : i ∈ G \ alg.visibleTestLabels G := ⟨hiG, hiV⟩
            have hVz : alg.V i *ᵥ z_star ∈ AxSpan := by
              rw [hH_eq] at him
              rcases him with rfl | h2
              · exact Submodule.subset_span (by simp [β₁])
              · rw [Set.mem_singleton_iff.mp h2]; exact Submodule.subset_span (by simp [β₂])
            rw [hAx_eq] at hVz
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hVz
            have hdot0 : (alg.V i *ᵥ z_star) ⬝ᵥ ρ = 0 := by
              rw [← hc, smul_dotProduct, smul_eq_mul]
              exact mul_eq_zero_of_right c hρ_mem
            have htr0 : trace (alg.V i * vecMulVec z_star ρ) = 0 := by
              rw [trace_mul_vecMulVec_w7, dotProduct_comm, hdot0]
            change (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ).1)) • alg.U i ∈ _
            rw [htr0, zero_mul, zero_smul]
            exact Submodule.zero_mem _
        · by_cases hα : d.α i = d.dirs g
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, d.hg_def g ▸ ⟨hiG, hα⟩, rfl⟩)
          · have hsupp := d.hsupp g ⟨τ, hτ_mem⟩ ⟨i, hiG⟩ hα
            have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ)) ⟨i, hiG⟩
            rw [d.hq_eval (Cnorm τ) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
            obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
            have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by
              rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
            rw [hdot1] at hsupp
            change (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ).1)) • alg.U i ∈ _
            rw [(mul_eq_zero.mp hsupp).resolve_left hc_nz, mul_zero, zero_smul]
            exact Submodule.zero_mem _
      have hW4_dim4 : 4 ≤ finrank K W4 := by
        let bβ := Module.finBasis K (coordinateHyperplane β)
        have hdimβ : finrank K (coordinateHyperplane β) = 2 := by
          have hh := finrank_coordinateHyperplane_add_one β hβ_ne
          rw [Fintype.card_fin] at hh; omega
        let v4 : Fin 4 → Matrix (Fin 3) (Fin 3) K :=
          ![vecMulVec x₀ (bβ ⟨0, by omega⟩).1, vecMulVec x₀ (bβ ⟨1, by omega⟩).1,
            vecMulVec x₁ (bβ ⟨0, by omega⟩).1, vecMulVec x₁ (bβ ⟨1, by omega⟩).1]
        have hv4_mem : ∀ k : Fin 4, v4 k ∈ W4 := fun k => by
          fin_cases k
          · exact Submodule.subset_span ⟨x₀, hx₀F, (bβ ⟨0, by omega⟩).1, (bβ ⟨0, by omega⟩).2, rfl⟩
          · exact Submodule.subset_span ⟨x₀, hx₀F, (bβ ⟨1, by omega⟩).1, (bβ ⟨1, by omega⟩).2, rfl⟩
          · exact Submodule.subset_span ⟨x₁, hx₁F, (bβ ⟨0, by omega⟩).1, (bβ ⟨0, by omega⟩).2, rfl⟩
          · exact Submodule.subset_span ⟨x₁, hx₁F, (bβ ⟨1, by omega⟩).1, (bβ ⟨1, by omega⟩).2, rfl⟩
        have hv4_li : LinearIndependent K v4 := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hleft0 : c 0 • (bβ ⟨0, by omega⟩).1 + c 1 • (bβ ⟨1, by omega⟩).1 = 0 := by
            have hxa := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => x'₀ ᵥ* M) hc
            simp only [vecMul_zero, Fin.sum_univ_four, v4, Fin.isValue, Matrix.cons_val,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecMul_add, Matrix.vecMul_smul,
              vecMul_vecMulVec_w7, h00, h01, one_smul, zero_smul, smul_zero, add_zero] at hxa
            exact hxa
          have hleft1 : c 2 • (bβ ⟨0, by omega⟩).1 + c 3 • (bβ ⟨1, by omega⟩).1 = 0 := by
            have hxa := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => x'₁ ᵥ* M) hc
            simp only [vecMul_zero, Fin.sum_univ_four, v4, Fin.isValue, Matrix.cons_val,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecMul_add, Matrix.vecMul_smul,
              vecMul_vecMulVec_w7, h10, h11, zero_smul, one_smul, smul_zero, zero_add] at hxa
            exact hxa
          have hli_b := bβ.linearIndependent
          have h0_sub : (c 0 • bβ ⟨0, by omega⟩ + c 1 • bβ ⟨1, by omega⟩ : coordinateHyperplane β) = 0 := by
            apply Subtype.ext; simpa using hleft0
          have h1_sub : (c 2 • bβ ⟨0, by omega⟩ + c 3 • bβ ⟨1, by omega⟩ : coordinateHyperplane β) = 0 := by
            apply Subtype.ext; simpa using hleft1
          have hrel0 := Fintype.linearIndependent_iff.mp hli_b
            (fun j : Fin (finrank K (coordinateHyperplane β)) => if j.1 = 0 then c 0 else if j.1 = 1 then c 1 else 0)
            (by
              have hsum : ∑ j : Fin (finrank K (coordinateHyperplane β)),
                  (if j.1 = 0 then c 0 else if j.1 = 1 then c 1 else 0) • bβ j =
                  c 0 • bβ ⟨0, by omega⟩ + c 1 • bβ ⟨1, by omega⟩ := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
                have hr : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
                    (if j.1 = 0 then c 0 else if j.1 = 1 then c 1 else 0) • bβ j = c 1 • bβ ⟨1, by omega⟩ := by
                  rw [Finset.sum_eq_single ⟨1, by omega⟩]
                  · simp
                  · intro j hj hne
                    have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
                    simp [show j.1 ≠ 0 from fun h => hj0 (Fin.ext h), show j.1 ≠ 1 from fun h => hne (Fin.ext h)]
                  · intro hm; exfalso; apply hm; exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
                rw [hr]; simp
              rw [hsum, h0_sub])
          have hrel1 := Fintype.linearIndependent_iff.mp hli_b
            (fun j : Fin (finrank K (coordinateHyperplane β)) => if j.1 = 0 then c 2 else if j.1 = 1 then c 3 else 0)
            (by
              have hsum : ∑ j : Fin (finrank K (coordinateHyperplane β)),
                  (if j.1 = 0 then c 2 else if j.1 = 1 then c 3 else 0) • bβ j =
                  c 2 • bβ ⟨0, by omega⟩ + c 3 • bβ ⟨1, by omega⟩ := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
                have hr : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
                    (if j.1 = 0 then c 2 else if j.1 = 1 then c 3 else 0) • bβ j = c 3 • bβ ⟨1, by omega⟩ := by
                  rw [Finset.sum_eq_single ⟨1, by omega⟩]
                  · simp
                  · intro j hj hne
                    have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
                    simp [show j.1 ≠ 0 from fun h => hj0 (Fin.ext h), show j.1 ≠ 1 from fun h => hne (Fin.ext h)]
                  · intro hm; exfalso; apply hm; exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
                rw [hr]; simp
              rw [hsum, h1_sub])
          intro k
          fin_cases k
          · simpa using hrel0 ⟨0, by omega⟩
          · simpa using hrel0 ⟨1, by omega⟩
          · simpa using hrel1 ⟨0, by omega⟩
          · simpa using hrel1 ⟨1, by omega⟩
        have hsp4 : Submodule.span K (Set.range v4) ≤ W4 := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hv4_mem k)
        have hd := Submodule.finrank_mono hsp4
        rwa [finrank_span_eq_card hv4_li, Fintype.card_fin] at hd
      have hg_card4 : (d.g_set g).ncard = 4 := by rw [d.hg_size g, hgr2, hgd2]
      have hU_le4 : finrank K (Submodule.span K (alg.U '' d.g_set g)) ≤ 4 := by
        have h := finrank_span_le_card (R := K) (alg.U '' d.g_set g)
        rw [← Set.ncard_eq_toFinset_card'] at h
        exact h.trans ((Set.ncard_image_le (Set.toFinite _)).trans (by rw [hg_card4]))
      have hW4_eq : W4 = Submodule.span K (alg.U '' d.g_set g) := by
        have hm := Submodule.finrank_mono hW4_le
        exact Submodule.eq_of_le_of_finrank_eq hW4_le (by omega)
      obtain ⟨j₀, hj₀⟩ := d.hdirs_nonempty g
      have hj_g : j₀.1 ∈ d.g_set g := d.hg_def g ▸ ⟨j₀.2, hj₀⟩
      have hj_W4 : alg.U j₀.1 ∈ W4 := hW4_eq ▸ Submodule.subset_span ⟨j₀.1, hj_g, rfl⟩
      have hkill_orth : ∀ M ∈ W4, d.x₀_orth ᵥ* M = 0 := fun M hM => by
        induction hM using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨x, hxF, ρ, _, rfl⟩ := h
          rw [vecMul_vecMulVec_w7, dotProduct_comm d.x₀_orth x,
            show x ⬝ᵥ d.x₀_orth = 0 from d.hx₀_orth_mem x hxF, zero_smul]
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [Matrix.vecMul_add, ih1, ih2, add_zero]
        | smul k _ _ ih => rw [Matrix.vecMul_smul, ih, smul_zero]
      have h0_orth := hkill_orth _ hj_W4
      obtain ⟨c₀, hc₀_ne, hαj⟩ := d.hα_eq j₀.1 j₀.2
      rw [hαj] at h0_orth
      have hj_dir0 : d.dirs g = 0 := by rw [← hj₀]; exact (smul_eq_zero.mp h0_orth).resolve_left hc₀_ne
      have h10 := d.hy₀ j₀.1 j₀.2; rw [hj₀, hj_dir0, zero_dotProduct] at h10
      exact one_ne_zero h10.symm
    · -- `η = 0` on ALL of `d.K_g g` and `finrank (d.K_g g) = 2`:
      push Not at heta
      -- Choose `τ₀ ∈ K_g g` with `row1 τ₀ = 0 ∧ row0 τ₀ ≠ 0` and `τ₁ ∈ K_g g` with `row0 τ₁ = 0 ∧ row1 τ₁ ≠ 0`:
      have hrow0_surj_1 : finrank K ((d.K_g g).map row0) = 1 := by
        have hle := hrow0_le1 g
        by_contra hne1
        have h0 : (d.K_g g).map row0 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hinj1 : Function.Injective (fun y : d.K_g g => row1 y.1) := fun y₁ y₂ heq => by
          apply Subtype.ext; apply hprops.2.2.2; refine Prod.ext ?_ heq
          have m1 : row0 y₁.1 ∈ (d.K_g g).map row0 := ⟨y₁.1, y₁.2, rfl⟩
          have m2 : row0 y₂.1 ∈ (d.K_g g).map row0 := ⟨y₂.1, y₂.2, rfl⟩
          rw [h0, Submodule.mem_bot] at m1 m2; exact m1.trans m2.symm
        let φ1 : d.K_g g →ₗ[K] (d.K_g g).map row1 :=
          { toFun := fun y => ⟨row1 y.1, ⟨y.1, y.2, rfl⟩⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        have hle1 := LinearMap.finrank_le_finrank_of_injective (show Function.Injective φ1 from fun _ _ h =>
          hinj1 (congrArg Subtype.val h))
        have := hrow1_le1 g; omega
      have hrow1_surj_1 : finrank K ((d.K_g g).map row1) = 1 := by
        have hle := hrow1_le1 g
        by_contra hne1
        have h0 : (d.K_g g).map row1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hinj0 : Function.Injective (fun y : d.K_g g => row0 y.1) := fun y₁ y₂ heq => by
          apply Subtype.ext; apply hprops.2.2.2; refine Prod.ext heq ?_
          have m1 : row1 y₁.1 ∈ (d.K_g g).map row1 := ⟨y₁.1, y₁.2, rfl⟩
          have m2 : row1 y₂.1 ∈ (d.K_g g).map row1 := ⟨y₂.1, y₂.2, rfl⟩
          rw [h0, Submodule.mem_bot] at m1 m2; exact m1.trans m2.symm
        let φ0 : d.K_g g →ₗ[K] (d.K_g g).map row0 :=
          { toFun := fun y => ⟨row0 y.1, ⟨y.1, y.2, rfl⟩⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        have hle0 := LinearMap.finrank_le_finrank_of_injective (show Function.Injective φ0 from fun _ _ h =>
          hinj0 (congrArg Subtype.val h))
        have := hrow0_le1 g; omega
      obtain ⟨τ₀, hτ0_ne, hτ0_r1⟩ : ∃ τ : d.K_g g, τ ≠ 0 ∧ row1 τ.1 = 0 := by
        let r1 := row1.domRestrict (d.K_g g)
        have hd := leaf23_rank K (d.K_g g) r1
        have hrng : r1.range = (d.K_g g).map row1 := by
          ext x; constructor
          · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        rw [hrng, hrow1_surj_1, hgd2] at hd
        obtain ⟨τ, hτk, hτne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := r1.ker) (fun hb => by rw [hb, finrank_bot] at hd; omega)
        exact ⟨τ, hτne, hτk⟩
      obtain ⟨τ₁, hτ1_ne, hτ1_r0⟩ : ∃ τ : d.K_g g, τ ≠ 0 ∧ row0 τ.1 = 0 := by
        let r0 := row0.domRestrict (d.K_g g)
        have hd := leaf23_rank K (d.K_g g) r0
        have hrng : r0.range = (d.K_g g).map row0 := by
          ext x; constructor
          · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        rw [hrng, hrow0_surj_1, hgd2] at hd
        obtain ⟨τ, hτk, hτne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := r0.ker) (fun hb => by rw [hb, finrank_bot] at hd; omega)
        exact ⟨τ, hτne, hτk⟩
      -- For `τ₀`, `row0 τ₀ ≠ 0` and `row0 τ₀ ⬝ᵥ z_star = 0`, so `K_g_old := (B_g g ⊔ H_B) ⊓ eZ.ker` has `finrank = 3`,
      -- `B_g g ⊓ H_B = ⊥`, `finrank H_B = 2`, `(B_g g).map eZ = AxSpan`, `K_g_old ⊓ D0_base = ⊥`, `K_g_old ⊓ D1_base = ⊥`:
      have hτ0_r0_ne : row0 τ₀.1 ≠ 0 := fun hz => hτ0_ne (Subtype.ext (hprops.2.2.2 (Prod.ext (hz.trans (map_zero row0).symm) (hτ0_r1.trans (map_zero row1).symm))))
      have hτ1_r1_ne : row1 τ₁.1 ≠ 0 := fun hz => hτ1_ne (Subtype.ext (hprops.2.2.2 (Prod.ext (hτ1_r0.trans (map_zero row0).symm) (hz.trans (map_zero row1).symm))))
      have hτ0_zs : row0 τ₀.1 ⬝ᵥ z_star = 0 := by
        have hc := Fintype.linearIndependent_iff.mp hli_x ![row0 τ₀.1 ⬝ᵥ z_star, row1 τ₀.1 ⬝ᵥ z_star]
          (by simpa [η, Fin.sum_univ_two] using heta τ₀)
        exact hc 0
      have hτ1_zs : row1 τ₁.1 ⬝ᵥ z_star = 0 := by
        have hc := Fintype.linearIndependent_iff.mp hli_x ![row0 τ₁.1 ⬝ᵥ z_star, row1 τ₁.1 ⬝ᵥ z_star]
          (by simpa [η, Fin.sum_univ_two] using heta τ₁)
        exact hc 1
      let K_g_old : Submodule K (Matrix (Fin 3) (Fin 3) K) := (d.B_g g ⊔ H_B) ⊓ eZ.ker
      have h3_le : 3 ≤ finrank K K_g_old := hanti_dim3 g τ₀ (Or.inl ⟨hτ0_r0_ne, hτ0_zs⟩)
      have hHB2_Bg_disj : finrank K H_B = 2 ∧ d.B_g g ⊓ H_B = ⊥ ∧ finrank K K_g_old = 3 := by
        let fZ := eZ.domRestrict (d.B_g g ⊔ H_B)
        have hd := fZ.finrank_range_add_finrank_ker
        have hrng : fZ.range = (d.B_g g ⊔ H_B).map eZ := by
          ext x; constructor
          · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        have hker : fZ.ker.map (d.B_g g ⊔ H_B).subtype = K_g_old := by
          ext M; constructor
          · rintro ⟨⟨y, hy⟩, hkerM, rfl⟩; exact ⟨hy, hkerM⟩
          · rintro ⟨hy, hkerM⟩; exact ⟨⟨M, hy⟩, hkerM, rfl⟩
        have hker_dim : finrank K fZ.ker = finrank K K_g_old := by
          rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
        have hpos_rng : 1 ≤ finrank K fZ.range := by
          have : AxSpan ≤ fZ.range := by rw [← hHB_eZ]; rintro _ ⟨M, hM, rfl⟩; exact ⟨⟨M, Submodule.mem_sup_right hM⟩, rfl⟩
          exact hAx_pos.trans (Submodule.finrank_mono this)
        have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) H_B
        rw [← d.hr_def g, hgr2] at hsup_eq
        rw [hker_dim] at hd
        refine ⟨by omega, Submodule.finrank_eq_zero.mp (by omega), by omega⟩
      -- Also `(B_g g).map eZ ≠ ⊥`, else `6 + 4 = 10` labels in `B₀₁ = matricesInto (span {f₀, f₁})`:
      have hBg_eZ_ne : (d.B_g g).map eZ ≠ ⊥ := by
        intro hbot
        let B01 : Submodule K (Fin 3 → K) := Submodule.span K {f₀, f₁}
        have hB01_dim2 : finrank K B01 = 2 := by
          change finrank K (Submodule.span K ({f₀, f₁} : Set (Fin 3 → K))) = 2
          rw [pair_set_eq_range_w7, finrank_span_eq_card hli_f, Fintype.card_fin]
        let alg_Vrow : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I :=
          { U := fun i => (alg.V i).transpose
            V := fun i => (alg.U i).transpose
            W := fun i => (alg.W i).transpose
            exact_formula := fun A B => by
              have htr := congrArg Matrix.transpose (alg.exact_formula B.transpose A.transpose)
              change (A.transpose * B.transpose).transpose = (∑ i : I, (trace (alg.U i * B.transpose) * trace (alg.V i * A.transpose)) • alg.W i).transpose at htr
              rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_sum] at htr
              change B * A = ∑ i : I, (trace ((alg.V i).transpose * A) * trace ((alg.U i).transpose * B)) • (alg.W i).transpose
              rw [htr]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Matrix.transpose_smul]; congr 1
              have h1 : trace (alg.U i * B.transpose) = trace ((alg.U i).transpose * B) := by
                rw [← Matrix.trace_transpose (alg.U i * B.transpose), Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
              have h2 : trace (alg.V i * A.transpose) = trace ((alg.V i).transpose * A) := by
                rw [← Matrix.trace_transpose (alg.V i * A.transpose), Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
              rw [h1, h2, mul_comm] }
        let J_B01 : Set I := I₀ ∪ I₁ ∪ d.g_set g
        have hJ_in : J_B01 ⊆ {i : I | (alg_Vrow.U i).transpose ∈ matricesInto (S := Fin 3) B01} := by
          intro i hi
          rcases hi with (hi0 | hi1) | hig
          · change alg.V i ∈ matricesInto (S := Fin 3) B01
            rw [mem_matricesInto]; intro v hv
            exact Submodule.span_mono (by simp) ((mem_matricesInto _ _).mp (hV_I₀_D0 i hi0) hv)
          · change alg.V i ∈ matricesInto (S := Fin 3) B01
            rw [mem_matricesInto]; intro v hv
            exact Submodule.span_mono (by simp) ((mem_matricesInto _ _).mp (hV_I₁_D1 i hi1) hv)
          · have hig' : ∃ _ : i ∈ Gᶜ, d.α i = d.dirs g := by change i ∈ {i | ∃ _ : i ∈ Gᶜ, d.α i = d.dirs g}; rw [← d.hg_def g]; exact hig
            obtain ⟨hiGc, hiα⟩ := hig'
            have hBi : alg.V i ∈ d.B_g g := by
              rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hiGc⟩, hiα⟩, rfl⟩
            have hBz : alg.V i *ᵥ z_star = 0 := by
              have hm : alg.V i *ᵥ z_star ∈ (d.B_g g).map eZ := ⟨alg.V i, hBi, rfl⟩
              rw [hbot, Submodule.mem_bot] at hm; exact hm
            change alg.V i ∈ matricesInto (S := Fin 3) B01
            rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
            have hexp := hvec_expand' ((alg.V i).vecMulLinear r)
            have hdotz : (alg.V i).vecMulLinear r ⬝ᵥ z_star = 0 := by
              change (r ᵥ* alg.V i) ⬝ᵥ z_star = 0
              rw [← dotProduct_mulVec_eq_vecMul_w7, hBz, dotProduct_zero]
            rw [hdotz, zero_smul, add_zero] at hexp
            rw [hexp]; exact B01.add_mem
              (B01.smul_mem _ (Submodule.subset_span (by simp)))
              (B01.smul_mem _ (Submodule.subset_span (by simp)))
        have hdisj_I_g : Disjoint (I₀ ∪ I₁) (d.g_set g) := Set.disjoint_left.mpr fun i hi1 hi2 => by
          have hiG : i ∈ G := alg.visibleTestLabels_subset G (huni ▸ hi1)
          have hi2' : ∃ _ : i ∈ Gᶜ, d.α i = d.dirs g := by change i ∈ {i | ∃ _ : i ∈ Gᶜ, d.α i = d.dirs g}; rw [← d.hg_def g]; exact hi2
          obtain ⟨hiGc, _⟩ := hi2'
          exact hiGc hiG
        have hcard10 : J_B01.ncard = 10 := by
          rw [Set.ncard_union_eq hdisj_I_g (Set.toFinite _) (Set.toFinite _), huni, hv_eq6]
          have hg4 : (d.g_set g).ncard = 4 := by rw [d.hg_size g, hgr2, hgd2]
          omega
        have hle8 := (Set.ncard_le_ncard hJ_in (Set.toFinite _)).trans
          (plane_card_le_eight_unconditional alg_Vrow hl B01 hB01_dim2)
        omega
      -- Finish Case 1 (`η = 0`, `finrank K_g g = 2`):
      -- Prove `K_g_old ⊓ D0_base = ⊥` and `K_g_old ⊓ D1_base = ⊥`, then `x'₁ ᵥ* alg.U H₁ = 0` & `x'₀ ᵥ* alg.U H₁ = 0`:
      have hKg_sub_D01 : ∀ (s_idx : Fin 2) (z_opp f_opp : Fin 3 → K)
          (D_s D_opp : Submodule K (Matrix (Fin 3) (Fin 3) K))
          (hDs_eZ : D_s ≤ eZ.ker) (hDopp_eZ : D_opp ≤ eZ.ker)
          (hDs_opp : ∀ M ∈ D_s, M *ᵥ z_opp = 0)
          (hf_opp : f_opp ⬝ᵥ z_opp = 1) (hDopp_eq : D_opp = matricesInto (S := Fin 3) (Submodule.span K {f_opp}))
          (hDs_dim : finrank K D_s = 3) (hDopp_dim : finrank K D_opp = 3)
          (hDs_disj : D_s ⊓ D_opp = ⊥)
          (τ_s : d.K_g g) (φ_s : Fin 3 → K) (c_s : K) (hc_s : c_s ≠ 0) (hφ_eq : φ_s = c_s • f_opp)
          (hinc_s : ∀ w : Fin 3 → K, vecMulVec w φ_s ∈ d.B_g g ⊔ D_s ⊔ H_B),
          K_g_old ⊓ D_s = ⊥ ∧ D_opp ≤ K_g_old ⊔ D_s := by
        intro _ z_opp f_opp D_s D_opp hDs_eZ hDopp_eZ _ hf_opp hDopp_eq hDs_dim hDopp_dim hDs_disj _ φ_s c_s hc_s hφ_eq hinc_s
        have hle : D_opp ≤ K_g_old ⊔ D_s := fun M hM => by
          have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
            ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
          rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
          have hmr : M r ∈ Submodule.span K ({f_opp} : Set (Fin 3 → K)) := by
            have h' := (mem_matricesInto _ M).mp (hDopp_eq ▸ hM) ⟨Pi.single r 1, rfl⟩
            have heq : M.vecMulLinear (Pi.single r 1) = M r := by
              ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
            rwa [heq] at h'
          obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr
          have heq_m : vecMulVec (Pi.single r (1 : K)) (M r) = vecMulVec ((k * c_s⁻¹) • Pi.single r (1 : K)) φ_s := by
            rw [← hk, hφ_eq]; ext a b; simp [vecMulVec]; field_simp [hc_s]
          rw [heq_m]
          have hm := hinc_s ((k * c_s⁻¹) • Pi.single r 1)
          rw [sup_assoc] at hm
          obtain ⟨b, hb, M2, hM2, hbm⟩ := Submodule.mem_sup.mp hm
          obtain ⟨ds, hds, h, hh, hdsh⟩ := Submodule.mem_sup.mp hM2
          have hM_mem_opp : vecMulVec (Pi.single r (1 : K)) (M r) ∈ D_opp := by
            rw [hDopp_eq, mem_matricesInto]; rintro _ ⟨q, rfl⟩
            have heq : (vecMulVec (Pi.single r (1 : K)) (M r)).vecMulLinear q = (q r) • M r := by
              ext j; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
            rw [heq]; exact Submodule.smul_mem _ _ hmr
          have hbh_ker : b + h ∈ eZ.ker := by
            rw [LinearMap.mem_ker]; change (b + h) *ᵥ z_star = 0
            have h1 : vecMulVec ((k * c_s⁻¹) • Pi.single r (1 : K)) φ_s *ᵥ z_star = 0 := by
              rw [← heq_m]; exact LinearMap.mem_ker.mp (hDopp_eZ hM_mem_opp)
            have h2 : ds *ᵥ z_star = 0 := LinearMap.mem_ker.mp (hDs_eZ hds)
            have hsum : vecMulVec ((k * c_s⁻¹) • Pi.single r (1 : K)) φ_s = (b + h) + ds := by rw [← hbm, ← hdsh]; abel
            have hmul := congrArg (fun M => M *ᵥ z_star) hsum
            rw [h1, Matrix.add_mulVec, h2, add_zero] at hmul; exact hmul.symm
          have hbh_mem : b + h ∈ K_g_old :=
            ⟨Submodule.mem_sup.mpr ⟨b, hb, h, hh, rfl⟩, hbh_ker⟩
          rw [show vecMulVec ((k * c_s⁻¹) • Pi.single r (1 : K)) φ_s = (b + h) + ds from by rw [← hbm, ← hdsh]; abel]
          exact Submodule.mem_sup.mpr ⟨b + h, hbh_mem, ds, hds, rfl⟩
        refine ⟨?_, hle⟩
        have hsup_eq_6 : finrank K ↥(K_g_old ⊔ D_s) = 6 := by
          have h6_le : 6 ≤ finrank K ↥(K_g_old ⊔ D_s) := by
            have hdisj6 : finrank K ↥(D_opp ⊔ D_s) = 6 := by
              have hs := Submodule.finrank_sup_add_finrank_inf_eq D_opp D_s
              rw [inf_comm, hDs_disj, finrank_bot, add_zero, hDopp_dim, hDs_dim] at hs; exact hs
            rw [← hdisj6]
            exact Submodule.finrank_mono (sup_le hle le_sup_right)
          have hs := Submodule.finrank_sup_add_finrank_inf_eq K_g_old D_s
          rw [hHB2_Bg_disj.2.2, hDs_dim] at hs
          omega
        have hs := Submodule.finrank_sup_add_finrank_inf_eq K_g_old D_s
        rw [hsup_eq_6, hHB2_Bg_disj.2.2, hDs_dim] at hs
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hD0_D1_disj : D0_base ⊓ D1_base = ⊥ := by
        rw [eq_bot_iff]; rintro M ⟨hM0, hM1⟩; ext r c
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM0 ⟨Pi.single r 1, rfl⟩)
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM1 ⟨Pi.single r 1, rfl⟩)
        have ha0 : a = 0 := by
          have hd := congrArg (fun v => v ⬝ᵥ z₀) (hb.trans ha.symm)
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf00, hf10, mul_one, mul_zero] at hd
          exact hd.symm
        have h0 : M.vecMulLinear (Pi.single r 1) = 0 := by rw [← ha, ha0, zero_smul]
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun h0 c
      have hτ0_r0_exp := hvec_expand' (row0 τ₀.1)
      have hτ0_z0 : row0 τ₀.1 ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact hprops.2.1 τ₀.1
      rw [hτ0_z0, hτ0_zs, zero_smul, zero_smul, zero_add, add_zero] at hτ0_r0_exp
      have hc0_ne : row0 τ₀.1 ⬝ᵥ z₁ ≠ 0 := fun hz => hτ0_r0_ne (by rw [hτ0_r0_exp, hz, zero_smul])
      have hτ1_r1_exp := hvec_expand' (row1 τ₁.1)
      have hτ1_z1 : row1 τ₁.1 ⬝ᵥ z₁ = 0 := by rw [dotProduct_comm]; exact hprops.2.2.1 τ₁.1
      rw [hτ1_z1, hτ1_zs, zero_smul, zero_smul, add_zero, add_zero] at hτ1_r1_exp
      have hc1_ne : row1 τ₁.1 ⬝ᵥ z₀ ≠ 0 := fun hz => hτ1_r1_ne (by rw [hτ1_r1_exp, hz, zero_smul])
      have hD1_to_D0 := hKg_sub_D01 0 z₁ f₁ D0_base D1_base hD0_eZ hD1_eZ
        (fun M hM => by
          ext r
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩)
          have hr : M r = c • f₀ := by
            ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using (congrFun hc j).symm
          change M r ⬝ᵥ z₁ = 0; rw [hr, smul_dotProduct, smul_eq_mul, hf01, mul_zero])
        hf11 rfl hD0_b_dim3 hD1_b_dim3 hD0_D1_disj τ₀ (row0 τ₀.1) (row0 τ₀.1 ⬝ᵥ z₁) hc0_ne hτ0_r0_exp
        (fun w => by
          have hm : vecMulVec w (row0 τ₀.1) ∈ d.B_g g ⊔ (D0_base ⊔ H_B) := hrow0_inc g τ₀ w
          rwa [← sup_assoc] at hm)
      have hD0_to_D1 := hKg_sub_D01 1 z₀ f₀ D1_base D0_base hD1_eZ hD0_eZ
        (fun M hM => by
          ext r
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩)
          have hr : M r = c • f₁ := by
            ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using (congrFun hc j).symm
          change M r ⬝ᵥ z₀ = 0; rw [hr, smul_dotProduct, smul_eq_mul, hf10, mul_zero])
        hf00 rfl hD1_b_dim3 hD0_b_dim3 (by rw [inf_comm]; exact hD0_D1_disj) τ₁ (row1 τ₁.1) (row1 τ₁.1 ⬝ᵥ z₀) hc1_ne hτ1_r1_exp
        (fun w => by
          have hm : vecMulVec w (row1 τ₁.1) ∈ d.B_g g ⊔ (D1_base ⊔ H_B) := hrow1_inc g τ₁ w
          rwa [← sup_assoc] at hm)
      -- Use `qB := (d.B_g g).mkQ` to show `K_g_old.map qB = H_B.map qB` (`finrank = 2`):
      let qB := (d.B_g g).mkQ
      have hKqB_dim2 : finrank K (K_g_old.map qB) = 2 := by
        let fB := qB.domRestrict K_g_old
        have hd := fB.finrank_range_add_finrank_ker
        have hrng : fB.range = K_g_old.map qB := by
          ext x; constructor
          · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        have hker : fB.ker.map K_g_old.subtype = d.B_g g ⊓ eZ.ker := by
          ext M; constructor
          · rintro ⟨⟨y, hy⟩, hky, rfl⟩
            exact ⟨(Submodule.Quotient.mk_eq_zero _).mp hky, hy.2⟩
          · rintro ⟨hB, hZ⟩
            exact ⟨⟨M, ⟨Submodule.mem_sup_left hB, hZ⟩⟩, (Submodule.Quotient.mk_eq_zero _).mpr hB, rfl⟩
        have hker_le1 : finrank K fB.ker ≤ 1 := by
          have hkd : finrank K fB.ker = finrank K ↥(d.B_g g ⊓ eZ.ker) := by
            rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
          rw [hkd]
          let gZ := eZ.domRestrict (d.B_g g)
          have hg_d := gZ.finrank_range_add_finrank_ker
          have hgrng : gZ.range = (d.B_g g).map eZ := by
            ext x; constructor
            · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
            · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
          have hgker : gZ.ker.map (d.B_g g).subtype = d.B_g g ⊓ eZ.ker := by
            ext M; constructor
            · rintro ⟨⟨y, hy⟩, hky, rfl⟩; exact ⟨hy, hky⟩
            · rintro ⟨hy, hky⟩; exact ⟨⟨M, hy⟩, hky, rfl⟩
          have hgkd : finrank K gZ.ker = finrank K ↥(d.B_g g ⊓ eZ.ker) := by
            rw [← hgker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
          have hposB : 1 ≤ finrank K ((d.B_g g).map eZ) :=
            Nat.pos_of_ne_zero fun h0 => hBg_eZ_ne (Submodule.finrank_eq_zero.mp h0)
          rw [hgrng, hgkd, ← d.hr_def g, hgr2] at hg_d; omega
        have hle_H : K_g_old.map qB ≤ H_B.map qB := by
          rintro _ ⟨M, hM, rfl⟩
          obtain ⟨b, hb, h, hh, rfl⟩ := Submodule.mem_sup.mp hM.1
          refine ⟨h, hh, ?_⟩
          rw [map_add, show qB b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hb, zero_add]
        have hH_le2 : finrank K (H_B.map qB) ≤ 2 := (Submodule.finrank_map_le _ _).trans hHB_le2
        have hm := Submodule.finrank_mono hle_H
        rw [hrng, hHB2_Bg_disj.2.2] at hd; omega
      -- Check `H₁, H₂` vanish on BOTH `x'₁` (via `τ₀`) and `x'₀` (via `τ₁`):
      have hWH_0_ne : trace (alg.W H₁ * (Cnorm τ₀.1).1) ≠ 0 ∧ trace (alg.W H₂ * (Cnorm τ₀.1).1) ≠ 0 := by
        have hone : ∀ (H_keep H_drop : I), H_drop ∈ ({H₁, H₂} : Set I) → H_keep ∈ ({H₁, H₂} : Set I) →
            H_keep ≠ H_drop → trace (alg.W H_keep * (Cnorm τ₀.1).1) = 0 → False := by
          intro H_keep H_drop hHd hHk hne_hd hW0
          have hrow0_drop : ∀ w : Fin 3 → K,
              vecMulVec w (row0 τ₀.1) ∈ d.B_g g ⊔ D0_base ⊔ Submodule.span K {alg.V H_drop} := fun w => by
            have hex := alg.rotate.rotate.exact_formula (Cnorm τ₀.1).1 (vecMulVec w x'₀)
            have hlhs : vecMulVec w x'₀ * (Cnorm τ₀.1).1 = vecMulVec w (row0 τ₀.1) := by
              rw [vecMulVec_mul_matrix_w7]; rfl
            rw [hlhs] at hex; rw [hex]
            refine Submodule.sum_mem _ fun i _ => ?_
            by_cases hiG : i ∈ G
            · rw [hG_split] at hiG
              rcases hiG with (hi0 | hi1) | (h1 | hi2)
              · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right (hV_I₀_D0 i hi0)))
              · obtain ⟨u, hu⟩ := hI₁_pure i hi1
                change vecMulVec x₁ u = alg.U i at hu
                change (trace (alg.W i * (Cnorm τ₀.1).1) * trace (alg.U i * vecMulVec w x'₀)) • alg.V i ∈ _
                rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7,
                  h01, zero_smul, zero_dotProduct, mul_zero, zero_smul]; exact Submodule.zero_mem _
              · rw [h1]
                by_cases heq1 : H₁ = H_keep
                · rw [heq1]; change (trace (alg.W H_keep * (Cnorm τ₀.1).1) * _) • _ ∈ _
                  rw [hW0, zero_mul, zero_smul]; exact Submodule.zero_mem _
                · have : H₁ = H_drop := by
                    rcases hHd with hd1 | hd2
                    · exact hd1.symm
                    · rcases hHk with hk1 | hk2
                      · exact absurd hk1.symm heq1
                      · exact absurd ((Set.mem_singleton_iff.mp hk2).trans (Set.mem_singleton_iff.mp hd2).symm) hne_hd
                  rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
              · rw [Set.mem_singleton_iff.mp hi2]
                by_cases heq2 : H₂ = H_keep
                · rw [heq2]; change (trace (alg.W H_keep * (Cnorm τ₀.1).1) * _) • _ ∈ _
                  rw [hW0, zero_mul, zero_smul]; exact Submodule.zero_mem _
                · have : H₂ = H_drop := by
                    rcases hHd with hd1 | hd2
                    · rcases hHk with hk1 | hk2
                      · exact absurd (hk1.trans hd1.symm) hne_hd
                      · exact absurd (Set.mem_singleton_iff.mp hk2).symm heq2
                    · exact (Set.mem_singleton_iff.mp hd2).symm
                  rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
            · by_cases hα : d.α i = d.dirs g
              · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left
                  (by rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hiG⟩, hα⟩, rfl⟩)))
              · have hsupp := d.hsupp g τ₀ ⟨i, hiG⟩ hα
                have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ₀.1)) ⟨i, hiG⟩
                rw [d.hq_eval (Cnorm τ₀.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
                obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
                have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by
                  rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
                rw [hdot1] at hsupp
                change (trace (alg.W i * (Cnorm τ₀.1).1) * _) • _ ∈ _
                rw [(mul_eq_zero.mp hsupp).resolve_left hc_nz, zero_mul, zero_smul]; exact Submodule.zero_mem _
          -- Then `D1_base ≤ (K_g_old ⊓ (B_g g ⊔ span {alg.V H_drop})) ⊔ D0_base`, so `K_g_old ≤ B_g g ⊔ span {alg.V H_drop}`!
          let K_small := K_g_old ⊓ (d.B_g g ⊔ Submodule.span K {alg.V H_drop})
          have hD1_le_small : D1_base ≤ K_small ⊔ D0_base := fun M hM => by
            have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
              ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
            rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
            have hmr : M r ∈ Submodule.span K ({f₁} : Set (Fin 3 → K)) := by
              have h' := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩
              have heq : M.vecMulLinear (Pi.single r 1) = M r := by
                ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
              rwa [heq] at h'
            obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr
            have heq_m : vecMulVec (Pi.single r (1 : K)) (M r) = vecMulVec ((k * (row0 τ₀.1 ⬝ᵥ z₁)⁻¹) • Pi.single r 1) (row0 τ₀.1) := by
              ext a b
              change (Pi.single r (1 : K) : Fin 3 → K) a * M r b = ((k * (row0 τ₀.1 ⬝ᵥ z₁)⁻¹) • (Pi.single r (1 : K) : Fin 3 → K)) a * row0 τ₀.1 b
              rw [← hk]; nth_rw 2 [hτ0_r0_exp]
              simp only [Pi.smul_apply, smul_eq_mul]
              field_simp [hc0_ne]
            rw [heq_m]
            have hm := hrow0_drop ((k * (row0 τ₀.1 ⬝ᵥ z₁)⁻¹) • Pi.single r 1)
            rw [sup_assoc] at hm
            obtain ⟨b, hb, M2, hM2, hbm⟩ := Submodule.mem_sup.mp hm
            obtain ⟨d0, hd0, h, hh, hd0h⟩ := Submodule.mem_sup.mp hM2
            have hV_sub : Submodule.span K {alg.V H_drop} ≤ H_B :=
              Submodule.span_le.mpr (by
                intro _ hx; rw [Set.mem_singleton_iff.mp hx]
                rcases hHd with rfl | h2
                · exact Submodule.subset_span (Set.mem_insert _ _)
                · rw [Set.mem_singleton_iff.mp h2]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            have hbh_ker : b + h ∈ eZ.ker := by
              rw [LinearMap.mem_ker]; change (b + h) *ᵥ z_star = 0
              have hM_mem : vecMulVec (Pi.single r (1 : K)) (M r) ∈ D1_base := by
                rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
                have heq : (vecMulVec (Pi.single r (1 : K)) (M r)).vecMulLinear q = (q r) • M r := by
                  ext j; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
                rw [heq]; exact Submodule.smul_mem _ _ hmr
              have h1 : vecMulVec ((k * (row0 τ₀.1 ⬝ᵥ z₁)⁻¹) • Pi.single r 1) (row0 τ₀.1) *ᵥ z_star = 0 := by
                rw [← heq_m]; exact LinearMap.mem_ker.mp (hD1_eZ hM_mem)
              have h2 : d0 *ᵥ z_star = 0 := LinearMap.mem_ker.mp (hD0_eZ hd0)
              have hsum : vecMulVec ((k * (row0 τ₀.1 ⬝ᵥ z₁)⁻¹) • Pi.single r 1) (row0 τ₀.1) = (b + h) + d0 := by rw [← hbm, ← hd0h]; abel
              have hmul := congrArg (fun M => M *ᵥ z_star) hsum
              rw [h1, Matrix.add_mulVec, h2, add_zero] at hmul; exact hmul.symm
            have hbh_small : b + h ∈ K_small :=
              ⟨⟨Submodule.mem_sup.mpr ⟨b, hb, h, hV_sub hh, rfl⟩, hbh_ker⟩,
               Submodule.mem_sup.mpr ⟨b, hb, h, hh, rfl⟩⟩
            rw [show vecMulVec ((k * (row0 τ₀.1 ⬝ᵥ z₁)⁻¹) • Pi.single r 1) (row0 τ₀.1) = (b + h) + d0 from by rw [← hbm, ← hd0h]; abel]
            exact Submodule.mem_sup.mpr ⟨b + h, hbh_small, d0, hd0, rfl⟩
          have hKsmall_eq3 : finrank K K_small = 3 := by
            have hdisj_sm : K_small ⊓ D0_base = ⊥ := by
              rw [eq_bot_iff]; rintro M ⟨⟨hM1, _⟩, hM0⟩
              exact (Submodule.eq_bot_iff _).mp hD1_to_D0.1 M ⟨hM1, hM0⟩
            have hs1 := Submodule.finrank_sup_add_finrank_inf_eq K_small D0_base
            rw [hdisj_sm, finrank_bot, add_zero] at hs1
            have h6 : 6 ≤ finrank K ↥(K_small ⊔ D0_base) := by
              have hd6 : finrank K ↥(D1_base ⊔ D0_base) = 6 := by
                have h := Submodule.finrank_sup_add_finrank_inf_eq D1_base D0_base
                rw [inf_comm, hD0_D1_disj, finrank_bot, add_zero, hD1_b_dim3, hD0_b_dim3] at h; exact h
              rw [← hd6]; exact Submodule.finrank_mono (sup_le hD1_le_small le_sup_right)
            have hm := Submodule.finrank_mono (show K_small ≤ K_g_old from inf_le_left)
            rw [hHB2_Bg_disj.2.2, hD0_b_dim3] at *; omega
          have hK_eq_small : K_g_old = K_small :=
            (Submodule.eq_of_le_of_finrank_eq inf_le_left (hKsmall_eq3.trans hHB2_Bg_disj.2.2.symm)).symm
          have hKqB_le1 : finrank K (K_g_old.map qB) ≤ 1 := by
            have hsub : K_g_old.map qB ≤ (Submodule.span K {alg.V H_drop}).map qB := by
              rintro _ ⟨M, hM, rfl⟩
              have hMs : M ∈ d.B_g g ⊔ Submodule.span K {alg.V H_drop} := (hK_eq_small ▸ hM).2
              obtain ⟨b, hb, h, hh, rfl⟩ := Submodule.mem_sup.mp hMs
              refine ⟨h, hh, ?_⟩; rw [map_add, show qB b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hb, zero_add]
            have hle1 : finrank K ((Submodule.span K {alg.V H_drop}).map qB) ≤ 1 :=
              (Submodule.finrank_map_le _ _).trans ((finrank_span_le_card (R := K) _).trans (by simp))
            exact (Submodule.finrank_mono hsub).trans hle1
          omega
        exact ⟨by by_contra h0; exact hone H₁ H₂ (by simp) (by simp) hHne h0,
               by by_contra h0; exact hone H₂ H₁ (by simp) (by simp) hHne.symm h0⟩
      have hWH_1_ne : trace (alg.W H₁ * (Cnorm τ₁.1).1) ≠ 0 ∧ trace (alg.W H₂ * (Cnorm τ₁.1).1) ≠ 0 := by
        have hone : ∀ (H_keep H_drop : I), H_drop ∈ ({H₁, H₂} : Set I) → H_keep ∈ ({H₁, H₂} : Set I) →
            H_keep ≠ H_drop → trace (alg.W H_keep * (Cnorm τ₁.1).1) = 0 → False := by
          intro H_keep H_drop hHd hHk hne_hd hW0
          have hrow1_drop : ∀ w : Fin 3 → K,
              vecMulVec w (row1 τ₁.1) ∈ d.B_g g ⊔ D1_base ⊔ Submodule.span K {alg.V H_drop} := fun w => by
            have hex := alg.rotate.rotate.exact_formula (Cnorm τ₁.1).1 (vecMulVec w x'₁)
            have hlhs : vecMulVec w x'₁ * (Cnorm τ₁.1).1 = vecMulVec w (row1 τ₁.1) := by
              rw [vecMulVec_mul_matrix_w7]; rfl
            rw [hlhs] at hex; rw [hex]
            refine Submodule.sum_mem _ fun i _ => ?_
            by_cases hiG : i ∈ G
            · rw [hG_split] at hiG
              rcases hiG with (hi0 | hi1) | (h1 | hi2)
              · obtain ⟨u, hu⟩ := hI₀_pure i hi0
                change vecMulVec x₀ u = alg.U i at hu
                change (trace (alg.W i * (Cnorm τ₁.1).1) * trace (alg.U i * vecMulVec w x'₁)) • alg.V i ∈ _
                rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7,
                  h10, zero_smul, zero_dotProduct, mul_zero, zero_smul]; exact Submodule.zero_mem _
              · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right (hV_I₁_D1 i hi1)))
              · rw [h1]
                by_cases heq1 : H₁ = H_keep
                · rw [heq1]; change (trace (alg.W H_keep * (Cnorm τ₁.1).1) * _) • _ ∈ _
                  rw [hW0, zero_mul, zero_smul]; exact Submodule.zero_mem _
                · have : H₁ = H_drop := by
                    rcases hHd with hd1 | hd2
                    · exact hd1.symm
                    · rcases hHk with hk1 | hk2
                      · exact absurd hk1.symm heq1
                      · exact absurd ((Set.mem_singleton_iff.mp hk2).trans (Set.mem_singleton_iff.mp hd2).symm) hne_hd
                  rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
              · rw [Set.mem_singleton_iff.mp hi2]
                by_cases heq2 : H₂ = H_keep
                · rw [heq2]; change (trace (alg.W H_keep * (Cnorm τ₁.1).1) * _) • _ ∈ _
                  rw [hW0, zero_mul, zero_smul]; exact Submodule.zero_mem _
                · have : H₂ = H_drop := by
                    rcases hHd with hd1 | hd2
                    · rcases hHk with hk1 | hk2
                      · exact absurd (hk1.trans hd1.symm) hne_hd
                      · exact absurd (Set.mem_singleton_iff.mp hk2).symm heq2
                    · exact (Set.mem_singleton_iff.mp hd2).symm
                  rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
            · by_cases hα : d.α i = d.dirs g
              · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left
                  (by rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hiG⟩, hα⟩, rfl⟩)))
              · have hsupp := d.hsupp g τ₁ ⟨i, hiG⟩ hα
                have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ₁.1)) ⟨i, hiG⟩
                rw [d.hq_eval (Cnorm τ₁.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
                obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
                have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by
                  rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
                rw [hdot1] at hsupp
                change (trace (alg.W i * (Cnorm τ₁.1).1) * _) • _ ∈ _
                rw [(mul_eq_zero.mp hsupp).resolve_left hc_nz, zero_mul, zero_smul]; exact Submodule.zero_mem _
          let K_small := K_g_old ⊓ (d.B_g g ⊔ Submodule.span K {alg.V H_drop})
          have hD0_le_small : D0_base ≤ K_small ⊔ D1_base := fun M hM => by
            have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
              ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
            rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
            have hmr : M r ∈ Submodule.span K ({f₀} : Set (Fin 3 → K)) := by
              have h' := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩
              have heq : M.vecMulLinear (Pi.single r 1) = M r := by
                ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
              rwa [heq] at h'
            obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr
            have heq_m : vecMulVec (Pi.single r (1 : K)) (M r) = vecMulVec ((k * (row1 τ₁.1 ⬝ᵥ z₀)⁻¹) • Pi.single r 1) (row1 τ₁.1) := by
              ext a b
              change (Pi.single r (1 : K) : Fin 3 → K) a * M r b = ((k * (row1 τ₁.1 ⬝ᵥ z₀)⁻¹) • (Pi.single r (1 : K) : Fin 3 → K)) a * row1 τ₁.1 b
              rw [← hk]; nth_rw 2 [hτ1_r1_exp]
              simp only [Pi.smul_apply, smul_eq_mul]
              field_simp [hc1_ne]
            rw [heq_m]
            have hm := hrow1_drop ((k * (row1 τ₁.1 ⬝ᵥ z₀)⁻¹) • Pi.single r 1)
            rw [sup_assoc] at hm
            obtain ⟨b, hb, M2, hM2, hbm⟩ := Submodule.mem_sup.mp hm
            obtain ⟨d1, hd1, h, hh, hd1h⟩ := Submodule.mem_sup.mp hM2
            have hV_sub : Submodule.span K {alg.V H_drop} ≤ H_B :=
              Submodule.span_le.mpr (by
                intro _ hx; rw [Set.mem_singleton_iff.mp hx]
                rcases hHd with rfl | h2
                · exact Submodule.subset_span (Set.mem_insert _ _)
                · rw [Set.mem_singleton_iff.mp h2]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            have hbh_ker : b + h ∈ eZ.ker := by
              rw [LinearMap.mem_ker]; change (b + h) *ᵥ z_star = 0
              have hM_mem : vecMulVec (Pi.single r (1 : K)) (M r) ∈ D0_base := by
                rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
                have heq : (vecMulVec (Pi.single r (1 : K)) (M r)).vecMulLinear q = (q r) • M r := by
                  ext j; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
                rw [heq]; exact Submodule.smul_mem _ _ hmr
              have h1 : vecMulVec ((k * (row1 τ₁.1 ⬝ᵥ z₀)⁻¹) • Pi.single r 1) (row1 τ₁.1) *ᵥ z_star = 0 := by
                rw [← heq_m]; exact LinearMap.mem_ker.mp (hD0_eZ hM_mem)
              have h2 : d1 *ᵥ z_star = 0 := LinearMap.mem_ker.mp (hD1_eZ hd1)
              have hsum : vecMulVec ((k * (row1 τ₁.1 ⬝ᵥ z₀)⁻¹) • Pi.single r 1) (row1 τ₁.1) = (b + h) + d1 := by rw [← hbm, ← hd1h]; abel
              have hmul := congrArg (fun M => M *ᵥ z_star) hsum
              rw [h1, Matrix.add_mulVec, h2, add_zero] at hmul; exact hmul.symm
            have hbh_small : b + h ∈ K_small :=
              ⟨⟨Submodule.mem_sup.mpr ⟨b, hb, h, hV_sub hh, rfl⟩, hbh_ker⟩,
               Submodule.mem_sup.mpr ⟨b, hb, h, hh, rfl⟩⟩
            rw [show vecMulVec ((k * (row1 τ₁.1 ⬝ᵥ z₀)⁻¹) • Pi.single r 1) (row1 τ₁.1) = (b + h) + d1 from by rw [← hbm, ← hd1h]; abel]
            exact Submodule.mem_sup.mpr ⟨b + h, hbh_small, d1, hd1, rfl⟩
          have hKsmall_eq3 : finrank K K_small = 3 := by
            have hdisj_sm : K_small ⊓ D1_base = ⊥ := by
              rw [eq_bot_iff]; rintro M ⟨⟨hM1, _⟩, hM0⟩
              exact (Submodule.eq_bot_iff _).mp hD0_to_D1.1 M ⟨hM1, hM0⟩
            have hs1 := Submodule.finrank_sup_add_finrank_inf_eq K_small D1_base
            rw [hdisj_sm, finrank_bot, add_zero] at hs1
            have h6 : 6 ≤ finrank K ↥(K_small ⊔ D1_base) := by
              have hd6 : finrank K ↥(D0_base ⊔ D1_base) = 6 := by
                have h := Submodule.finrank_sup_add_finrank_inf_eq D0_base D1_base
                rw [hD0_D1_disj, finrank_bot, add_zero, hD0_b_dim3, hD1_b_dim3] at h; exact h
              rw [← hd6]; exact Submodule.finrank_mono (sup_le hD0_le_small le_sup_right)
            have hm := Submodule.finrank_mono (show K_small ≤ K_g_old from inf_le_left)
            rw [hHB2_Bg_disj.2.2, hD1_b_dim3] at *; omega
          have hK_eq_small : K_g_old = K_small :=
            (Submodule.eq_of_le_of_finrank_eq inf_le_left (hKsmall_eq3.trans hHB2_Bg_disj.2.2.symm)).symm
          have hKqB_le1 : finrank K (K_g_old.map qB) ≤ 1 := by
            have hsub : K_g_old.map qB ≤ (Submodule.span K {alg.V H_drop}).map qB := by
              rintro _ ⟨M, hM, rfl⟩
              have hMs : M ∈ d.B_g g ⊔ Submodule.span K {alg.V H_drop} := (hK_eq_small ▸ hM).2
              obtain ⟨b, hb, h, hh, rfl⟩ := Submodule.mem_sup.mp hMs
              refine ⟨h, hh, ?_⟩; rw [map_add, show qB b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hb, zero_add]
            have hle1 : finrank K ((Submodule.span K {alg.V H_drop}).map qB) ≤ 1 :=
              (Submodule.finrank_map_le _ _).trans ((finrank_span_le_card (R := K) _).trans (by simp))
            exact (Submodule.finrank_mono hsub).trans hle1
          omega
        exact ⟨by by_contra h0; exact hone H₁ H₂ (by simp) (by simp) hHne h0,
               by by_contra h0; exact hone H₂ H₁ (by simp) (by simp) hHne.symm h0⟩
      -- Now evaluate `x'₁ ᵥ* Cnorm τ₀ = 0` and `x'₀ ᵥ* Cnorm τ₁ = 0` to kill `x'₁ ᵥ* alg.U H₁` & `x'₀ ᵥ* alg.U H₁`:
      have hU_H1_x1 : x'₁ ᵥ* alg.U H₁ = 0 := by
        ext q
        have hex := alg.rotate.rotate.exact_formula (Cnorm τ₀.1).1 (vecMulVec (Pi.single q 1) x'₁)
        have hlhs : vecMulVec (Pi.single q 1) x'₁ * (Cnorm τ₀.1).1 = 0 := by
          rw [vecMulVec_mul_matrix_w7, show x'₁ ᵥ* (Cnorm τ₀.1).1 = 0 from hτ0_r1]; ext a b; simp [vecMulVec]
        rw [hlhs] at hex
        let f_i : I → Matrix (Fin 3) (Fin 3) K := fun i =>
          (trace (alg.W i * (Cnorm τ₀.1).1) * trace (alg.U i * vecMulVec (Pi.single q 1) x'₁)) • alg.V i
        let d1_sum := ∑ i ∈ (Finset.univ.erase H₁).erase H₂, if i ∈ I₁ then f_i i else 0
        let bg_sum := ∑ i ∈ (Finset.univ.erase H₁).erase H₂, if (i ∉ G ∧ d.α i = d.dirs g) then f_i i else 0
        let bh_sum := f_i H₁ + f_i H₂
        have hd1_mem : d1_sum ∈ D1_base := Submodule.sum_mem _ fun i _ => by
          by_cases hi1 : i ∈ I₁
          · rw [if_pos hi1]; exact Submodule.smul_mem _ _ (hV_I₁_D1 i hi1)
          · rw [if_neg hi1]; exact Submodule.zero_mem _
        have hbg_mem : bg_sum ∈ d.B_g g := Submodule.sum_mem _ fun i _ => by
          by_cases hin : i ∉ G ∧ d.α i = d.dirs g
          · rw [if_pos hin]; exact Submodule.smul_mem _ _ (by rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hin.1⟩, hin.2⟩, rfl⟩)
          · rw [if_neg hin]; exact Submodule.zero_mem _
        have hbh_mem : bh_sum ∈ H_B := H_B.add_mem
          (H_B.smul_mem _ (Submodule.subset_span (by simp)))
          (H_B.smul_mem _ (Submodule.subset_span (by simp)))
        have heq_sum : (0 : Matrix (Fin 3) (Fin 3) K) = d1_sum + (bg_sum + bh_sum) := by
          rw [hex]; change (∑ i : I, f_i i) = d1_sum + (bg_sum + bh_sum)
          rw [← Finset.add_sum_erase Finset.univ f_i (Finset.mem_univ H₁),
            ← Finset.add_sum_erase (Finset.univ.erase H₁) f_i (Finset.mem_erase.mpr ⟨hHne.symm, Finset.mem_univ H₂⟩)]
          have hsplit_rest : (∑ x ∈ (Finset.univ.erase H₁).erase H₂, f_i x) = d1_sum + bg_sum := by
            dsimp [d1_sum, bg_sum]; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi2 : i ≠ H₂ := (Finset.mem_erase.mp hi).1
            have hi1 : i ≠ H₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            by_cases hiG : i ∈ G
            · rw [if_neg (show ¬ (i ∉ G ∧ d.α i = d.dirs g) from fun h' => h'.1 hiG), add_zero]
              rw [hG_split] at hiG
              rcases hiG with (hi0 | hi1_mem) | (rfl | hi2_mem)
              · obtain ⟨u, hu⟩ := hI₀_pure i hi0
                change vecMulVec x₀ u = alg.U i at hu
                have h0t : trace (alg.U i * vecMulVec (Pi.single q 1) x'₁) = 0 := by
                  rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7,
                    h10, zero_smul, zero_dotProduct]
                have hin1 : i ∉ I₁ := fun h => Set.disjoint_left.mp hdisj hi0 h
                simp [f_i, h0t, hin1]
              · rw [if_pos hi1_mem]
              · exact False.elim (hi1 rfl)
              · exact False.elim (hi2 (Set.mem_singleton_iff.mp hi2_mem))
            · have hin1 : i ∉ I₁ := fun h => hiG (alg.visibleTestLabels_subset G (huni ▸ Or.inr h))
              rw [if_neg hin1, zero_add]
              by_cases hα : d.α i = d.dirs g
              · simp [hiG, hα]
              · have hsupp := d.hsupp g τ₀ ⟨i, hiG⟩ hα
                have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ₀.1)) ⟨i, hiG⟩
                rw [d.hq_eval (Cnorm τ₀.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
                obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
                have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by
                  rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
                rw [hdot1] at hsupp
                have hW0 := (mul_eq_zero.mp hsupp).resolve_left hc_nz
                simp [f_i, hW0, show ¬ (i ∉ G ∧ d.α i = d.dirs g) from fun h => hα h.2]
          rw [hsplit_rest]; dsimp [bh_sum]; abel
        have hker_bh : bg_sum + bh_sum ∈ K_g_old ⊓ D1_base := by
          have heq_neg : bg_sum + bh_sum = -d1_sum := eq_neg_of_add_eq_zero_right heq_sum.symm
          refine ⟨⟨Submodule.mem_sup.mpr ⟨bg_sum, hbg_mem, bh_sum, hbh_mem, rfl⟩, ?_⟩,
            heq_neg ▸ D1_base.neg_mem hd1_mem⟩
          rw [heq_neg]; exact eZ.ker.neg_mem (hD1_eZ hd1_mem)
        rw [hD0_to_D1.1, Submodule.mem_bot] at hker_bh
        have hbh0 : bh_sum = 0 := by
          have hmem : bh_sum ∈ d.B_g g ⊓ H_B := ⟨by
            have hbh_neg : bh_sum = -bg_sum := eq_neg_of_add_eq_zero_right hker_bh
            rw [hbh_neg]; exact (d.B_g g).neg_mem hbg_mem, hbh_mem⟩
          rwa [hHB2_Bg_disj.2.1, Submodule.mem_bot] at hmem
        have hV_li : LinearIndependent K ![alg.V H₁, alg.V H₂] := by
          by_contra hdep
          have hsp1 : finrank K H_B ≤ 1 := by
            rw [linearIndependent_fin2, not_and_or] at hdep
            push Not at hdep
            rcases hdep with hz | ⟨a, ha⟩
            · have hz' : alg.V H₂ = 0 := hz
              have : H_B = Submodule.span K {alg.V H₁} := by
                refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (by simp))
                rintro M (rfl | h2)
                · exact Submodule.subset_span rfl
                · rw [Set.mem_singleton_iff.mp h2, hz']; exact Submodule.zero_mem _
              rw [this]; exact (finrank_span_le_card (R := K) _).trans (by simp)
            · have ha' : a • alg.V H₂ = alg.V H₁ := ha
              have : H_B = Submodule.span K {alg.V H₂} := by
                refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
                · rintro M (rfl | h2)
                  · rw [← ha']; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                  · rw [Set.mem_singleton_iff.mp h2]; exact Submodule.subset_span rfl
                · rintro M hM; rw [Set.mem_singleton_iff.mp hM]; exact Submodule.subset_span (by simp)
              rw [this]; exact (finrank_span_le_card (R := K) _).trans (by simp)
          omega
        have hc0 := Fintype.linearIndependent_iff.mp hV_li
          ![trace (alg.W H₁ * (Cnorm τ₀.1).1) * trace (alg.U H₁ * vecMulVec (Pi.single q 1) x'₁),
            trace (alg.W H₂ * (Cnorm τ₀.1).1) * trace (alg.U H₂ * vecMulVec (Pi.single q 1) x'₁)]
          (by simpa [Fin.sum_univ_two, bh_sum, f_i] using hbh0)
        have htr0 := (mul_eq_zero.mp (hc0 0)).resolve_left hWH_0_ne.1
        rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7] at htr0
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using htr0
      have hU_H1_x0 : x'₀ ᵥ* alg.U H₁ = 0 := by
        ext q
        have hex := alg.rotate.rotate.exact_formula (Cnorm τ₁.1).1 (vecMulVec (Pi.single q 1) x'₀)
        have hlhs : vecMulVec (Pi.single q 1) x'₀ * (Cnorm τ₁.1).1 = 0 := by
          rw [vecMulVec_mul_matrix_w7, show x'₀ ᵥ* (Cnorm τ₁.1).1 = 0 from hτ1_r0]; ext a b; simp [vecMulVec]
        rw [hlhs] at hex
        let f_i : I → Matrix (Fin 3) (Fin 3) K := fun i =>
          (trace (alg.W i * (Cnorm τ₁.1).1) * trace (alg.U i * vecMulVec (Pi.single q 1) x'₀)) • alg.V i
        let d0_sum := ∑ i ∈ (Finset.univ.erase H₁).erase H₂, if i ∈ I₀ then f_i i else 0
        let bg_sum := ∑ i ∈ (Finset.univ.erase H₁).erase H₂, if (i ∉ G ∧ d.α i = d.dirs g) then f_i i else 0
        let bh_sum := f_i H₁ + f_i H₂
        have hd0_mem : d0_sum ∈ D0_base := Submodule.sum_mem _ fun i _ => by
          by_cases hi0 : i ∈ I₀
          · rw [if_pos hi0]; exact Submodule.smul_mem _ _ (hV_I₀_D0 i hi0)
          · rw [if_neg hi0]; exact Submodule.zero_mem _
        have hbg_mem : bg_sum ∈ d.B_g g := Submodule.sum_mem _ fun i _ => by
          by_cases hin : i ∉ G ∧ d.α i = d.dirs g
          · rw [if_pos hin]; exact Submodule.smul_mem _ _ (by rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hin.1⟩, hin.2⟩, rfl⟩)
          · rw [if_neg hin]; exact Submodule.zero_mem _
        have hbh_mem : bh_sum ∈ H_B := H_B.add_mem
          (H_B.smul_mem _ (Submodule.subset_span (by simp)))
          (H_B.smul_mem _ (Submodule.subset_span (by simp)))
        have heq_sum : (0 : Matrix (Fin 3) (Fin 3) K) = d0_sum + (bg_sum + bh_sum) := by
          rw [hex]; change (∑ i : I, f_i i) = d0_sum + (bg_sum + bh_sum)
          rw [← Finset.add_sum_erase Finset.univ f_i (Finset.mem_univ H₁),
            ← Finset.add_sum_erase (Finset.univ.erase H₁) f_i (Finset.mem_erase.mpr ⟨hHne.symm, Finset.mem_univ H₂⟩)]
          have hsplit_rest : (∑ x ∈ (Finset.univ.erase H₁).erase H₂, f_i x) = d0_sum + bg_sum := by
            dsimp [d0_sum, bg_sum]; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi2 : i ≠ H₂ := (Finset.mem_erase.mp hi).1
            have hi1 : i ≠ H₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            by_cases hiG : i ∈ G
            · rw [if_neg (show ¬ (i ∉ G ∧ d.α i = d.dirs g) from fun h' => h'.1 hiG), add_zero]
              rw [hG_split] at hiG
              rcases hiG with (hi0_mem | hi1_mem) | (rfl | hi2_mem)
              · rw [if_pos hi0_mem]
              · obtain ⟨u, hu⟩ := hI₁_pure i hi1_mem
                change vecMulVec x₁ u = alg.U i at hu
                have h0t : trace (alg.U i * vecMulVec (Pi.single q 1) x'₀) = 0 := by
                  rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7,
                    h01, zero_smul, zero_dotProduct]
                have hin0 : i ∉ I₀ := fun h => Set.disjoint_left.mp hdisj h hi1_mem
                simp [f_i, h0t, hin0]
              · exact False.elim (hi1 rfl)
              · exact False.elim (hi2 (Set.mem_singleton_iff.mp hi2_mem))
            · have hin0 : i ∉ I₀ := fun h => hiG (alg.visibleTestLabels_subset G (huni ▸ Or.inl h))
              rw [if_neg hin0, zero_add]
              by_cases hα : d.α i = d.dirs g
              · simp [hiG, hα]
              · have hsupp := d.hsupp g τ₁ ⟨i, hiG⟩ hα
                have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ₁.1)) ⟨i, hiG⟩
                rw [d.hq_eval (Cnorm τ₁.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
                obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
                have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by
                  rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
                rw [hdot1] at hsupp
                have hW0 := (mul_eq_zero.mp hsupp).resolve_left hc_nz
                simp [f_i, hW0, show ¬ (i ∉ G ∧ d.α i = d.dirs g) from fun h => hα h.2]
          rw [hsplit_rest]; dsimp [bh_sum]; abel
        have hker_bh : bg_sum + bh_sum ∈ K_g_old ⊓ D0_base := by
          have heq_neg : bg_sum + bh_sum = -d0_sum := eq_neg_of_add_eq_zero_right heq_sum.symm
          refine ⟨⟨Submodule.mem_sup.mpr ⟨bg_sum, hbg_mem, bh_sum, hbh_mem, rfl⟩, ?_⟩,
            heq_neg ▸ D0_base.neg_mem hd0_mem⟩
          rw [heq_neg]; exact eZ.ker.neg_mem (hD0_eZ hd0_mem)
        rw [hD1_to_D0.1, Submodule.mem_bot] at hker_bh
        have hbh0 : bh_sum = 0 := by
          have hmem : bh_sum ∈ d.B_g g ⊓ H_B := ⟨by
            have hbh_neg : bh_sum = -bg_sum := eq_neg_of_add_eq_zero_right hker_bh
            rw [hbh_neg]; exact (d.B_g g).neg_mem hbg_mem, hbh_mem⟩
          rwa [hHB2_Bg_disj.2.1, Submodule.mem_bot] at hmem
        have hV_li : LinearIndependent K ![alg.V H₁, alg.V H₂] := by
          by_contra hdep
          have hsp1 : finrank K H_B ≤ 1 := by
            rw [linearIndependent_fin2, not_and_or] at hdep
            push Not at hdep
            rcases hdep with hz | ⟨a, ha⟩
            · have hz' : alg.V H₂ = 0 := hz
              have : H_B = Submodule.span K {alg.V H₁} := by
                refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (by simp))
                rintro M (rfl | h2)
                · exact Submodule.subset_span rfl
                · rw [Set.mem_singleton_iff.mp h2, hz']; exact Submodule.zero_mem _
              rw [this]; exact (finrank_span_le_card (R := K) _).trans (by simp)
            · have ha' : a • alg.V H₂ = alg.V H₁ := ha
              have : H_B = Submodule.span K {alg.V H₂} := by
                refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
                · rintro M (rfl | h2)
                  · rw [← ha']; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                  · rw [Set.mem_singleton_iff.mp h2]; exact Submodule.subset_span rfl
                · rintro M hM; rw [Set.mem_singleton_iff.mp hM]; exact Submodule.subset_span (by simp)
              rw [this]; exact (finrank_span_le_card (R := K) _).trans (by simp)
          omega
        have hc0 := Fintype.linearIndependent_iff.mp hV_li
          ![trace (alg.W H₁ * (Cnorm τ₁.1).1) * trace (alg.U H₁ * vecMulVec (Pi.single q 1) x'₀),
            trace (alg.W H₂ * (Cnorm τ₁.1).1) * trace (alg.U H₂ * vecMulVec (Pi.single q 1) x'₀)]
          (by simpa [Fin.sum_univ_two, bh_sum, f_i] using hbh0)
        have htr0 := (mul_eq_zero.mp (hc0 0)).resolve_left hWH_1_ne.1
        rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7] at htr0
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using htr0
      have hUH1 := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11
        (alg.U H₁) (hGF H₁ hH1_G)
      rw [hU_H1_x0, hU_H1_x1] at hUH1
      have hU0 : alg.U H₁ = 0 := by rw [hUH1]; ext a b; simp [vecMulVec]
      exact U_ne_zero_at_twenty_one alg hl H₁ hU0
  -- Finish Case 1 (`hact_props`): pick `g₁ ≠ g₂` with `LinearIndependent K ![η τ₁, η τ₂]`:
  have hact_pair : ∀ g : d.G_idx, d.K_g g ≠ ⊥ → d.r g = 2 ∧ finrank K (d.K_g g) = 1 := fun g hg =>
    ⟨(hη_r2_and_d2_excl g).1 hg, by
      have hpos := Nat.pos_of_ne_zero fun h0 => hg (Submodule.finrank_eq_zero.mp h0)
      have hle := hd_le1 g; omega⟩
  have hex_g1 : ∃ (g₁ : d.G_idx) (τ₁ : d.K_g g₁), η τ₁.1 ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := hη_surj x₀ hx₀F
    by_contra! hall0
    apply hx₀_ne; rw [← hs₀, ← d.hproj_sum s₀, map_sum]
    exact Finset.sum_eq_zero fun g _ => hall0 g (d.proj g s₀)
  obtain ⟨g₁, τ₁, hη1_ne⟩ := hex_g1
  have hex_g2 : ∃ (g₂ : d.G_idx) (τ₂ : d.K_g g₂), η τ₂.1 ∉ Submodule.span K {η τ₁.1} := by
    obtain ⟨s₁, hs₁⟩ := hη_surj x₁ hx₁F
    by_contra! hall_in
    have hx1_in : x₁ ∈ Submodule.span K ({η τ₁.1} : Set (Fin 3 → K)) := by
      rw [← hs₁, ← d.hproj_sum s₁, map_sum]
      exact Submodule.sum_mem _ fun g _ => hall_in g (d.proj g s₁)
    have hx0_in : x₀ ∈ Submodule.span K ({η τ₁.1} : Set (Fin 3 → K)) := by
      obtain ⟨s₀, hs₀⟩ := hη_surj x₀ hx₀F
      rw [← hs₀, ← d.hproj_sum s₀, map_sum]
      exact Submodule.sum_mem _ fun g _ => hall_in g (d.proj g s₀)
    have hFle1 : finrank K F ≤ 1 := by
      rw [hF_span]
      exact (Submodule.finrank_mono (Submodule.span_le.mpr (by rintro v (rfl | hv); exact hx0_in; rw [Set.mem_singleton_iff.mp hv]; exact hx1_in))).trans
        ((finrank_span_le_card (R := K) _).trans (by simp))
    omega
  obtain ⟨g₂, τ₂, hη2_notin⟩ := hex_g2
  have hg1_ne : d.K_g g₁ ≠ ⊥ := fun hb => hη1_ne (by
    have hm : τ₁.1 ∈ (⊥ : Submodule K d.S) := hb ▸ τ₁.2
    rw [Submodule.mem_bot] at hm; rw [hm, map_zero])
  have hg2_ne : d.K_g g₂ ≠ ⊥ := fun hb => hη2_notin (by
    have hm : τ₂.1 ∈ (⊥ : Submodule K d.S) := hb ▸ τ₂.2
    rw [Submodule.mem_bot] at hm; rw [hm, map_zero]; exact Submodule.zero_mem _)
  have h2B_g1 : 2 ≤ finrank K ((d.B_g g₁).map eZ) := (hη_r2_and_d2_excl g₁).2.1 τ₁ hη1_ne
  have h2B_g2 : 2 ≤ finrank K ((d.B_g g₂).map eZ) := (hη_r2_and_d2_excl g₂).2.1 τ₂
    (fun hz => hη2_notin (hz ▸ Submodule.zero_mem _))
  have hBg1_dim2 : finrank K ((d.B_g g₁).map eZ) = 2 := le_antisymm
    ((Submodule.finrank_map_le _ _).trans (by rw [← d.hr_def g₁]; exact (hact_pair g₁ hg1_ne).1.le)) h2B_g1
  have hBg2_dim2 : finrank K ((d.B_g g₂).map eZ) = 2 := le_antisymm
    ((Submodule.finrank_map_le _ _).trans (by rw [← d.hr_def g₂]; exact (hact_pair g₂ hg2_ne).1.le)) h2B_g2
  have horth1_dim1 : finrank K (coordinateOrthogonal ((d.B_g g₁).map eZ)) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hBg1_dim2]
  have horth2_dim1 : finrank K (coordinateOrthogonal ((d.B_g g₂).map eZ)) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hBg2_dim2]
  obtain ⟨ρ₁, hρ1_mem, hρ1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := coordinateOrthogonal ((d.B_g g₁).map eZ))
    (fun hb => by rw [hb, finrank_bot] at horth1_dim1; omega)
  obtain ⟨ρ₂, hρ2_mem, hρ2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := coordinateOrthogonal ((d.B_g g₂).map eZ))
    (fun hb => by rw [hb, finrank_bot] at horth2_dim1; omega)
  let L : Submodule K (Fin 3 → K) := Submodule.span K {ρ₁, ρ₂}
  have hL2 : finrank K L ≤ 2 := by
    have h := finrank_span_le_card (R := K) ({ρ₁, ρ₂} : Set (Fin 3 → K))
    rw [← Set.ncard_eq_toFinset_card'] at h
    exact h.trans ((Set.ncard_insert_le _ _).trans (by simp))
  have hρ1_β : ρ₁ ⬝ᵥ β ≠ 0 := fun hz => by
    have h3 := hactive_group_r2_and_d1_when_eta g₁ ⟨τ₁, hη1_ne⟩
    have hmem_orth : ρ₁ ∈ coordinateOrthogonal ((d.B_g g₁).map eZ ⊔ AxSpan) := by
      intro v hv; obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      change (u + w) ⬝ᵥ ρ₁ = 0
      rw [add_dotProduct, show u ⬝ᵥ ρ₁ = 0 from hρ1_mem u hu, zero_add]
      rw [hAx_eq] at hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, hz, mul_zero]
    have hpos : 1 ≤ finrank K (coordinateOrthogonal ((d.B_g g₁).map eZ ⊔ AxSpan)) := by
      exact Nat.pos_of_ne_zero fun h0 => hρ1_ne (by
        have := Submodule.finrank_eq_zero.mp h0; rw [this, Submodule.mem_bot] at hmem_orth; exact hmem_orth)
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, h3] at hpos; omega
  have hLβ : ∃ h ∈ L, h ⬝ᵥ β = 1 :=
    ⟨(ρ₁ ⬝ᵥ β)⁻¹ • ρ₁, L.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)), by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hρ1_β]⟩
  have h_all_orth_L : ∀ y₀ ∈ coordinateOrthogonal L, alg.U H₁ *ᵥ y₀ = 0 ∧ alg.U H₂ *ᵥ y₀ = 0 := by
    let H_A : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {alg.U H₁, alg.U H₂}
    have hHA_le2 : finrank K H_A ≤ 2 := by
      have h := finrank_span_le_card (R := K) ({alg.U H₁, alg.U H₂} : Set (Matrix (Fin 3) (Fin 3) K))
      rw [← Set.ncard_eq_toFinset_card'] at h
      exact h.trans ((Set.ncard_insert_le _ _).trans (by simp))
    have hm1 : vecMulVec (η τ₁.1) ρ₁ ∈ H_A := by
      have hsl := haxis_slice g₁ τ₁ ρ₁ (fun b hb => hρ1_mem (eZ b) ⟨b, hb, rfl⟩)
      rw [hsl]; exact H_A.add_mem (H_A.smul_mem _ (Submodule.subset_span (by simp))) (H_A.smul_mem _ (Submodule.subset_span (by simp)))
    have hm2 : vecMulVec (η τ₂.1) ρ₂ ∈ H_A := by
      have hsl := haxis_slice g₂ τ₂ ρ₂ (fun b hb => hρ2_mem (eZ b) ⟨b, hb, rfl⟩)
      rw [hsl]; exact H_A.add_mem (H_A.smul_mem _ (Submodule.subset_span (by simp))) (H_A.smul_mem _ (Submodule.subset_span (by simp)))
    have hli_m : LinearIndependent K ![vecMulVec (η τ₁.1) ρ₁, vecMulVec (η τ₂.1) ρ₂] := by
      rw [linearIndependent_fin2]; refine ⟨fun hz => by
        change vecMulVec (η τ₂.1) ρ₂ = 0 at hz
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (show η τ₂.1 ≠ 0 from fun h => hη2_notin (by rw [h]; exact Submodule.zero_mem _))
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hρ2_ne
        exact mul_ne_zero hi hj (congrFun (congrFun hz i) j), fun a ha => ?_⟩
      change a • vecMulVec (η τ₂.1) ρ₂ = vecMulVec (η τ₁.1) ρ₁ at ha
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hρ1_ne
      have hv : ∀ i, a * (η τ₂.1 i * ρ₂ j) = η τ₁.1 i * ρ₁ j := fun i => by
        have := congrFun (congrFun ha i) j; simpa [vecMulVec] using this
      have ha_ne : a ≠ 0 := fun ha0 => by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη1_ne
        have h0 := hv i₀; rw [ha0, zero_mul] at h0; exact mul_ne_zero hi₀ hj h0.symm
      have hρ2j_ne : ρ₂ j ≠ 0 := fun h0 => by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη1_ne
        have h1 := hv i₀; rw [h0, mul_zero, mul_zero] at h1; exact mul_ne_zero hi₀ hj h1.symm
      have hc_eq : ((a * ρ₂ j)⁻¹ * ρ₁ j) • η τ₁.1 = η τ₂.1 := by
        ext i; change ((a * ρ₂ j)⁻¹ * ρ₁ j) * η τ₁.1 i = η τ₂.1 i
        have h1 := hv i
        calc ((a * ρ₂ j)⁻¹ * ρ₁ j) * η τ₁.1 i = (a * ρ₂ j)⁻¹ * (η τ₁.1 i * ρ₁ j) := by ring
          _ = (a * ρ₂ j)⁻¹ * (a * (η τ₂.1 i * ρ₂ j)) := by rw [← h1]
          _ = η τ₂.1 i := by field_simp [ha_ne, hρ2j_ne]
      exact hη2_notin (hc_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hHA_eq : Submodule.span K {vecMulVec (η τ₁.1) ρ₁, vecMulVec (η τ₂.1) ρ₂} = H_A := by
      have hle : Submodule.span K {vecMulVec (η τ₁.1) ρ₁, vecMulVec (η τ₂.1) ρ₂} ≤ H_A :=
        Submodule.span_le.mpr (by rintro M (rfl | h2); exact hm1; rw [Set.mem_singleton_iff.mp h2]; exact hm2)
      have hdm := Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [pair_set_eq_range_w7, finrank_span_eq_card hli_m, Fintype.card_fin] at hdm ⊢; omega)
    intro y₀ hy₀
    have hkill_M : ∀ M ∈ H_A, M *ᵥ y₀ = 0 := fun M hM => by
      rw [← hHA_eq] at hM
      induction hM using Submodule.span_induction with
      | mem _ h =>
        rcases h with rfl | h2
        · rw [mulVec_vecMulVec_w7, show ρ₁ ⬝ᵥ y₀ = 0 from hy₀ ρ₁ (Submodule.subset_span (Set.mem_insert _ _)), zero_smul]
        · rw [Set.mem_singleton_iff.mp h2, mulVec_vecMulVec_w7, show ρ₂ ⬝ᵥ y₀ = 0 from hy₀ ρ₂ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), zero_smul]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [Matrix.add_mulVec, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [Matrix.smul_mulVec, ih, smul_zero]
    exact ⟨hkill_M _ (Submodule.subset_span (by simp)), hkill_M _ (Submodule.subset_span (by simp))⟩
  have hkill_other : ∀ g_ext : {g : d.G_idx // d.K_g g ≠ ⊥}, d.dirs g_ext.1 ∉ L →
      ∀ s_idx : Fin 2, finrank K (↥(⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ g_ext.1),
        ((d.K_g g').map (if s_idx = 0 then row0 else row1) : Submodule K (Fin 3 → K)))) ≤ 1 := by
    intro g_ext hg_notL s_idx
    let evalG : PUnit.{1} → (coordinateOrthogonal L) →ₗ[K] K := fun _ =>
      { toFun := fun y => d.dirs g_ext.1 ⬝ᵥ y.1
        map_add' := fun a b => dotProduct_add _ _ _
        map_smul' := fun c a => dotProduct_smul c _ _ }
    obtain ⟨y₀_sub, _, hy₀_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
      (⊤ : Submodule K (coordinateOrthogonal L)) evalG fun _ => by
        have hnot_sub : ¬ Submodule.span K ({d.dirs g_ext.1} : Set (Fin 3 → K)) ≤ L := fun hle =>
          hg_notL (hle (Submodule.subset_span rfl))
        have hnot_orth : ¬ coordinateOrthogonal L ≤ coordinateOrthogonal (Submodule.span K {d.dirs g_ext.1}) := fun hle => by
          apply hnot_sub
          have h1 := coordinateOrthogonal_involutive L
          have h2 := coordinateOrthogonal_involutive (Submodule.span K {d.dirs g_ext.1})
          rw [← h1, ← h2]
          exact fun v hv w hw => hv w (hle hw)
        by_contra! hall0
        apply hnot_orth
        intro y₀ hy₀_L w hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hz : d.dirs g_ext.1 ⬝ᵥ y₀ = 0 := Classical.not_not.mp fun hne => hne (hall0 ⟨y₀, hy₀_L⟩ Submodule.mem_top)
        change (c • d.dirs g_ext.1) ⬝ᵥ y₀ = 0
        rw [smul_dotProduct, smul_eq_mul, hz, mul_zero]
    let y₀ := y₀_sub.1
    have hy₀_dir : d.dirs g_ext.1 ⬝ᵥ y₀ ≠ 0 := hy₀_nz PUnit.unit
    have hy₀_H := h_all_orth_L y₀ y₀_sub.2
    let row_s := if s_idx = 0 then row0 else row1
    let z_s := if s_idx = 0 then z₀ else z₁
    let f_s := if s_idx = 0 then f₀ else f₁
    have hLg_single : ∀ (g' : d.G_idx), g' ≠ g_ext.1 → ∀ (τ : d.K_g g'),
        d.L_g g_ext.1 (row_s τ.1) ∈ Submodule.span K {d.L_g g_ext.1 f_s} := by
      intro g' hg' τ
      have hslice : vecMulVec y₀ (row_s τ.1) ∈ d.B_g g' ⊔ matricesInto (S := Fin 3) (Submodule.span K {f_s}) := by
        fin_cases s_idx
        · refine ext_row_slice_inclusion_w7 d g' τ (Cnorm τ.1) (hprops.1 τ.1) x'₀ (Submodule.span K {y₀})
            (matricesInto (S := Fin 3) (Submodule.span K {f₀})) ?_ y₀ (Submodule.subset_span rfl)
          intro i hiG w hw
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [hG_split] at hiG
          rcases hiG with (hi0 | hi1) | (rfl | hi2)
          · exact Or.inr (hV_I₀_D0 i hi0)
          · obtain ⟨u, hu⟩ := hI₁_pure i hi1
            change vecMulVec x₁ u = alg.U i at hu
            exact Or.inl (by rw [← hu, vecMul_vecMulVec_w7, h01, zero_smul, zero_dotProduct])
          · exact Or.inl (by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_smul, hy₀_H.1, smul_zero, dotProduct_zero])
          · rw [Set.mem_singleton_iff.mp hi2]
            exact Or.inl (by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_smul, hy₀_H.2, smul_zero, dotProduct_zero])
        · refine ext_row_slice_inclusion_w7 d g' τ (Cnorm τ.1) (hprops.1 τ.1) x'₁ (Submodule.span K {y₀})
            (matricesInto (S := Fin 3) (Submodule.span K {f₁})) ?_ y₀ (Submodule.subset_span rfl)
          intro i hiG w hw
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [hG_split] at hiG
          rcases hiG with (hi0 | hi1) | (rfl | hi2)
          · obtain ⟨u, hu⟩ := hI₀_pure i hi0
            change vecMulVec x₀ u = alg.U i at hu
            exact Or.inl (by rw [← hu, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct])
          · exact Or.inr (hV_I₁_D1 i hi1)
          · exact Or.inl (by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_smul, hy₀_H.1, smul_zero, dotProduct_zero])
          · rw [Set.mem_singleton_iff.mp hi2]
            exact Or.inl (by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_smul, hy₀_H.2, smul_zero, dotProduct_zero])
      obtain ⟨b, hb, M_d, hMd, hbm⟩ := Submodule.mem_sup.mp hslice
      have hP := congrArg (d.P_g g_ext.1) hbm
      rw [map_add, d.hPg_orth g_ext.1 g' hg'.symm b hb, zero_add, d.hPg_factor g_ext.1 y₀ (row_s τ.1)] at hP
      have hMd_span : d.P_g g_ext.1 M_d ∈ Submodule.span K {d.L_g g_ext.1 f_s} := by
        have hM_rows : M_d = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M_d r) := by
          ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
        rw [hM_rows, map_sum]; refine Submodule.sum_mem _ fun r _ => ?_
        have hmr : M_d r ∈ Submodule.span K ({f_s} : Set (Fin 3 → K)) := by
          have h' := (mem_matricesInto _ M_d).mp hMd ⟨Pi.single r 1, rfl⟩
          have heq : M_d.vecMulLinear (Pi.single r 1) = M_d r := by
            ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
          rwa [heq] at h'
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr
        rw [show M_d r = k • f_s from hk.symm]
        have hsc : vecMulVec (Pi.single r (1 : K)) (k • f_s) = vecMulVec (k • Pi.single r 1) f_s := by
          ext a b; simp [vecMulVec]; ring
        rw [hsc, d.hPg_factor]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hL_in : (d.dirs g_ext.1 ⬝ᵥ y₀) • d.L_g g_ext.1 (row_s τ.1) ∈ Submodule.span K {d.L_g g_ext.1 f_s} := by
        rw [← hP]; exact hMd_span
      simpa [hy₀_dir] using (Submodule.span K {d.L_g g_ext.1 f_s}).smul_mem (d.dirs g_ext.1 ⬝ᵥ y₀)⁻¹ hL_in
    have hfz : f_s ⬝ᵥ z_s = 1 := by fin_cases s_idx <;> simp [f_s, z_s, hf00, hf11]
    let U_other := ⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ g_ext.1), (d.K_g g').map row_s
    have hU_ann : U_other ≤ coordinateHyperplane z_s := by
      refine iSup_le fun g' => iSup_le fun _ => ?_
      rintro _ ⟨τ, _, rfl⟩; fin_cases s_idx <;> [exact hprops.2.1 τ; exact hprops.2.2.1 τ]
    have hU_comap : U_other ≤ (Submodule.span K {d.L_g g_ext.1 f_s}).comap (d.L_g g_ext.1) := by
      refine iSup_le fun g' => iSup_le fun hg' => ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact hLg_single g' (Finset.mem_filter.mp hg').2 ⟨τ, hτ⟩
    let M_full := U_other ⊔ Submodule.span K {f_s}
    have hM_comap : M_full ≤ (Submodule.span K {d.L_g g_ext.1 f_s}).comap (d.L_g g_ext.1) :=
      sup_le hU_comap (Submodule.span_le.mpr (by rintro _ hv; rw [Set.mem_singleton_iff.mp hv]; exact Submodule.subset_span rfl))
    have hM_le2 : finrank K M_full ≤ 2 := by
      let φ := (d.L_g g_ext.1).domRestrict M_full
      have hd := φ.finrank_range_add_finrank_ker
      have hrng_le : φ.range ≤ Submodule.span K {d.L_g g_ext.1 f_s} := by
        rintro _ ⟨⟨v, hv⟩, rfl⟩; exact hM_comap hv
      have hrng_le1 : finrank K φ.range ≤ 1 := by
        have h := finrank_span_le_card (R := K) ({d.L_g g_ext.1 f_s} : Set _)
        rw [← Set.ncard_eq_toFinset_card'] at h
        exact (Submodule.finrank_mono hrng_le).trans (h.trans (by rw [Set.ncard_singleton]))
      have hker_le1 : finrank K φ.ker ≤ 1 := by
        have hker_sub : φ.ker.map M_full.subtype ≤ (d.L_g g_ext.1).ker := by
          rintro _ ⟨y, hkv, rfl⟩; exact hkv
        have hk_dim : finrank K φ.ker ≤ finrank K (d.L_g g_ext.1).ker := by
          have h1 := (Submodule.equivMapOfInjective M_full.subtype (Submodule.injective_subtype _) φ.ker).finrank_eq
          exact h1 ▸ Submodule.finrank_mono hker_sub
        have hL_d := (d.L_g g_ext.1).finrank_range_add_finrank_ker
        have hrng2 : finrank K (d.L_g g_ext.1).range = 2 := by
          rw [LinearMap.range_eq_top.mpr (d.hLg_surj g_ext.1), finrank_top, ← d.hr_def g_ext.1]
          exact (hact_pair g_ext.1 g_ext.2).1
        rw [hrng2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hL_d; omega
      omega
    have hU_disj : U_other ⊓ Submodule.span K {f_s} = ⊥ := by
      rw [eq_bot_iff]; rintro v ⟨hv1, hv2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv2
      have hd : (c • f_s) ⬝ᵥ z_s = 0 := by rw [dotProduct_comm]; exact hU_ann hv1
      rw [smul_dotProduct, smul_eq_mul, hfz, mul_one] at hd; rw [hd, zero_smul]
      exact Submodule.zero_mem _
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq U_other (Submodule.span K {f_s})
    have hf_ne : f_s ≠ 0 := fun hz => by rw [hz, zero_dotProduct] at hfz; exact one_ne_zero hfz.symm
    have hM_le2' : finrank K ↥(U_other ⊔ Submodule.span K {f_s}) ≤ 2 := hM_le2
    rw [hU_disj, finrank_bot, add_zero, finrank_span_singleton hf_ne] at hsup_eq
    change finrank K U_other ≤ 1; omega
  have h_b_ax : ∀ g : d.G_idx, d.K_g g ≠ ⊥ → (∀ τ : d.K_g g, η τ.1 = 0) →
      ∃ b ∈ d.B_g g, b *ᵥ z_star = β := fun g hg hη0 => by
    obtain ⟨τ₀, hτ0_mem, hτ0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
    have hnz0 : (row0 τ₀ ≠ 0 ∧ row0 τ₀ ⬝ᵥ z_star = 0) ∨ (row1 τ₀ ≠ 0 ∧ row1 τ₀ ⬝ᵥ z_star = 0) := by
      have hpair_ne : row0 τ₀ ≠ 0 ∨ row1 τ₀ ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hτ0_ne (hprops.2.2.2 (Prod.ext (hboth.1.trans (map_zero row0).symm) (hboth.2.trans (map_zero row1).symm)))
      have hzs0 : row0 τ₀ ⬝ᵥ z_star = 0 ∧ row1 τ₀ ⬝ᵥ z_star = 0 := by
        have hc := Fintype.linearIndependent_iff.mp hli_x ![row0 τ₀ ⬝ᵥ z_star, row1 τ₀ ⬝ᵥ z_star]
          (by simpa [η, Fin.sum_univ_two] using hη0 ⟨τ₀, hτ0_mem⟩)
        exact ⟨hc 0, hc 1⟩
      rcases hpair_ne with r0 | r1
      · exact Or.inl ⟨r0, hzs0.1⟩
      · exact Or.inr ⟨r1, hzs0.2⟩
    have h3le := hanti_dim3 g ⟨τ₀, hτ0_mem⟩ hnz0
    have hgr2 : d.r g = 2 := (hact_pair g hg).1
    have heZ_eq1 : finrank K ((d.B_g g ⊔ H_B).map eZ) = 1 := by
      let fZ := eZ.domRestrict (d.B_g g ⊔ H_B)
      have hd := fZ.finrank_range_add_finrank_ker
      have hrng : fZ.range = (d.B_g g ⊔ H_B).map eZ := by
        ext x; constructor
        · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      have hker : fZ.ker.map (d.B_g g ⊔ H_B).subtype = (d.B_g g ⊔ H_B) ⊓ eZ.ker := by
        ext M; constructor
        · rintro ⟨⟨y, hy⟩, hky, rfl⟩; exact ⟨hy, hky⟩
        · rintro ⟨hy, hky⟩; exact ⟨⟨M, hy⟩, hky, rfl⟩
      have hker_dim : finrank K fZ.ker = finrank K ↥((d.B_g g ⊔ H_B) ⊓ eZ.ker) := by
        rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
      have hpos_rng : 1 ≤ finrank K fZ.range := by
        have : AxSpan ≤ fZ.range := by rw [← hHB_eZ]; rintro _ ⟨M, hM, rfl⟩; exact ⟨⟨M, Submodule.mem_sup_right hM⟩, rfl⟩
        exact hAx_pos.trans (Submodule.finrank_mono this)
      have hsum_le := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) H_B
      have hBg2 : finrank K (d.B_g g) = 2 := by rw [← d.hr_def g]; exact hgr2
      rw [hBg2] at hsum_le
      rw [hrng] at hpos_rng; rw [hrng, hker_dim] at hd; omega
    have hBg_le_Ax : (d.B_g g).map eZ ≤ AxSpan := by
      have hsub : AxSpan ≤ (d.B_g g ⊔ H_B).map eZ := by
        rw [← hHB_eZ]; exact Submodule.map_mono le_sup_right
      have heq := Submodule.eq_of_le_of_finrank_eq hsub (hAx1.trans heZ_eq1.symm)
      exact (Submodule.map_mono (le_sup_left : d.B_g g ≤ d.B_g g ⊔ H_B)).trans heq.symm.le
    have hBg_ne_bot : (d.B_g g).map eZ ≠ ⊥ := fun hbot => by
      let B01 : Submodule K (Fin 3 → K) := Submodule.span K {f₀, f₁}
      have hB01_dim2 : finrank K B01 = 2 := by
        change finrank K (Submodule.span K ({f₀, f₁} : Set (Fin 3 → K))) = 2
        rw [pair_set_eq_range_w7, finrank_span_eq_card hli_f, Fintype.card_fin]
      let alg_Vrow : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I :=
        { U := fun i => (alg.V i).transpose
          V := fun i => (alg.U i).transpose
          W := fun i => (alg.W i).transpose
          exact_formula := fun A B => by
            have htr := congrArg Matrix.transpose (alg.exact_formula B.transpose A.transpose)
            change (A.transpose * B.transpose).transpose = (∑ i : I, (trace (alg.U i * B.transpose) * trace (alg.V i * A.transpose)) • alg.W i).transpose at htr
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_sum] at htr
            change B * A = ∑ i : I, (trace ((alg.V i).transpose * A) * trace ((alg.U i).transpose * B)) • (alg.W i).transpose
            rw [htr]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.transpose_smul]; congr 1
            have h1 : trace (alg.U i * B.transpose) = trace ((alg.U i).transpose * B) := by
              rw [← Matrix.trace_transpose (alg.U i * B.transpose), Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
            have h2 : trace (alg.V i * A.transpose) = trace ((alg.V i).transpose * A) := by
              rw [← Matrix.trace_transpose (alg.V i * A.transpose), Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
            rw [h1, h2, mul_comm] }
      let J_B01 : Set I := I₀ ∪ I₁ ∪ d.g_set g
      have hJ_in : J_B01 ⊆ {i : I | (alg_Vrow.U i).transpose ∈ matricesInto (S := Fin 3) B01} := by
        intro i hi
        rcases hi with (hi0 | hi1) | hig
        · change alg.V i ∈ matricesInto (S := Fin 3) B01
          rw [mem_matricesInto]; intro v hv
          exact Submodule.span_mono (by simp) ((mem_matricesInto _ _).mp (hV_I₀_D0 i hi0) hv)
        · change alg.V i ∈ matricesInto (S := Fin 3) B01
          rw [mem_matricesInto]; intro v hv
          exact Submodule.span_mono (by simp) ((mem_matricesInto _ _).mp (hV_I₁_D1 i hi1) hv)
        · have hig' : ∃ _ : i ∈ Gᶜ, d.α i = d.dirs g := by change i ∈ {i | ∃ _ : i ∈ Gᶜ, d.α i = d.dirs g}; rw [← d.hg_def g]; exact hig
          obtain ⟨hiGc, hiα⟩ := hig'
          have hBi : alg.V i ∈ d.B_g g := by
            rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hiGc⟩, hiα⟩, rfl⟩
          have hBz : alg.V i *ᵥ z_star = 0 := (Submodule.mem_bot K).mp (hbot ▸ ⟨alg.V i, hBi, rfl⟩)
          change alg.V i ∈ matricesInto (S := Fin 3) B01
          rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
          have hexp := hvec_expand' ((alg.V i).vecMulLinear r)
          have hdotz : (alg.V i).vecMulLinear r ⬝ᵥ z_star = 0 := by
            change (r ᵥ* alg.V i) ⬝ᵥ z_star = 0
            rw [← dotProduct_mulVec_eq_vecMul_w7, hBz, dotProduct_zero]
          rw [hdotz, zero_smul, add_zero] at hexp
          rw [hexp]; exact B01.add_mem
            (B01.smul_mem _ (Submodule.subset_span (by simp)))
            (B01.smul_mem _ (Submodule.subset_span (by simp)))
      have hdisj_I_g : Disjoint (I₀ ∪ I₁) (d.g_set g) := Set.disjoint_left.mpr fun i hi1 hi2 => by
        have hiG : i ∈ G := alg.visibleTestLabels_subset G (huni ▸ hi1)
        have hi2' : ∃ _ : i ∈ Gᶜ, d.α i = d.dirs g := by change i ∈ {i | ∃ _ : i ∈ Gᶜ, d.α i = d.dirs g}; rw [← d.hg_def g]; exact hi2
        obtain ⟨hiGc, _⟩ := hi2'
        exact hiGc hiG
      have hcard9 : J_B01.ncard = 9 := by
        rw [Set.ncard_union_eq hdisj_I_g (Set.toFinite _) (Set.toFinite _), huni, hv_eq6]
        have hg3 : (d.g_set g).ncard = 3 := by rw [d.hg_size g, hgr2, (hact_pair g hg).2]
        omega
      have hle8 := (Set.ncard_le_ncard hJ_in (Set.toFinite _)).trans
        (plane_card_le_eight_unconditional alg_Vrow hl B01 hB01_dim2)
      omega
    obtain ⟨_, ⟨b, hb, rfl⟩, hbz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBg_ne_bot
    have hmem : b *ᵥ z_star ∈ Submodule.span K ({β} : Set (Fin 3 → K)) := hAx_eq ▸ hBg_le_Ax ⟨b, hb, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc_ne : c ≠ 0 := fun hc0 => hbz_ne (by change eZ b = 0; change b *ᵥ z_star = 0; rw [← hc, hc0, zero_smul])
    exact ⟨c⁻¹ • b, (d.B_g g).smul_mem _ hb, by change (c⁻¹ • b) *ᵥ z_star = β; rw [Matrix.smul_mulVec, ← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
  refine ⟨hact_pair, ⟨L, g₁, g₂, hL2, fun g _ ⟨τ, hητ⟩ => (hη_r2_and_d2_excl g).2.1 τ hητ,
    fun _ => ⟨β, hβ_ne, hAx_eq, hLβ, fun g hg hη0 => h_b_ax g hg hη0⟩,
    fun h2 => by omega, fun g hg hgL s_idx => hkill_other ⟨g, hg⟩ hgL s_idx⟩⟩

set_option maxHeartbeats 2000000 in
private lemma p6_ext_case2_axspan2
    {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K] [UpstreamW64Capacities K I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv6_le : (alg.visibleTestLabels G).ncard ≤ 6)
    (x₀ f₀ x₁ f₁ x'₀ x'₁ z₀ z₁ f_star z_star : Fin 3 → K)
    (I₀ I₁ : Set I) (H₁ H₂ : I)
    (hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G)
    (d : EightPlaneRegularExtData alg F G)
    (hx₀_ne : x₀ ≠ 0)
    (hli_x : LinearIndependent K ![x₀, x₁])
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (hli_f : LinearIndependent K ![f₀, f₁])
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hz₀_ne : z₀ ≠ 0) (hz₁_ne : z₁ ≠ 0)
    (hf0z : f₀ ⬝ᵥ z_star = 0) (hf1z : f₁ ⬝ᵥ z_star = 0)
    (hfs0 : f_star ⬝ᵥ z₀ = 0) (hfs1 : f_star ⬝ᵥ z₁ = 0) (hfsz : f_star ⬝ᵥ z_star = 1)
    (hv_eq6 : (alg.visibleTestLabels G).ncard = 6)
    (hdisj : Disjoint I₀ I₁)
    (huni : I₀ ∪ I₁ = alg.visibleTestLabels G)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁)
    (hHne : H₁ ≠ H₂)
    (hH_eq : G \ alg.visibleTestLabels G = {H₁, H₂})
    (hH1_G : H₁ ∈ G) (hH2_G : H₂ ∈ G)
    (hH1_nvis : H₁ ∉ alg.visibleTestLabels G) (hH2_nvis : H₂ ∉ alg.visibleTestLabels G)
    (hG_split : G = I₀ ∪ I₁ ∪ {H₁, H₂})
    (hvis_kill : ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0) :
    let D0_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₀})
    let D1_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₁})
    let H_B : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {alg.V H₁, alg.V H₂}
    let D0_hat := D0_base ⊔ H_B
    let D1_hat := D1_base ⊔ H_B
    let Cnorm := extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub
    let ePair := extNormPairEquiv d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hz₀_ne hz₁_ne
      h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
    let row0 : d.S →ₗ[K] (Fin 3 → K) :=
      { toFun := fun s => x'₀ ᵥ* (Cnorm s).1
        map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
        map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
    let row1 : d.S →ₗ[K] (Fin 3 → K) :=
      { toFun := fun s => x'₁ ᵥ* (Cnorm s).1
        map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
        map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
    let eZ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
      { toFun := fun M => M *ᵥ z_star
        map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ z_star
        map_smul' := fun c M => Matrix.smul_mulVec c M z_star }
    let β₁ : Fin 3 → K := alg.V H₁ *ᵥ z_star
    let β₂ : Fin 3 → K := alg.V H₂ *ᵥ z_star
    let AxSpan : Submodule K (Fin 3 → K) := Submodule.span K {β₁, β₂}
    let η : d.S →ₗ[K] (Fin 3 → K) :=
      { toFun := fun s => (row0 s ⬝ᵥ z_star) • x₀ + (row1 s ⬝ᵥ z_star) • x₁
        map_add' := fun s₁ s₂ => by simp only [map_add, add_dotProduct, add_smul]; abel
        map_smul' := fun c s => by simp only [map_smul, smul_dotProduct, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
    (hHB_le2 : finrank K H_B ≤ 2) →
    (hD0_b_dim3 : finrank K D0_base = 3) →
    (hD1_b_dim3 : finrank K D1_base = 3) →
    (hV_I₀_D0 : ∀ i ∈ I₀, alg.V i ∈ D0_base) →
    (hV_I₁_D1 : ∀ i ∈ I₁, alg.V i ∈ D1_base) →
    (hprops : (∀ s : d.S, d.qMap_cod (Cnorm s) = s) ∧
      (∀ s : d.S, (x'₀ ᵥ* (Cnorm s).1) ∈ coordinateHyperplane z₀) ∧
      (∀ s : d.S, (x'₁ ᵥ* (Cnorm s).1) ∈ coordinateHyperplane z₁) ∧
      Function.Injective (fun s : d.S => (x'₀ ᵥ* (Cnorm s).1, x'₁ ᵥ* (Cnorm s).1))) →
    (hrow0_inc : ∀ g : d.G_idx, ∀ y : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row0 y.1) ∈ d.B_g g ⊔ D0_hat) →
    (hrow1_inc : ∀ g : d.G_idx, ∀ y : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row1 y.1) ∈ d.B_g g ⊔ D1_hat) →
    (hrow0_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row0) ≤ 1) →
    (hrow1_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row1) ≤ 1) →
    (hd_le2 : ∀ g : d.G_idx, finrank K (d.K_g g) ≤ 2) →
    (hr_le2 : ∀ g : d.G_idx, d.r g ≤ 2) →
    (hD0_eZ : D0_base ≤ eZ.ker) →
    (hD1_eZ : D1_base ≤ eZ.ker) →
    (hHB_eZ : H_B.map eZ = AxSpan) →
    (hAx_pos : 1 ≤ finrank K AxSpan) →
    (hCnorm_z : ∀ s : d.S, (Cnorm s).1 *ᵥ z_star = η s) →
    (hη_surj : ∀ x ∈ F, ∃ s : d.S, η s = x) →
    (haxis_slice : ∀ (g : d.G_idx) (τ : d.K_g g) (ρ : Fin 3 → K),
      (∀ b ∈ d.B_g g, (b *ᵥ z_star) ⬝ᵥ ρ = 0) →
      vecMulVec (η τ.1) ρ =
        (((alg.V H₁ *ᵥ z_star) ⬝ᵥ ρ) * trace (alg.W H₁ * (Cnorm τ.1).1)) • alg.U H₁ +
        (((alg.V H₂ *ᵥ z_star) ⬝ᵥ ρ) * trace (alg.W H₂ * (Cnorm τ.1).1)) • alg.U H₂) →
    (hvec_expand' : ∀ (v : Fin 3 → K),
      v = (v ⬝ᵥ z₀) • f₀ + (v ⬝ᵥ z₁) • f₁ + (v ⬝ᵥ z_star) • f_star) →
    (hanti_dim3 : ∀ (g : d.G_idx) (τ : d.K_g g),
      ((row0 τ.1 ≠ 0 ∧ row0 τ.1 ⬝ᵥ z_star = 0) ∨ (row1 τ.1 ≠ 0 ∧ row1 τ.1 ⬝ᵥ z_star = 0)) →
      3 ≤ finrank K ↥((d.B_g g ⊔ H_B) ⊓ eZ.ker)) →
    (hactive_group_r2_and_d1_when_eta :
      ∀ g : d.G_idx, (∃ τ : d.K_g g, η τ.1 ≠ 0) → finrank K ↥((d.B_g g).map eZ ⊔ AxSpan) = 3) →
    (hAx2 : finrank K AxSpan = 2) →
    (∀ g : d.G_idx, d.K_g g ≠ ⊥ → d.r g = 2 ∧ finrank K (d.K_g g) = 1) ∧
    (∃ (L : Submodule K (Fin 3 → K)) (g₁ g₂ : d.G_idx),
      finrank K L ≤ 2 ∧
      (∀ g : d.G_idx, d.K_g g ≠ ⊥ → (∃ τ : d.K_g g, η τ.1 ≠ 0) → 2 ≤ finrank K ((d.B_g g).map eZ)) ∧
      (finrank K AxSpan = 1 →
        (∃ β : Fin 3 → K, β ≠ 0 ∧ AxSpan = Submodule.span K {β} ∧
          (∃ h ∈ L, h ⬝ᵥ β = 1) ∧
          (∀ g : d.G_idx, d.K_g g ≠ ⊥ → (∀ τ : d.K_g g, η τ.1 = 0) →
            ∃ b ∈ d.B_g g, b *ᵥ z_star = β))) ∧
      (finrank K AxSpan = 2 →
        ∀ g : d.G_idx, d.K_g g ≠ ⊥ → 2 ≤ finrank K ((d.B_g g).map eZ)) ∧
      (∀ g : d.G_idx, d.K_g g ≠ ⊥ → d.dirs g ∉ L →
        (∀ s_idx : Fin 2, finrank K (↥(⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ g),
          ((d.K_g g').map (if s_idx = 0 then row0 else row1) : Submodule K (Fin 3 → K)))) ≤ 1))) := by
  intro D0_base D1_base H_B D0_hat D1_hat Cnorm ePair row0 row1 eZ β₁ β₂ AxSpan η
    hHB_le2 hD0_b_dim3 hD1_b_dim3 hV_I₀_D0 hV_I₁_D1 hprops
    hrow0_inc hrow1_inc hrow0_le1 hrow1_le1 hd_le2 hr_le2
    hD0_eZ hD1_eZ hHB_eZ hAx_pos hCnorm_z hη_surj haxis_slice hvec_expand' hanti_dim3
    hactive_group_r2_and_d1_when_eta hAx2
  have hli_β : LinearIndependent K ![β₁, β₂] := by
    rw [linearIndependent_fin2]; refine ⟨fun hz => ?_, fun a ha => ?_⟩
    · have hz' : β₂ = 0 := hz
      have hsp : AxSpan = Submodule.span K {β₁} := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (by simp))
        rintro v (rfl | h2)
        · exact Submodule.subset_span rfl
        · rw [Set.mem_singleton_iff.mp h2, hz']; exact Submodule.zero_mem _
      have h1 : finrank K AxSpan ≤ 1 := by
        rw [hsp]; have h := finrank_span_le_card (R := K) ({β₁} : Set (Fin 3 → K))
        rw [← Set.ncard_eq_toFinset_card'] at h; exact h.trans (by rw [Set.ncard_singleton])
      omega
    · have hsp : AxSpan = Submodule.span K {β₂} := by
        have ha' : a • β₂ = β₁ := ha
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro v (rfl | h2)
          · rw [← ha']; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · rw [Set.mem_singleton_iff.mp h2]; exact Submodule.subset_span rfl
        · rintro v hv; rw [Set.mem_singleton_iff.mp hv]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have h1 : finrank K AxSpan ≤ 1 := by
        rw [hsp]; have h := finrank_span_le_card (R := K) ({β₂} : Set (Fin 3 → K))
        rw [← Set.ncard_eq_toFinset_card'] at h; exact h.trans (by rw [Set.ncard_singleton])
      omega
  have hnz_zstar : ∀ (g : d.G_idx) (τ : d.K_g g),
      (row0 τ.1 ≠ 0 → row0 τ.1 ⬝ᵥ z_star ≠ 0) ∧ (row1 τ.1 ≠ 0 → row1 τ.1 ⬝ᵥ z_star ≠ 0) := by
    intro g τ
    have hcheck : ∀ h : ((row0 τ.1 ≠ 0 ∧ row0 τ.1 ⬝ᵥ z_star = 0) ∨ (row1 τ.1 ≠ 0 ∧ row1 τ.1 ⬝ᵥ z_star = 0)), False := fun h => by
      have h3 := hanti_dim3 g τ h
      let fZ := eZ.domRestrict (d.B_g g ⊔ H_B)
      have hd := fZ.finrank_range_add_finrank_ker
      have hsub : AxSpan ≤ fZ.range := by
        rw [← hHB_eZ]; rintro _ ⟨M, hM, rfl⟩; exact ⟨⟨M, Submodule.mem_sup_right hM⟩, rfl⟩
      have hr2 : 2 ≤ finrank K fZ.range := hAx2 ▸ Submodule.finrank_mono hsub
      have hker : fZ.ker.map (d.B_g g ⊔ H_B).subtype = (d.B_g g ⊔ H_B) ⊓ eZ.ker := by
        ext M; constructor
        · rintro ⟨⟨y, hy⟩, hky, rfl⟩; exact ⟨hy, hky⟩
        · rintro ⟨hy, hky⟩; exact ⟨⟨M, hy⟩, hky, rfl⟩
      have hker_dim : finrank K fZ.ker = finrank K ↥((d.B_g g ⊔ H_B) ⊓ eZ.ker) := by
        rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
      have hsum_le := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) H_B
      have hB2 : d.r g ≤ 2 := hr_le2 g
      rw [d.hr_def g] at hB2
      rw [hker_dim] at hd; omega
    exact ⟨fun hne hz => hcheck (Or.inl ⟨hne, hz⟩), fun hne hz => hcheck (Or.inr ⟨hne, hz⟩)⟩
  -- Helper `e_p z_opp p` for any `s_idx : Fin 2` (`0` or `1`):
  have h_row_r2_and_disj : ∀ (s_idx : Fin 2),
      (∀ g : d.G_idx, (d.K_g g).map (if s_idx = 0 then row0 else row1) ≠ ⊥ →
        d.r g = 2 ∧ d.B_g g ⊓ ((if s_idx = 0 then D0_base else D1_base) ⊔ H_B) = ⊥) := by
    intro s_idx
    let row_s := if s_idx = 0 then row0 else row1
    let z_s := if s_idx = 0 then z₀ else z₁
    let z_opp := if s_idx = 0 then z₁ else z₀
    let f_s := if s_idx = 0 then f₀ else f₁
    let f_opp := if s_idx = 0 then f₁ else f₀
    let D_s := if s_idx = 0 then D0_base else D1_base
    have hfs_zs : f_s ⬝ᵥ z_s = 1 := by fin_cases s_idx <;> simp [f_s, z_s, hf00, hf11]
    have hfopp_zopp : f_opp ⬝ᵥ z_opp = 1 := by fin_cases s_idx <;> simp [f_opp, z_opp, hf00, hf11]
    have hfs_zopp : f_s ⬝ᵥ z_opp = 0 := by fin_cases s_idx <;> simp [f_s, z_opp, hf01, hf10]
    have hfopp_zs : f_opp ⬝ᵥ z_s = 0 := by fin_cases s_idx <;> simp [f_opp, z_s, hf01, hf10]
    have hfs_zstar : f_s ⬝ᵥ z_star = 0 := by fin_cases s_idx <;> simp [f_s, hf0z, hf1z]
    have hfopp_zstar : f_opp ⬝ᵥ z_star = 0 := by fin_cases s_idx <;> simp [f_opp, hf0z, hf1z]
    have hDs_eZ : D_s ≤ eZ.ker := by fin_cases s_idx <;> simp [D_s, hD0_eZ, hD1_eZ]
    have hDs_dim : finrank K D_s = 3 := by fin_cases s_idx <;> simp [D_s, hD0_b_dim3, hD1_b_dim3]
    have hDs_HB_disj : D_s ⊓ H_B = ⊥ := by
      rw [eq_bot_iff]; rintro M ⟨hMD, hMH⟩
      have hMz : M *ᵥ z_star = 0 := LinearMap.mem_ker.mp (hDs_eZ hMD)
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hMH
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hMz
      have hc := Fintype.linearIndependent_iff.mp hli_β ![a, b] (by simpa [Fin.sum_univ_two, β₁, β₂] using hMz)
      rw [show a = 0 from hc 0, show b = 0 from hc 1, zero_smul, zero_smul, add_zero]
      exact Submodule.zero_mem _
    have hDs_HB_dim5 : finrank K ↥(D_s ⊔ H_B) = 5 := by
      have hHB2 : finrank K H_B = 2 := by
        let fZ := eZ.domRestrict H_B
        have hd := fZ.finrank_range_add_finrank_ker
        have hrng : fZ.range = AxSpan := by
          rw [← hHB_eZ]; ext x; constructor
          · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        rw [hrng, hAx2] at hd; omega
      have hs := Submodule.finrank_sup_add_finrank_inf_eq D_s H_B
      rw [hDs_HB_disj, finrank_bot, add_zero, hDs_dim, hHB2] at hs; exact hs
    have hDs_opp0 : ∀ M ∈ D_s, M *ᵥ z_opp = 0 := fun M hM => by
      ext r
      have hM' : M ∈ matricesInto (S := Fin 3) (Submodule.span K {f_s}) := by
        fin_cases s_idx <;> exact hM
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM' ⟨Pi.single r 1, rfl⟩)
      have hrow : M r = c • f_s := by
        ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using (congrFun hc j).symm
      change M r ⬝ᵥ z_opp = 0; rw [hrow, smul_dotProduct, smul_eq_mul, hfs_zopp, mul_zero]
    let eP : K → Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) := fun p =>
      { toFun := fun M => M *ᵥ (z_opp - p • z_star)
        map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ _
        map_smul' := fun c M => Matrix.smul_mulVec c M _ }
    have hroot_props : ∀ (g : d.G_idx) (τ : d.K_g g), row_s τ.1 ≠ 0 →
        ∃ p : K, (row_s τ.1 ⬝ᵥ z_star)⁻¹ • row_s τ.1 = f_star + p • f_opp ∧
          (∀ w : Fin 3 → K, vecMulVec w (f_star + p • f_opp) ∈ d.B_g g ⊔ D_s ⊔ H_B) ∧
          finrank K (H_B.map (eP p)) ≤ 1 ∧
          3 ≤ finrank K ↥((d.B_g g ⊔ H_B) ⊓ (eP p).ker) := by
      intro g τ hne
      have hzstar_ne : row_s τ.1 ⬝ᵥ z_star ≠ 0 := by
        fin_cases s_idx
        · exact (hnz_zstar g τ).1 hne
        · exact (hnz_zstar g τ).2 hne
      have hzs_0 : row_s τ.1 ⬝ᵥ z_s = 0 := by
        fin_cases s_idx <;> [rw [dotProduct_comm]; rw [dotProduct_comm]]
        · exact hprops.2.1 τ.1
        · exact hprops.2.2.1 τ.1
      let φ_n : Fin 3 → K := (row_s τ.1 ⬝ᵥ z_star)⁻¹ • row_s τ.1
      have hφ_zs : φ_n ⬝ᵥ z_s = 0 := by simp [φ_n, smul_dotProduct, hzs_0]
      have hφ_zstar : φ_n ⬝ᵥ z_star = 1 := by simp [φ_n, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hzstar_ne]
      have hexp_n : φ_n = f_star + (φ_n ⬝ᵥ z_opp) • f_opp := by
        have he := hvec_expand' φ_n
        fin_cases s_idx
        · rw [show φ_n ⬝ᵥ z₀ = 0 from hφ_zs, hφ_zstar, zero_smul, one_smul, zero_add] at he
          rw [add_comm] at he; exact he
        · rw [show φ_n ⬝ᵥ z₁ = 0 from hφ_zs, hφ_zstar, zero_smul, one_smul, add_zero] at he
          change φ_n = (φ_n ⬝ᵥ z₀) • f₀ + f_star at he
          rw [add_comm] at he; exact he
      let p : K := φ_n ⬝ᵥ z_opp
      have hinc_n : ∀ w : Fin 3 → K, vecMulVec w (f_star + p • f_opp) ∈ d.B_g g ⊔ D_s ⊔ H_B := fun w => by
        rw [← hexp_n]
        have hsc : vecMulVec w φ_n = vecMulVec ((row_s τ.1 ⬝ᵥ z_star)⁻¹ • w) (row_s τ.1) := by
          ext a b; simp [φ_n, vecMulVec]; ring
        rw [hsc]
        fin_cases s_idx
        · have hm := hrow0_inc g τ ((row_s τ.1 ⬝ᵥ z_star)⁻¹ • w)
          dsimp only [row_s] at hm ⊢
          simpa [D_s, D0_hat, ← sup_assoc] using hm
        · have hm := hrow1_inc g τ ((row_s τ.1 ⬝ᵥ z_star)⁻¹ • w)
          dsimp only [row_s] at hm ⊢
          simpa [D_s, D1_hat, ← sup_assoc] using hm
      have hker_3 : 3 ≤ finrank K ↥((d.B_g g ⊔ H_B) ⊓ (eP p).ker) := by
        let KerP := (d.B_g g ⊔ H_B) ⊓ (eP p).ker
        have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ KerP.map eZ := fun w _ => by
          have hm := hinc_n w; rw [sup_assoc] at hm
          obtain ⟨b, hb, M2, hM2, hbm⟩ := Submodule.mem_sup.mp hm
          obtain ⟨ds, hds, h, hh, hdsh⟩ := Submodule.mem_sup.mp hM2
          have hbh_ker : b + h ∈ (eP p).ker := by
            rw [LinearMap.mem_ker]; change (b + h) *ᵥ (z_opp - p • z_star) = 0
            have hfp : (f_star + p • f_opp) ⬝ᵥ (z_opp - p • z_star) = 0 := by
              simp only [add_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
                hfs_zopp, hfs_zstar, hfopp_zopp, hfopp_zstar, show f_star ⬝ᵥ z_opp = 0 from by
                  fin_cases s_idx <;> [exact hfs1; exact hfs0], hfsz]
              ring
            have hwf : vecMulVec w (f_star + p • f_opp) *ᵥ (z_opp - p • z_star) = 0 := by
              rw [mulVec_vecMulVec_w7, hfp, zero_smul]
            have hds_p : ds *ᵥ (z_opp - p • z_star) = 0 := by
              rw [Matrix.mulVec_sub, hDs_opp0 ds hds, Matrix.mulVec_smul,
                show ds *ᵥ z_star = 0 from LinearMap.mem_ker.mp (hDs_eZ hds), smul_zero, sub_zero]
            have hsum : vecMulVec w (f_star + p • f_opp) = (b + h) + ds := by rw [← hbm, ← hdsh]; abel
            have hmul := congrArg (fun M => M *ᵥ (z_opp - p • z_star)) hsum
            rw [hwf, Matrix.add_mulVec, hds_p, add_zero] at hmul; exact hmul.symm
          have hbh_mem : b + h ∈ KerP := ⟨Submodule.mem_sup.mpr ⟨b, hb, h, hh, rfl⟩, hbh_ker⟩
          refine ⟨b + h, hbh_mem, ?_⟩
          change (b + h) *ᵥ z_star = w
          have hwf : vecMulVec w (f_star + p • f_opp) *ᵥ z_star = w := by
            rw [mulVec_vecMulVec_w7, add_dotProduct, smul_dotProduct, smul_eq_mul, hfsz, hfopp_zstar, mul_zero, add_zero, one_smul]
          have hdsz : ds *ᵥ z_star = 0 := LinearMap.mem_ker.mp (hDs_eZ hds)
          have hsum : vecMulVec w (f_star + p • f_opp) = (b + h) + ds := by rw [← hbm, ← hdsh]; abel
          have hmul := congrArg (fun M => M *ᵥ z_star) hsum
          rw [hwf, Matrix.add_mulVec, hdsz, add_zero] at hmul; exact hmul.symm
        have hdim_top := Submodule.finrank_mono htop_le
        rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_top
        exact hdim_top.trans (Submodule.finrank_map_le eZ KerP)
      have hHB_p_le1 : finrank K (H_B.map (eP p)) ≤ 1 := by
        let fP := (eP p).domRestrict (d.B_g g ⊔ H_B)
        have hd := fP.finrank_range_add_finrank_ker
        have hrng : fP.range = (d.B_g g ⊔ H_B).map (eP p) := by
          ext x; constructor
          · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        have hker : fP.ker.map (d.B_g g ⊔ H_B).subtype = (d.B_g g ⊔ H_B) ⊓ (eP p).ker := by
          ext M; constructor
          · rintro ⟨⟨y, hy⟩, hky, rfl⟩; exact ⟨hy, hky⟩
          · rintro ⟨hy, hky⟩; exact ⟨⟨M, hy⟩, hky, rfl⟩
        have hker_dim : finrank K fP.ker = finrank K ↥((d.B_g g ⊔ H_B) ⊓ (eP p).ker) := by
          rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
        have hsum_le := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) H_B
        have hB2 : d.r g ≤ 2 := hr_le2 g
        rw [d.hr_def g] at hB2
        have hle1 : finrank K ((d.B_g g ⊔ H_B).map (eP p)) ≤ 1 := by rw [hrng, hker_dim] at hd; omega
        exact (Submodule.finrank_mono (Submodule.map_mono le_sup_right)).trans hle1
      exact ⟨p, hexp_n, hinc_n, hHB_p_le1, hker_3⟩
    -- Extract two distinct groups `g₁, g₂` on `row_s` giving `p₁ ≠ p₂`:
    have hex_two : ∃ (g₁ g₂ : d.G_idx) (τ₁ : d.K_g g₁) (τ₂ : d.K_g g₂) (p₁ p₂ : K),
        p₁ ≠ p₂ ∧
        (row_s τ₁.1 ⬝ᵥ z_star)⁻¹ • row_s τ₁.1 = f_star + p₁ • f_opp ∧
        (row_s τ₂.1 ⬝ᵥ z_star)⁻¹ • row_s τ₂.1 = f_star + p₂ • f_opp ∧
        (∀ w : Fin 3 → K, vecMulVec w (f_star + p₁ • f_opp) ∈ d.B_g g₁ ⊔ D_s ⊔ H_B) ∧
        (∀ w : Fin 3 → K, vecMulVec w (f_star + p₂ • f_opp) ∈ d.B_g g₂ ⊔ D_s ⊔ H_B) ∧
        finrank K (H_B.map (eP p₁)) ≤ 1 ∧ finrank K (H_B.map (eP p₂)) ≤ 1 := by
      have hsurj_s : (⊤ : Submodule K d.S).map row_s = coordinateHyperplane z_s := by
        refine le_antisymm ?_ ?_
        · rintro _ ⟨s, _, rfl⟩; fin_cases s_idx <;> [exact hprops.2.1 s; exact hprops.2.2.1 s]
        · intro v hv
          fin_cases s_idx
          · obtain ⟨s, hs⟩ := ePair.surjective (⟨v, hv⟩, 0)
            exact ⟨s, Submodule.mem_top, congrArg Subtype.val (congrArg Prod.fst hs)⟩
          · obtain ⟨s, hs⟩ := ePair.surjective (0, ⟨v, hv⟩)
            exact ⟨s, Submodule.mem_top, congrArg Subtype.val (congrArg Prod.snd hs)⟩
      have hzs_ne : z_s ≠ 0 := by fin_cases s_idx <;> [exact hz₀_ne; exact hz₁_ne]
      have hdim_z : finrank K (coordinateHyperplane z_s) = 2 := by
        have hh := finrank_coordinateHyperplane_add_one z_s hzs_ne; rw [Fintype.card_fin] at hh; omega
      have hex_1 : ∃ (g₁ : d.G_idx) (τ₁ : d.K_g g₁), row_s τ₁.1 ≠ 0 := by
        by_contra! hall0
        have hbot : (⊤ : Submodule K d.S).map row_s = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨s, _, rfl⟩; rw [← d.hproj_sum s, map_sum]
          exact Finset.sum_eq_zero fun g _ => hall0 g (d.proj g s)
        rw [hbot] at hsurj_s
        have h0 := congrArg (fun S : Submodule K (Fin 3 → K) => finrank K S) hsurj_s
        rw [finrank_bot, hdim_z] at h0; omega
      obtain ⟨g₁, τ₁, hne1⟩ := hex_1
      obtain ⟨p₁, hexp1, hinc1, hHB1, _⟩ := hroot_props g₁ τ₁ hne1
      have hex_2 : ∃ (g₂ : d.G_idx) (τ₂ : d.K_g g₂), row_s τ₂.1 ∉ Submodule.span K {f_star + p₁ • f_opp} := by
        by_contra! hall_in
        have hsub : (⊤ : Submodule K d.S).map row_s ≤ Submodule.span K {f_star + p₁ • f_opp} := by
          rintro _ ⟨s, _, rfl⟩; rw [← d.hproj_sum s, map_sum]
          exact Submodule.sum_mem _ fun g _ => hall_in g (d.proj g s)
        have hle1 : finrank K ((⊤ : Submodule K d.S).map row_s) ≤ 1 := by
          have h := finrank_span_le_card (R := K) ({f_star + p₁ • f_opp} : Set (Fin 3 → K))
          rw [← Set.ncard_eq_toFinset_card'] at h
          exact (Submodule.finrank_mono hsub).trans (h.trans (by rw [Set.ncard_singleton]))
        rw [hsurj_s, hdim_z] at hle1; omega
      obtain ⟨g₂, τ₂, hnot2⟩ := hex_2
      have hne2 : row_s τ₂.1 ≠ 0 := fun hz => hnot2 (hz ▸ Submodule.zero_mem _)
      obtain ⟨p₂, hexp2, hinc2, hHB2, _⟩ := hroot_props g₂ τ₂ hne2
      have hp12 : p₁ ≠ p₂ := fun heq => by
        subst heq; apply hnot2
        have hmul : row_s τ₂.1 = (row_s τ₂.1 ⬝ᵥ z_star) • ((row_s τ₂.1 ⬝ᵥ z_star)⁻¹ • row_s τ₂.1) := by
          have hz : row_s τ₂.1 ⬝ᵥ z_star ≠ 0 := by fin_cases s_idx <;> [exact (hnz_zstar g₂ τ₂).1 hne2; exact (hnz_zstar g₂ τ₂).2 hne2]
          rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
        rw [hmul, hexp2]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact ⟨g₁, g₂, τ₁, τ₂, p₁, p₂, hp12, hexp1, hexp2, hinc1, hinc2, hHB1, hHB2⟩
    obtain ⟨g₁, g₂, τ₁, τ₂, p₁, p₂, hp12, hexp1, hexp2, hinc1, hinc2, hHB1, hHB2⟩ := hex_two
    have hHB_p_pos : ∀ p : K, 1 ≤ finrank K (H_B.map (eP p)) := fun p => by
      by_contra! h0
      have hbot : H_B.map (eP p) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      let q : K := if p = p₁ then p₂ else p₁
      have hqp : p - q ≠ 0 := by
        by_cases h : p = p₁
        · simp [q, h, sub_ne_zero.mpr hp12]
        · simp [q, h, sub_ne_zero.mpr h]
      have hq_le1 : finrank K (H_B.map (eP q)) ≤ 1 := by
        by_cases h : p = p₁
        · have hq_eq : q = p₂ := by simp [q, h]
          rw [hq_eq]; exact hHB2
        · have hq_eq : q = p₁ := by simp [q, h]
          rw [hq_eq]; exact hHB1
      have h1z : (alg.V H₁) *ᵥ z_opp = p • β₁ := sub_eq_zero.mp (by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        exact (Submodule.mem_bot K).mp (hbot ▸ ⟨alg.V H₁, Submodule.subset_span (by simp), rfl⟩))
      have h2z : (alg.V H₂) *ᵥ z_opp = p • β₂ := sub_eq_zero.mp (by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        exact (Submodule.mem_bot K).mp (hbot ▸ ⟨alg.V H₂, Submodule.subset_span (by simp), rfl⟩))
      have hq1 : eP q (alg.V H₁) = (p - q) • β₁ := by
        change alg.V H₁ *ᵥ (z_opp - q • z_star) = (p - q) • β₁
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h1z]; change p • β₁ - q • β₁ = (p - q) • β₁; rw [sub_smul]
      have hq2 : eP q (alg.V H₂) = (p - q) • β₂ := by
        change alg.V H₂ *ᵥ (z_opp - q • z_star) = (p - q) • β₂
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h2z]; change p • β₂ - q • β₂ = (p - q) • β₂; rw [sub_smul]
      have hli_q : LinearIndependent K ![eP q (alg.V H₁), eP q (alg.V H₂)] := by
        rw [hq1, hq2, Fintype.linearIndependent_iff]; intro c hc
        have hc' := Fintype.linearIndependent_iff.mp hli_β ![c 0 * (p - q), c 1 * (p - q)] (by
          simpa [Fin.sum_univ_two, smul_smul, mul_comm] using hc)
        intro i; fin_cases i
        · exact (mul_eq_zero.mp (hc' 0)).resolve_right hqp
        · exact (mul_eq_zero.mp (hc' 1)).resolve_right hqp
      have hsub : Submodule.span K (Set.range ![eP q (alg.V H₁), eP q (alg.V H₂)]) ≤ H_B.map (eP q) :=
        Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; fin_cases k <;> exact ⟨_, Submodule.subset_span (by simp), rfl⟩)
      have h2le := Submodule.finrank_mono hsub
      rw [finrank_span_eq_card hli_q, Fintype.card_fin] at h2le; omega
    intro g hg_map_ne
    obtain ⟨_, ⟨τ, hτ_mem, hrow_eq⟩, hrow_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg_map_ne
    rw [← hrow_eq] at hrow_ne
    obtain ⟨p, hexp, hinc, _, hker3⟩ := hroot_props g ⟨τ, hτ_mem⟩ hrow_ne
    have hr2 : d.r g = 2 := by
      let fP := (eP p).domRestrict (d.B_g g ⊔ H_B)
      have hd := fP.finrank_range_add_finrank_ker
      have hrng_pos : 1 ≤ finrank K fP.range := by
        have hsub : H_B.map (eP p) ≤ fP.range := by
          rintro _ ⟨M, hM, rfl⟩; exact ⟨⟨M, Submodule.mem_sup_right hM⟩, rfl⟩
        exact (hHB_p_pos p).trans (Submodule.finrank_mono hsub)
      have hker : fP.ker.map (d.B_g g ⊔ H_B).subtype = (d.B_g g ⊔ H_B) ⊓ (eP p).ker := by
        ext M; constructor
        · rintro ⟨⟨y, hy⟩, hky, rfl⟩; exact ⟨hy, hky⟩
        · rintro ⟨hy, hky⟩; exact ⟨⟨M, hy⟩, hky, rfl⟩
      have hker_dim : finrank K fP.ker = finrank K ↥((d.B_g g ⊔ H_B) ⊓ (eP p).ker) := by
        rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
      have hsum_le := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) H_B
      have hB2 : finrank K (d.B_g g) ≤ 2 := by rw [← d.hr_def g]; exact hr_le2 g
      have hinf_le := Submodule.finrank_mono (show (d.B_g g ⊔ H_B) ⊓ (eP p).ker ≤ d.B_g g ⊔ H_B from inf_le_left)
      rw [hker_dim] at hd; rw [d.hr_def g]; omega
    refine ⟨hr2, ?_⟩
    -- Choose `g_alt ∈ {g₁, g₂}` with `p_alt ≠ p` (`g_alt ≠ g` since `K_g` has 1D row_s? Wait: `row_s` on `K_g g` has `dim ≤ 1` (`hrow_le1`), so `p` IS unique to `g`!):
    -- Wait: prove `(g' = g₁ ∧ p' = p₁) ∨ (g' = g₂ ∧ p' = p₂)` with `p' ≠ p` ⇒ `g' ≠ g`!
    have hex_alt : ∃ (g_alt : d.G_idx) (p_alt : K), p_alt ≠ p ∧ d.r g_alt = 2 ∧
        (∀ w : Fin 3 → K, vecMulVec w (f_star + p_alt • f_opp) ∈ d.B_g g_alt ⊔ D_s ⊔ H_B) := by
      have hg1_r2 : d.r g₁ = 2 := by
        have hne1 : row_s τ₁.1 ≠ 0 := fun hz => by
          have := congrArg (fun v => v ⬝ᵥ z_star) hexp1
          simp [hz, hfsz, hfopp_zstar] at this
        obtain ⟨p1', _, _, _, hk3⟩ := hroot_props g₁ τ₁ hne1
        let fP := (eP p1').domRestrict (d.B_g g₁ ⊔ H_B)
        have hd := fP.finrank_range_add_finrank_ker
        have hrng_pos : 1 ≤ finrank K fP.range :=
          (hHB_p_pos p1').trans (Submodule.finrank_mono fun _ ⟨M, hM, hMe⟩ => hMe ▸ ⟨⟨M, Submodule.mem_sup_right hM⟩, rfl⟩)
        have hker : fP.ker.map (d.B_g g₁ ⊔ H_B).subtype = (d.B_g g₁ ⊔ H_B) ⊓ (eP p1').ker := by
          ext M; constructor
          · rintro ⟨⟨y, hy⟩, hky, rfl⟩; exact ⟨hy, hky⟩
          · rintro ⟨hy, hky⟩; exact ⟨⟨M, hy⟩, hky, rfl⟩
        have hker_dim : finrank K fP.ker = finrank K ↥((d.B_g g₁ ⊔ H_B) ⊓ (eP p1').ker) := by
          rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
        have hsum_le := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g₁) H_B
        have hB2 : finrank K (d.B_g g₁) ≤ 2 := by rw [← d.hr_def g₁]; exact hr_le2 g₁
        have hinf_le := Submodule.finrank_mono (show (d.B_g g₁ ⊔ H_B) ⊓ (eP p1').ker ≤ d.B_g g₁ ⊔ H_B from inf_le_left)
        rw [hker_dim] at hd; rw [d.hr_def g₁]; omega
      have hg2_r2 : d.r g₂ = 2 := by
        have hne2 : row_s τ₂.1 ≠ 0 := fun hz => by
          have := congrArg (fun v => v ⬝ᵥ z_star) hexp2
          simp [hz, hfsz, hfopp_zstar] at this
        obtain ⟨p2', _, _, _, hk3⟩ := hroot_props g₂ τ₂ hne2
        let fP := (eP p2').domRestrict (d.B_g g₂ ⊔ H_B)
        have hd := fP.finrank_range_add_finrank_ker
        have hrng_pos : 1 ≤ finrank K fP.range :=
          (hHB_p_pos p2').trans (Submodule.finrank_mono fun _ ⟨M, hM, hMe⟩ => hMe ▸ ⟨⟨M, Submodule.mem_sup_right hM⟩, rfl⟩)
        have hker : fP.ker.map (d.B_g g₂ ⊔ H_B).subtype = (d.B_g g₂ ⊔ H_B) ⊓ (eP p2').ker := by
          ext M; constructor
          · rintro ⟨⟨y, hy⟩, hky, rfl⟩; exact ⟨hy, hky⟩
          · rintro ⟨hy, hky⟩; exact ⟨⟨M, hy⟩, hky, rfl⟩
        have hker_dim : finrank K fP.ker = finrank K ↥((d.B_g g₂ ⊔ H_B) ⊓ (eP p2').ker) := by
          rw [← hker]; exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
        have hsum_le := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g₂) H_B
        have hB2 : finrank K (d.B_g g₂) ≤ 2 := by rw [← d.hr_def g₂]; exact hr_le2 g₂
        have hinf_le := Submodule.finrank_mono (show (d.B_g g₂ ⊔ H_B) ⊓ (eP p2').ker ≤ d.B_g g₂ ⊔ H_B from inf_le_left)
        rw [hker_dim] at hd; rw [d.hr_def g₂]; omega
      by_cases hp_eq : p = p₁
      · exact ⟨g₂, p₂, fun h => hp12 (hp_eq.symm.trans h.symm), hg2_r2, hinc2⟩
      · exact ⟨g₁, p₁, Ne.symm hp_eq, hg1_r2, hinc1⟩
    obtain ⟨g_alt, p_alt, hp_ne, hr_alt, hinc_alt⟩ := hex_alt
    have htop_9 : (⊤ : Submodule K (Matrix (Fin 3) (Fin 3) K)) ≤ d.B_g g ⊔ d.B_g g_alt ⊔ (D_s ⊔ H_B) := by
      have hli3 : LinearIndependent K ![f_s, f_star + p • f_opp, f_star + p_alt • f_opp] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have h0 : c 0 = 0 := by
          have hd := congrArg (fun v => v ⬝ᵥ z_s) hc
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons,
            add_dotProduct, smul_dotProduct, smul_eq_mul, hfs_zs, hfopp_zs,
            show f_star ⬝ᵥ z_s = 0 from by fin_cases s_idx <;> [exact hfs0; exact hfs1],
            zero_dotProduct, mul_one, mul_zero, add_zero] at hd
          exact hd
        have h12 : c 1 + c 2 = 0 := by
          have hd := congrArg (fun v => v ⬝ᵥ z_star) hc
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons,
            add_dotProduct, smul_dotProduct, smul_eq_mul, hfs_zstar, hfopp_zstar, hfsz,
            zero_dotProduct, mul_one, mul_zero, zero_add, add_zero] at hd
          exact hd
        have hp_rel : c 1 * p + c 2 * p_alt = 0 := by
          have hd := congrArg (fun v => v ⬝ᵥ z_opp) hc
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons,
            add_dotProduct, smul_dotProduct, smul_eq_mul, hfs_zopp, hfopp_zopp,
            show f_star ⬝ᵥ z_opp = 0 from by fin_cases s_idx <;> [exact hfs1; exact hfs0],
            zero_dotProduct, mul_one, mul_zero, zero_add] at hd
          exact hd
        have hc2 : c 2 = 0 := by
          have hcalc : c 2 * (p_alt - p) = 0 := by linear_combination hp_rel - p * h12
          exact (mul_eq_zero.mp hcalc).resolve_right (sub_ne_zero.mpr hp_ne)
        have hc1 : c 1 = 0 := by linear_combination h12 - hc2
        intro i; fin_cases i <;> [exact h0; exact hc1; exact hc2]
      have hspan3 : Submodule.span K ({f_s, f_star + p • f_opp, f_star + p_alt • f_opp} : Set (Fin 3 → K)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [triple_set_eq_range_w7, finrank_span_eq_card hli3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
      intro M _
      have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
        ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
      rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
      have hmr : M r ∈ Submodule.span K ({f_s, f_star + p • f_opp, f_star + p_alt • f_opp} : Set (Fin 3 → K)) :=
        hspan3 ▸ Submodule.mem_top
      generalize M r = u at hmr ⊢
      induction hmr using Submodule.span_induction with
      | mem v hv =>
        rcases hv with rfl | rfl | hv2
        · refine Submodule.mem_sup_right (Submodule.mem_sup_left ?_)
          rw [show D_s = matricesInto (S := Fin 3) (Submodule.span K {f_s}) from by fin_cases s_idx <;> rfl]
          rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
          have heq : (vecMulVec (Pi.single r (1 : K)) f_s).vecMulLinear q = (q r) • f_s := by
            ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
          rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · have hm := hinc (Pi.single r 1)
          have hre : d.B_g g ⊔ D_s ⊔ H_B ≤ d.B_g g ⊔ d.B_g g_alt ⊔ (D_s ⊔ H_B) :=
            sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)) (le_sup_right.trans le_sup_right)
          exact hre hm
        · rw [Set.mem_singleton_iff.mp hv2]
          have hm := hinc_alt (Pi.single r 1)
          have hre : d.B_g g_alt ⊔ D_s ⊔ H_B ≤ d.B_g g ⊔ d.B_g g_alt ⊔ (D_s ⊔ H_B) :=
            sup_le (sup_le (le_sup_right.trans le_sup_left) (le_sup_left.trans le_sup_right)) (le_sup_right.trans le_sup_right)
          exact hre hm
      | zero =>
        have : vecMulVec (Pi.single r (1 : K)) (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
        rw [this]; exact Submodule.zero_mem _
      | add u v _ _ ih1 ih2 =>
        have : vecMulVec (Pi.single r (1 : K)) (u + v) =
            vecMulVec (Pi.single r (1 : K)) u + vecMulVec (Pi.single r (1 : K)) v := by ext a b; simp [vecMulVec, mul_add]
        rw [this]; exact Submodule.add_mem _ ih1 ih2
      | smul c v _ ih =>
        have : vecMulVec (Pi.single r (1 : K)) (c • v) = c • vecMulVec (Pi.single r (1 : K)) v := by
          ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm]
        rw [this]; exact Submodule.smul_mem _ _ ih
    have h9_eq := Submodule.finrank_mono htop_9
    rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at h9_eq
    have hs_all := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) (d.B_g g_alt ⊔ (D_s ⊔ H_B))
    have hs_rest := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g_alt) (D_s ⊔ H_B)
    have hBg_dim : finrank K (d.B_g g) = 2 := by rw [← d.hr_def g, hr2]
    have hBalt_dim : finrank K (d.B_g g_alt) = 2 := by rw [← d.hr_def g_alt, hr_alt]
    rw [sup_assoc] at h9_eq
    rw [hBg_dim] at hs_all; rw [hBalt_dim, hDs_HB_dim5] at hs_rest
    have hinf0 : finrank K ↥(d.B_g g ⊓ (d.B_g g_alt ⊔ (D_s ⊔ H_B))) = 0 := by omega
    have heq := Submodule.finrank_eq_zero.mp hinf0
    exact le_antisymm (heq ▸ inf_le_inf_left (d.B_g g) le_sup_right) bot_le
  -- Now exclude `finrank (K_g g) = 2` in Case 2 via `ext_four_four_pure_excluded`:
  have hd_le1_2 : ∀ g : d.G_idx, finrank K (d.K_g g) ≤ 1 := fun g => by
    by_contra! hgt1
    have hgd2 : finrank K (d.K_g g) = 2 := by have := hd_le2 g; omega
    have hrow0_dim1 : finrank K ((d.K_g g).map row0) = 1 := by
      have hle := hrow0_le1 g; by_contra hne1
      have h0 : (d.K_g g).map row0 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hinj1 : Function.Injective (fun y : d.K_g g => row1 y.1) := fun y₁ y₂ heq => by
        apply Subtype.ext; apply hprops.2.2.2; refine Prod.ext ?_ heq
        have m1 : row0 y₁.1 ∈ (d.K_g g).map row0 := ⟨y₁.1, y₁.2, rfl⟩
        have m2 : row0 y₂.1 ∈ (d.K_g g).map row0 := ⟨y₂.1, y₂.2, rfl⟩
        rw [h0, Submodule.mem_bot] at m1 m2; exact m1.trans m2.symm
      let φ1 : d.K_g g →ₗ[K] (d.K_g g).map row1 :=
        { toFun := fun y => ⟨row1 y.1, ⟨y.1, y.2, rfl⟩⟩, map_add' := fun _ _ => Subtype.ext (map_add _ _ _), map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      have hle1 := LinearMap.finrank_le_finrank_of_injective (show Function.Injective φ1 from fun _ _ h => hinj1 (congrArg Subtype.val h))
      have := hrow1_le1 g; omega
    have hrow1_dim1 : finrank K ((d.K_g g).map row1) = 1 := by
      have hle := hrow1_le1 g; by_contra hne1
      have h0 : (d.K_g g).map row1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hinj0 : Function.Injective (fun y : d.K_g g => row0 y.1) := fun y₁ y₂ heq => by
        apply Subtype.ext; apply hprops.2.2.2; refine Prod.ext heq ?_
        have m1 : row1 y₁.1 ∈ (d.K_g g).map row1 := ⟨y₁.1, y₁.2, rfl⟩
        have m2 : row1 y₂.1 ∈ (d.K_g g).map row1 := ⟨y₂.1, y₂.2, rfl⟩
        rw [h0, Submodule.mem_bot] at m1 m2; exact m1.trans m2.symm
      let φ0 : d.K_g g →ₗ[K] (d.K_g g).map row0 :=
        { toFun := fun y => ⟨row0 y.1, ⟨y.1, y.2, rfl⟩⟩, map_add' := fun _ _ => Subtype.ext (map_add _ _ _), map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      have hle0 := LinearMap.finrank_le_finrank_of_injective (show Function.Injective φ0 from fun _ _ h => hinj0 (congrArg Subtype.val h))
      have := hrow0_le1 g; omega
    have hdisj0 := (h_row_r2_and_disj 0 g (fun hb => by rw [if_pos rfl] at hb; rw [hb, finrank_bot] at hrow0_dim1; omega)).2
    have hdisj1 := (h_row_r2_and_disj 1 g (fun hb => by rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at hb; rw [hb, finrank_bot] at hrow1_dim1; omega)).2
    obtain ⟨τ₀, hτ0_ne, hτ0_r1⟩ : ∃ τ : d.K_g g, τ ≠ 0 ∧ row1 τ.1 = 0 := by
      let r1 := row1.domRestrict (d.K_g g); have hd := leaf23_rank K (d.K_g g) r1
      have hrng : r1.range = (d.K_g g).map row1 := by
        ext x; constructor
        · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      rw [hrng, hrow1_dim1, hgd2] at hd
      obtain ⟨τ, hτk, hτne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := r1.ker) (fun hb => by rw [hb, finrank_bot] at hd; omega)
      exact ⟨τ, hτne, hτk⟩
    obtain ⟨τ₁, hτ1_ne, hτ1_r0⟩ : ∃ τ : d.K_g g, τ ≠ 0 ∧ row0 τ.1 = 0 := by
      let r0 := row0.domRestrict (d.K_g g); have hd := leaf23_rank K (d.K_g g) r0
      have hrng : r0.range = (d.K_g g).map row0 := by
        ext x; constructor
        · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      rw [hrng, hrow0_dim1, hgd2] at hd
      obtain ⟨τ, hτk, hτne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := r0.ker) (fun hb => by rw [hb, finrank_bot] at hd; omega)
      exact ⟨τ, hτne, hτk⟩
    have hτ0_r0_ne : row0 τ₀.1 ≠ 0 := fun hz => hτ0_ne (Subtype.ext (hprops.2.2.2 (Prod.ext (hz.trans (map_zero row0).symm) (hτ0_r1.trans (map_zero row1).symm))))
    have hτ1_r1_ne : row1 τ₁.1 ≠ 0 := fun hz => hτ1_ne (Subtype.ext (hprops.2.2.2 (Prod.ext (hτ1_r0.trans (map_zero row0).symm) (hz.trans (map_zero row1).symm))))
    have hH_van_row1 : ∀ (H_i : I), H_i ∈ ({H₁, H₂} : Set I) →
        trace (alg.W H_i * (Cnorm τ₀.1).1) ≠ 0 → x'₁ ᵥ* alg.U H_i = 0 := fun H_i hHi hWnz => by
      ext q
      have hex := alg.rotate.rotate.exact_formula (Cnorm τ₀.1).1 (vecMulVec (Pi.single q 1) x'₁)
      have hlhs : vecMulVec (Pi.single q 1) x'₁ * (Cnorm τ₀.1).1 = 0 := by
        rw [vecMulVec_mul_matrix_w7, show x'₁ ᵥ* (Cnorm τ₀.1).1 = 0 from hτ0_r1]; ext a b; simp [vecMulVec]
      rw [hlhs] at hex
      let f_i : I → Matrix (Fin 3) (Fin 3) K := fun i =>
        (trace (alg.W i * (Cnorm τ₀.1).1) * trace (alg.U i * vecMulVec (Pi.single q 1) x'₁)) • alg.V i
      let d1_sum := ∑ i ∈ (Finset.univ.erase H₁).erase H₂, if i ∈ I₁ then f_i i else 0
      let bg_sum := ∑ i ∈ (Finset.univ.erase H₁).erase H₂, if (i ∉ G ∧ d.α i = d.dirs g) then f_i i else 0
      let bh_sum := f_i H₁ + f_i H₂
      have hd1_mem : d1_sum ∈ D1_base := Submodule.sum_mem _ fun i _ => by
        split_ifs with hi1
        · exact Submodule.smul_mem _ _ (hV_I₁_D1 i hi1)
        · exact Submodule.zero_mem _
      have hbg_mem : bg_sum ∈ d.B_g g := Submodule.sum_mem _ fun i _ => by
        split_ifs with hin
        · exact Submodule.smul_mem _ _ (by rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hin.1⟩, hin.2⟩, rfl⟩)
        · exact Submodule.zero_mem _
      have hbh_mem : bh_sum ∈ H_B := H_B.add_mem (H_B.smul_mem _ (Submodule.subset_span (by simp))) (H_B.smul_mem _ (Submodule.subset_span (by simp)))
      have heq_sum : (0 : Matrix (Fin 3) (Fin 3) K) = d1_sum + (bg_sum + bh_sum) := by
        rw [hex]; change (∑ i : I, f_i i) = d1_sum + (bg_sum + bh_sum)
        rw [← Finset.add_sum_erase Finset.univ f_i (Finset.mem_univ H₁),
          ← Finset.add_sum_erase (Finset.univ.erase H₁) f_i (Finset.mem_erase.mpr ⟨hHne.symm, Finset.mem_univ H₂⟩)]
        have hsplit_rest : (∑ x ∈ (Finset.univ.erase H₁).erase H₂, f_i x) = d1_sum + bg_sum := by
          dsimp [d1_sum, bg_sum]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi2 : i ≠ H₂ := (Finset.mem_erase.mp hi).1
          have hi1 : i ≠ H₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          by_cases hiG : i ∈ G
          · rw [if_neg (show ¬ (i ∉ G ∧ d.α i = d.dirs g) from fun h => h.1 hiG), add_zero]; rw [hG_split] at hiG
            rcases hiG with (hi0 | hi1_mem) | (rfl | hi2_mem)
            · obtain ⟨u, hu⟩ := hI₀_pure i hi0
              change vecMulVec x₀ u = alg.U i at hu
              have h0t : trace (alg.U i * vecMulVec (Pi.single q 1) x'₁) = 0 := by
                rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct]
              simp [f_i, h0t, show i ∉ I₁ from fun h => Set.disjoint_left.mp hdisj hi0 h]
            · simp [hi1_mem]
            · exact False.elim (hi1 rfl)
            · exact False.elim (hi2 (Set.mem_singleton_iff.mp hi2_mem))
          · rw [if_neg (fun h => hiG (alg.visibleTestLabels_subset G (huni ▸ Or.inr h))), zero_add]
            by_cases hα : d.α i = d.dirs g
            · simp [hiG, hα]
            · have hsupp := d.hsupp g τ₀ ⟨i, hiG⟩ hα
              have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ₀.1)) ⟨i, hiG⟩
              rw [d.hq_eval (Cnorm τ₀.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
              obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
              have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
              rw [hdot1] at hsupp
              simp [f_i, (mul_eq_zero.mp hsupp).resolve_left hc_nz, show ¬ (i ∉ G ∧ d.α i = d.dirs g) from fun h => hα h.2]
        rw [hsplit_rest]; dsimp [bh_sum]; abel
      have hbg_eq0 : bg_sum = 0 := by
        have hmem : bg_sum ∈ d.B_g g ⊓ (D1_base ⊔ H_B) := ⟨hbg_mem, by
          have : bg_sum = -(d1_sum + bh_sum) := eq_neg_of_add_eq_zero_left (by
            calc bg_sum + (d1_sum + bh_sum) = d1_sum + (bg_sum + bh_sum) := by abel
              _ = 0 := heq_sum.symm)
          rw [this]; exact (D1_base ⊔ H_B).neg_mem (Submodule.mem_sup.mpr ⟨d1_sum, hd1_mem, bh_sum, hbh_mem, rfl⟩)⟩
        exact (Submodule.mem_bot K).mp (hdisj1 ▸ hmem)
      have hd_bh_eq0 : d1_sum + bh_sum = 0 := by rw [hbg_eq0, zero_add] at heq_sum; exact heq_sum.symm
      have hbh_eq0 : bh_sum = 0 := by
        have hmem : bh_sum ∈ H_B ⊓ D1_base := ⟨hbh_mem, by
          have : bh_sum = -d1_sum := eq_neg_of_add_eq_zero_right hd_bh_eq0
          rw [this]; exact D1_base.neg_mem hd1_mem⟩
        have hD1_HB : H_B ⊓ D1_base = ⊥ := by
          rw [eq_bot_iff]; rintro M ⟨hMH, hMD⟩
          have hMz : M *ᵥ z_star = 0 := LinearMap.mem_ker.mp (hD1_eZ hMD)
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hMH
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hMz
          have hc := Fintype.linearIndependent_iff.mp hli_β ![a, b] (by simpa [Fin.sum_univ_two, β₁, β₂] using hMz)
          rw [show a = 0 from hc 0, show b = 0 from hc 1, zero_smul, zero_smul, add_zero]
          exact Submodule.zero_mem _
        exact (Submodule.mem_bot K).mp (hD1_HB ▸ hmem)
      have hV_li : LinearIndependent K ![alg.V H₁, alg.V H₂] := by
        rw [linearIndependent_fin2]; refine ⟨fun hz => ?_, fun a ha => ?_⟩
        · exact hli_β.ne_zero 1 (by simp [β₂, show alg.V H₂ = 0 from hz])
        · have : a • β₂ = β₁ := by simp only [β₁, β₂, ← (show a • alg.V H₂ = alg.V H₁ from ha), Matrix.smul_mulVec]
          have hc := Fintype.linearIndependent_iff.mp hli_β ![-1, a] (by simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using sub_eq_zero.mpr this)
          exact False.elim (one_ne_zero (neg_eq_zero.mp (hc 0)))
      have hc := Fintype.linearIndependent_iff.mp hV_li
        ![trace (alg.W H₁ * (Cnorm τ₀.1).1) * trace (alg.U H₁ * vecMulVec (Pi.single q 1) x'₁),
          trace (alg.W H₂ * (Cnorm τ₀.1).1) * trace (alg.U H₂ * vecMulVec (Pi.single q 1) x'₁)]
        (by simpa [Fin.sum_univ_two, bh_sum, f_i] using hbh_eq0)
      rcases hHi with rfl | h2
      · have htr0 := (mul_eq_zero.mp (hc 0)).resolve_left hWnz
        rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7] at htr0
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using htr0
      · rw [Set.mem_singleton_iff.mp h2] at hWnz ⊢
        have htr0 := (mul_eq_zero.mp (hc 1)).resolve_left hWnz
        rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7] at htr0
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using htr0
    have hH_van_row0 : ∀ (H_i : I), H_i ∈ ({H₁, H₂} : Set I) →
        trace (alg.W H_i * (Cnorm τ₁.1).1) ≠ 0 → x'₀ ᵥ* alg.U H_i = 0 := fun H_i hHi hWnz => by
      ext q
      have hex := alg.rotate.rotate.exact_formula (Cnorm τ₁.1).1 (vecMulVec (Pi.single q 1) x'₀)
      have hlhs : vecMulVec (Pi.single q 1) x'₀ * (Cnorm τ₁.1).1 = 0 := by
        rw [vecMulVec_mul_matrix_w7, show x'₀ ᵥ* (Cnorm τ₁.1).1 = 0 from hτ1_r0]; ext a b; simp [vecMulVec]
      rw [hlhs] at hex
      let f_i : I → Matrix (Fin 3) (Fin 3) K := fun i =>
        (trace (alg.W i * (Cnorm τ₁.1).1) * trace (alg.U i * vecMulVec (Pi.single q 1) x'₀)) • alg.V i
      let d0_sum := ∑ i ∈ (Finset.univ.erase H₁).erase H₂, if i ∈ I₀ then f_i i else 0
      let bg_sum := ∑ i ∈ (Finset.univ.erase H₁).erase H₂, if (i ∉ G ∧ d.α i = d.dirs g) then f_i i else 0
      let bh_sum := f_i H₁ + f_i H₂
      have hd0_mem : d0_sum ∈ D0_base := Submodule.sum_mem _ fun i _ => by
        split_ifs with hi0
        · exact Submodule.smul_mem _ _ (hV_I₀_D0 i hi0)
        · exact Submodule.zero_mem _
      have hbg_mem : bg_sum ∈ d.B_g g := Submodule.sum_mem _ fun i _ => by
        split_ifs with hin
        · exact Submodule.smul_mem _ _ (by rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hin.1⟩, hin.2⟩, rfl⟩)
        · exact Submodule.zero_mem _
      have hbh_mem : bh_sum ∈ H_B := H_B.add_mem (H_B.smul_mem _ (Submodule.subset_span (by simp))) (H_B.smul_mem _ (Submodule.subset_span (by simp)))
      have heq_sum : (0 : Matrix (Fin 3) (Fin 3) K) = d0_sum + (bg_sum + bh_sum) := by
        rw [hex]; change (∑ i : I, f_i i) = d0_sum + (bg_sum + bh_sum)
        rw [← Finset.add_sum_erase Finset.univ f_i (Finset.mem_univ H₁),
          ← Finset.add_sum_erase (Finset.univ.erase H₁) f_i (Finset.mem_erase.mpr ⟨hHne.symm, Finset.mem_univ H₂⟩)]
        have hsplit_rest : (∑ x ∈ (Finset.univ.erase H₁).erase H₂, f_i x) = d0_sum + bg_sum := by
          dsimp [d0_sum, bg_sum]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi2 : i ≠ H₂ := (Finset.mem_erase.mp hi).1
          have hi1 : i ≠ H₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          by_cases hiG : i ∈ G
          · rw [if_neg (show ¬ (i ∉ G ∧ d.α i = d.dirs g) from fun h => h.1 hiG), add_zero]; rw [hG_split] at hiG
            rcases hiG with (hi0_mem | hi1_mem) | (rfl | hi2_mem)
            · simp [hi0_mem]
            · obtain ⟨u, hu⟩ := hI₁_pure i hi1_mem
              change vecMulVec x₁ u = alg.U i at hu
              have h0t : trace (alg.U i * vecMulVec (Pi.single q 1) x'₀) = 0 := by
                rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, h01, zero_smul, zero_dotProduct]
              simp [f_i, h0t, show i ∉ I₀ from fun h => Set.disjoint_left.mp hdisj h hi1_mem]
            · exact False.elim (hi1 rfl)
            · exact False.elim (hi2 (Set.mem_singleton_iff.mp hi2_mem))
          · rw [if_neg (fun h => hiG (alg.visibleTestLabels_subset G (huni ▸ Or.inl h))), zero_add]
            by_cases hα : d.α i = d.dirs g
            · simp [hiG, hα]
            · have hsupp := d.hsupp g τ₁ ⟨i, hiG⟩ hα
              have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ₁.1)) ⟨i, hiG⟩
              rw [d.hq_eval (Cnorm τ₁.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
              obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
              have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
              rw [hdot1] at hsupp
              simp [f_i, (mul_eq_zero.mp hsupp).resolve_left hc_nz, show ¬ (i ∉ G ∧ d.α i = d.dirs g) from fun h => hα h.2]
        rw [hsplit_rest]; dsimp [bh_sum]; abel
      have hbg_eq0 : bg_sum = 0 := by
        have hmem : bg_sum ∈ d.B_g g ⊓ (D0_base ⊔ H_B) := ⟨hbg_mem, by
          have : bg_sum = -(d0_sum + bh_sum) := eq_neg_of_add_eq_zero_left (by
            calc bg_sum + (d0_sum + bh_sum) = d0_sum + (bg_sum + bh_sum) := by abel
              _ = 0 := heq_sum.symm)
          rw [this]; exact (D0_base ⊔ H_B).neg_mem (Submodule.mem_sup.mpr ⟨d0_sum, hd0_mem, bh_sum, hbh_mem, rfl⟩)⟩
        exact (Submodule.mem_bot K).mp (hdisj0 ▸ hmem)
      have hd_bh_eq0 : d0_sum + bh_sum = 0 := by rw [hbg_eq0, zero_add] at heq_sum; exact heq_sum.symm
      have hbh_eq0 : bh_sum = 0 := by
        have hmem : bh_sum ∈ H_B ⊓ D0_base := ⟨hbh_mem, by
          have : bh_sum = -d0_sum := eq_neg_of_add_eq_zero_right hd_bh_eq0
          rw [this]; exact D0_base.neg_mem hd0_mem⟩
        have hD0_HB : H_B ⊓ D0_base = ⊥ := by
          rw [eq_bot_iff]; rintro M ⟨hMH, hMD⟩
          have hMz : M *ᵥ z_star = 0 := LinearMap.mem_ker.mp (hD0_eZ hMD)
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hMH
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hMz
          have hc := Fintype.linearIndependent_iff.mp hli_β ![a, b] (by simpa [Fin.sum_univ_two, β₁, β₂] using hMz)
          rw [show a = 0 from hc 0, show b = 0 from hc 1, zero_smul, zero_smul, add_zero]
          exact Submodule.zero_mem _
        exact (Submodule.mem_bot K).mp (hD0_HB ▸ hmem)
      have hV_li : LinearIndependent K ![alg.V H₁, alg.V H₂] := by
        rw [linearIndependent_fin2]; refine ⟨fun hz => ?_, fun a ha => ?_⟩
        · exact hli_β.ne_zero 1 (by simp [β₂, show alg.V H₂ = 0 from hz])
        · have : a • β₂ = β₁ := by simp only [β₁, β₂, ← (show a • alg.V H₂ = alg.V H₁ from ha), Matrix.smul_mulVec]
          have hc := Fintype.linearIndependent_iff.mp hli_β ![-1, a] (by simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using sub_eq_zero.mpr this)
          exact False.elim (one_ne_zero (neg_eq_zero.mp (hc 0)))
      have hc := Fintype.linearIndependent_iff.mp hV_li
        ![trace (alg.W H₁ * (Cnorm τ₁.1).1) * trace (alg.U H₁ * vecMulVec (Pi.single q 1) x'₀),
          trace (alg.W H₂ * (Cnorm τ₁.1).1) * trace (alg.U H₂ * vecMulVec (Pi.single q 1) x'₀)]
        (by simpa [Fin.sum_univ_two, bh_sum, f_i] using hbh_eq0)
      rcases hHi with rfl | h2
      · have htr0 := (mul_eq_zero.mp (hc 0)).resolve_left hWnz
        rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7] at htr0
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using htr0
      · rw [Set.mem_singleton_iff.mp h2] at hWnz ⊢
        have htr0 := (mul_eq_zero.mp (hc 1)).resolve_left hWnz
        rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7] at htr0
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using htr0
    -- Show at least one of `{H₁, H₂}` is active on `τ₀` (and one on `τ₁`):
    have hex_act0 : ∃ H_a ∈ ({H₁, H₂} : Set I), trace (alg.W H_a * (Cnorm τ₀.1).1) ≠ 0 := by
      by_contra! hall0
      have hsub : matricesInto (S := Fin 3) (Submodule.span K {row0 τ₀.1}) ≤ d.B_g g ⊔ D0_base := fun M hM => by
        have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
          ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
        rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
        have hmr : M r ∈ Submodule.span K ({row0 τ₀.1} : Set (Fin 3 → K)) := by
          have h' := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩
          have heq_r : M.vecMulLinear (Pi.single r 1) = M r := by
            ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
          rwa [heq_r] at h'
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr
        rw [show M r = k • row0 τ₀.1 from hk.symm]
        have heq : vecMulVec (Pi.single r (1 : K)) (k • row0 τ₀.1) = vecMulVec (k • Pi.single r 1) (row0 τ₀.1) := by
          ext a b; simp [vecMulVec]; ring
        rw [heq]
        have hex := alg.rotate.rotate.exact_formula (Cnorm τ₀.1).1 (vecMulVec (k • Pi.single r 1) x'₀)
        change vecMulVec (k • Pi.single r 1) x'₀ * (Cnorm τ₀.1).1 =
          ∑ i : I, (trace (alg.W i * (Cnorm τ₀.1).1) * trace (alg.U i * vecMulVec (k • Pi.single r 1) x'₀)) • alg.V i at hex
        have hlhs : vecMulVec (k • Pi.single r 1) x'₀ * (Cnorm τ₀.1).1 = vecMulVec (k • Pi.single r 1) (row0 τ₀.1) := by
          rw [vecMulVec_mul_matrix_w7]; rfl
        rw [hlhs] at hex; rw [hex]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hiG : i ∈ G
        · rw [hG_split] at hiG
          rcases hiG with (hi0 | hi1) | (h1_eq | hi2)
          · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (hV_I₀_D0 i hi0))
          · obtain ⟨u, hu⟩ := hI₁_pure i hi1
            change vecMulVec x₁ u = alg.U i at hu
            rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, h01, zero_smul, zero_dotProduct, mul_zero, zero_smul]
            exact Submodule.zero_mem _
          · rw [h1_eq, hall0 H₁ (by simp), zero_mul, zero_smul]; exact Submodule.zero_mem _
          · rw [Set.mem_singleton_iff.mp hi2, hall0 H₂ (by simp), zero_mul, zero_smul]; exact Submodule.zero_mem _
        · by_cases hα : d.α i = d.dirs g
          · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (by rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hiG⟩, hα⟩, rfl⟩))
          · have hsupp := d.hsupp g τ₀ ⟨i, hiG⟩ hα
            have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ₀.1)) ⟨i, hiG⟩
            rw [d.hq_eval (Cnorm τ₀.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
            obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
            have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
            rw [hdot1] at hsupp
            rw [(mul_eq_zero.mp hsupp).resolve_left hc_nz, zero_mul, zero_smul]; exact Submodule.zero_mem _
      -- Wait: `matricesInto (span {row0 τ₀})` (`dim 3`) + `D0_base` (`dim 3`, disjoint since `row0 τ₀ ⬝ᵥ z₀ = 0` vs `f₀ ⬝ᵥ z₀ = 1`) ≤ `d.B_g g ⊔ D0_base` (`dim ≤ 2 + 3 = 5`)!
      have hdisj_r0 : matricesInto (S := Fin 3) (Submodule.span K {row0 τ₀.1}) ⊓ D0_base = ⊥ := by
        rw [eq_bot_iff]; rintro M ⟨hM1, hM2⟩; ext r c
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM1 ⟨Pi.single r 1, rfl⟩)
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM2 ⟨Pi.single r 1, rfl⟩)
        have ha0 : a = 0 := by
          have hd := congrArg (fun v => v ⬝ᵥ z₀) (hb.trans ha.symm)
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf00,
            show row0 τ₀.1 ⬝ᵥ z₀ = 0 from by rw [dotProduct_comm]; exact hprops.2.1 τ₀.1, mul_one, mul_zero] at hd
          have h0 : M.vecMulLinear (Pi.single r 1) = 0 := by rw [← hb, hd, zero_smul]
          rw [h0] at ha; exact (smul_eq_zero.mp ha).resolve_right hτ0_r0_ne
        have h0 : M.vecMulLinear (Pi.single r 1) = 0 := by rw [← ha, ha0, zero_smul]
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun h0 c
      have hm6 := Submodule.finrank_mono (sup_le hsub le_sup_right)
      have hs6 := Submodule.finrank_sup_add_finrank_inf_eq (matricesInto (S := Fin 3) (Submodule.span K {row0 τ₀.1})) D0_base
      rw [hdisj_r0, finrank_bot, add_zero, finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hτ0_r0_ne, hD0_b_dim3] at hs6
      have hs_rhs := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) D0_base
      have hB2 := hr_le2 g; rw [d.hr_def g] at hB2
      rw [hD0_b_dim3] at hs_rhs; omega
    have hex_act1 : ∃ H_b ∈ ({H₁, H₂} : Set I), trace (alg.W H_b * (Cnorm τ₁.1).1) ≠ 0 := by
      by_contra! hall0
      have hsub : matricesInto (S := Fin 3) (Submodule.span K {row1 τ₁.1}) ≤ d.B_g g ⊔ D1_base := fun M hM => by
        have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
          ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
        rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
        have hmr : M r ∈ Submodule.span K ({row1 τ₁.1} : Set (Fin 3 → K)) := by
          have h' := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩
          have heq_r : M.vecMulLinear (Pi.single r 1) = M r := by
            ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
          rwa [heq_r] at h'
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr
        rw [show M r = k • row1 τ₁.1 from hk.symm]
        have heq : vecMulVec (Pi.single r (1 : K)) (k • row1 τ₁.1) = vecMulVec (k • Pi.single r 1) (row1 τ₁.1) := by
          ext a b; simp [vecMulVec]; ring
        rw [heq]
        have hex := alg.rotate.rotate.exact_formula (Cnorm τ₁.1).1 (vecMulVec (k • Pi.single r 1) x'₁)
        change vecMulVec (k • Pi.single r 1) x'₁ * (Cnorm τ₁.1).1 =
          ∑ i : I, (trace (alg.W i * (Cnorm τ₁.1).1) * trace (alg.U i * vecMulVec (k • Pi.single r 1) x'₁)) • alg.V i at hex
        have hlhs : vecMulVec (k • Pi.single r 1) x'₁ * (Cnorm τ₁.1).1 = vecMulVec (k • Pi.single r 1) (row1 τ₁.1) := by
          rw [vecMulVec_mul_matrix_w7]; rfl
        rw [hlhs] at hex; rw [hex]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hiG : i ∈ G
        · rw [hG_split] at hiG
          rcases hiG with (hi0 | hi1) | (h1_eq | hi2)
          · obtain ⟨u, hu⟩ := hI₀_pure i hi0
            change vecMulVec x₀ u = alg.U i at hu
            rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct, mul_zero, zero_smul]
            exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (hV_I₁_D1 i hi1))
          · rw [h1_eq, hall0 H₁ (by simp), zero_mul, zero_smul]; exact Submodule.zero_mem _
          · rw [Set.mem_singleton_iff.mp hi2, hall0 H₂ (by simp), zero_mul, zero_smul]; exact Submodule.zero_mem _
        · by_cases hα : d.α i = d.dirs g
          · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (by rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hiG⟩, hα⟩, rfl⟩))
          · have hsupp := d.hsupp g τ₁ ⟨i, hiG⟩ hα
            have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ₁.1)) ⟨i, hiG⟩
            rw [d.hq_eval (Cnorm τ₁.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
            obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
            have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
            rw [hdot1] at hsupp
            rw [(mul_eq_zero.mp hsupp).resolve_left hc_nz, zero_mul, zero_smul]; exact Submodule.zero_mem _
      have hdisj_r1 : matricesInto (S := Fin 3) (Submodule.span K {row1 τ₁.1}) ⊓ D1_base = ⊥ := by
        rw [eq_bot_iff]; rintro M ⟨hM1, hM2⟩; ext r c
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM1 ⟨Pi.single r 1, rfl⟩)
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM2 ⟨Pi.single r 1, rfl⟩)
        have ha0 : a = 0 := by
          have hd := congrArg (fun v => v ⬝ᵥ z₁) (hb.trans ha.symm)
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf11,
            show row1 τ₁.1 ⬝ᵥ z₁ = 0 from by rw [dotProduct_comm]; exact hprops.2.2.1 τ₁.1, mul_one, mul_zero] at hd
          have h0 : M.vecMulLinear (Pi.single r 1) = 0 := by rw [← hb, hd, zero_smul]
          rw [h0] at ha; exact (smul_eq_zero.mp ha).resolve_right hτ1_r1_ne
        have h0 : M.vecMulLinear (Pi.single r 1) = 0 := by rw [← ha, ha0, zero_smul]
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun h0 c
      have hm6 := Submodule.finrank_mono (sup_le hsub le_sup_right)
      have hs6 := Submodule.finrank_sup_add_finrank_inf_eq (matricesInto (S := Fin 3) (Submodule.span K {row1 τ₁.1})) D1_base
      rw [hdisj_r1, finrank_bot, add_zero, finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hτ1_r1_ne, hD1_b_dim3] at hs6
      have hs_rhs := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) D1_base
      have hB2 := hr_le2 g; rw [d.hr_def g] at hB2
      rw [hD1_b_dim3] at hs_rhs; omega
    obtain ⟨H_a, hHa_mem, hWa⟩ := hex_act0
    obtain ⟨H_b, hHb_mem, hWb⟩ := hex_act1
    have hHab_ne : H_a ≠ H_b := fun heq => by
      subst heq
      have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11
        (alg.U H_a) (hGF H_a (by rcases hHa_mem with rfl | h2; exact hH1_G; rw [Set.mem_singleton_iff.mp h2]; exact hH2_G))
      rw [hH_van_row0 H_a hHa_mem hWb, hH_van_row1 H_a hHa_mem hWa] at hU
      have hU0 : alg.U H_a = 0 := by rw [hU]; ext a b; simp [vecMulVec]
      exact U_ne_zero_at_twenty_one alg hl H_a hU0
    -- Now `(I₀ ∪ {H_a}, I₁ ∪ {H_b})` is a pure `(4, 4)` two-row partition of `G`!
    let I'₀ : Set I := insert H_a I₀
    let I'₁ : Set I := insert H_b I₁
    have hdisj' : Disjoint I'₀ I'₁ := Set.disjoint_left.mpr fun i hi0 hi1 => by
      have hi0_not : H_a ∉ I₀ := fun h => by
        have := huni ▸ Set.mem_union_left _ h
        rcases hHa_mem with rfl | h2; exact hH1_nvis this; exact hH2_nvis (Set.mem_singleton_iff.mp h2 ▸ this)
      have hi1_not : H_b ∉ I₁ := fun h => by
        have := huni ▸ Set.mem_union_right _ h
        rcases hHb_mem with rfl | h2; exact hH1_nvis this; exact hH2_nvis (Set.mem_singleton_iff.mp h2 ▸ this)
      rcases hi0 with heq0 | h0 <;> rcases hi1 with heq1 | h1
      · exact hHab_ne (heq0.symm.trans heq1)
      · have : H_a ∈ alg.visibleTestLabels G := huni ▸ Or.inr (heq0 ▸ h1)
        rcases hHa_mem with rfl | h2; exact hH1_nvis this; exact hH2_nvis (Set.mem_singleton_iff.mp h2 ▸ this)
      · have : H_b ∈ alg.visibleTestLabels G := huni ▸ Or.inl (heq1 ▸ h0)
        rcases hHb_mem with rfl | h2; exact hH1_nvis this; exact hH2_nvis (Set.mem_singleton_iff.mp h2 ▸ this)
      · exact Set.disjoint_left.mp hdisj h0 h1
    have hG_part' : G = I'₀ ∪ I'₁ := by
      have hpair : ({H_a, H_b} : Set I) = {H₁, H₂} := by
        rcases hHa_mem with rfl | ha2 <;> rcases hHb_mem with rfl | hb2
        · exact False.elim (hHab_ne rfl)
        · rw [Set.mem_singleton_iff.mp hb2]
        · rw [Set.mem_singleton_iff.mp ha2, Set.pair_comm]
        · rw [Set.mem_singleton_iff.mp ha2, Set.mem_singleton_iff.mp hb2] at hHab_ne; exact False.elim (hHab_ne rfl)
      rw [hG_split, ← hpair]
      ext x; simp only [I'₀, I'₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    refine ext_four_four_pure_excluded alg hl F hF G I'₀ I'₁ hG8 hGF x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁
      hx₀F hx₁F hF_span h00 h01 h10 h11 hf00 hf01 hf10 hf11
      (hT_sub (Submodule.subset_span (Set.mem_insert _ _)))
      (hT_sub (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      hG_part' hdisj' ?_ ?_
    · rintro i (hi_eq | hi0)
      · rw [hi_eq]
        have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11
          (alg.U H_a) (hGF H_a (by rcases hHa_mem with rfl | h2; exact hH1_G; rw [Set.mem_singleton_iff.mp h2]; exact hH2_G))
        rw [hH_van_row1 H_a hHa_mem hWa] at hU
        have h0v : vecMulVec x₁ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
        rw [h0v, add_zero] at hU; exact ⟨x'₀ ᵥ* alg.U H_a, hU.symm⟩
      · exact hI₀_pure i hi0
    · rintro i (hi_eq | hi1)
      · rw [hi_eq]
        have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11
          (alg.U H_b) (hGF H_b (by rcases hHb_mem with rfl | h2; exact hH1_G; rw [Set.mem_singleton_iff.mp h2]; exact hH2_G))
        rw [hH_van_row0 H_b hHb_mem hWb] at hU
        have h0v : vecMulVec x₀ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
        rw [h0v, zero_add] at hU; exact ⟨x'₁ ᵥ* alg.U H_b, hU.symm⟩
      · exact hI₁_pure i hi1
  -- Now in Case 2, EVERY active group has `d.r g = 2`, `finrank (d.K_g g) = 1`, AND `2 ≤ finrank ((d.B_g g).map eZ)`:
  have hact_pair2 : ∀ g : d.G_idx, d.K_g g ≠ ⊥ → d.r g = 2 ∧ finrank K (d.K_g g) = 1 := fun g hg => by
    have hpos := Nat.pos_of_ne_zero fun h0 => hg (Submodule.finrank_eq_zero.mp h0)
    have hd1 : finrank K (d.K_g g) = 1 := by have := hd_le1_2 g; omega
    have hex_row : (d.K_g g).map row0 ≠ ⊥ ∨ (d.K_g g).map row1 ≠ ⊥ := by
      by_contra hboth; push Not at hboth
      obtain ⟨τ, hτ_mem, hτ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
      have m0 : row0 τ ∈ (d.K_g g).map row0 := ⟨τ, hτ_mem, rfl⟩
      have m1 : row1 τ ∈ (d.K_g g).map row1 := ⟨τ, hτ_mem, rfl⟩
      rw [hboth.1, Submodule.mem_bot] at m0; rw [hboth.2, Submodule.mem_bot] at m1
      exact hτ_ne (hprops.2.2.2 (Prod.ext (m0.trans (map_zero row0).symm) (m1.trans (map_zero row1).symm)))
    rcases hex_row with hr0 | hr1
    · exact ⟨(h_row_r2_and_disj 0 g hr0).1, hd1⟩
    · exact ⟨(h_row_r2_and_disj 1 g hr1).1, hd1⟩
  have h2B_all : ∀ g : d.G_idx, d.K_g g ≠ ⊥ → 2 ≤ finrank K ((d.B_g g).map eZ) := fun g hg => by
    by_contra! hle1
    obtain ⟨τ, hτ_mem, hτ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
    have hητ_ne : η τ ≠ 0 := fun hz => by
      have hc := Fintype.linearIndependent_iff.mp hli_x ![row0 τ ⬝ᵥ z_star, row1 τ ⬝ᵥ z_star]
        (by simpa [η, Fin.sum_univ_two] using hz)
      have hr0 : row0 τ = 0 := by by_contra hne; exact (hnz_zstar g ⟨τ, hτ_mem⟩).1 hne (hc 0)
      have hr1 : row1 τ = 0 := by by_contra hne; exact (hnz_zstar g ⟨τ, hτ_mem⟩).2 hne (hc 1)
      exact hτ_ne (hprops.2.2.2 (Prod.ext (hr0.trans (map_zero row0).symm) (hr1.trans (map_zero row1).symm)))
    have horth_ge2 : 2 ≤ finrank K (coordinateOrthogonal ((d.B_g g).map eZ)) := by
      rw [finrank_coordinateOrthogonal, Fintype.card_fin]; omega
    let H_A : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {alg.U H₁, alg.U H₂}
    have hHA_le2 : finrank K H_A ≤ 2 := by
      have h := finrank_span_le_card (R := K) ({alg.U H₁, alg.U H₂} : Set (Matrix (Fin 3) (Fin 3) K))
      rw [← Set.ncard_eq_toFinset_card'] at h
      exact h.trans ((Set.ncard_insert_le _ _).trans (by simp))
    let W_A : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
      Submodule.span K {M | ∃ ρ ∈ coordinateOrthogonal ((d.B_g g).map eZ), M = vecMulVec (η τ) ρ}
    have hWA_le : W_A ≤ H_A := by
      rw [Submodule.span_le]; rintro _ ⟨ρ, hρ, rfl⟩
      rw [haxis_slice g ⟨τ, hτ_mem⟩ ρ (fun b hb => hρ (eZ b) ⟨b, hb, rfl⟩)]
      exact H_A.add_mem (H_A.smul_mem _ (Submodule.subset_span (by simp))) (H_A.smul_mem _ (Submodule.subset_span (by simp)))
    have hWA_ge2 : 2 ≤ finrank K W_A := by
      let φ : coordinateOrthogonal ((d.B_g g).map eZ) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
        { toFun := fun ρ => vecMulVec (η τ) ρ.1
          map_add' := fun ρ₁ ρ₂ => by ext a b; simp [vecMulVec, mul_add]
          map_smul' := fun c ρ => by ext a b; simp [vecMulVec]; ring }
      have hφ_inj : Function.Injective φ := fun ρ₁ ρ₂ heq => Subtype.ext (by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hητ_ne
        ext j; have := congrFun (congrFun heq i₀) j
        simp only [φ, vecMulVec, Matrix.of_apply] at this
        exact mul_left_cancel₀ hi₀ this)
      have hsub : φ.range ≤ W_A := by
        rintro _ ⟨ρ, rfl⟩; exact Submodule.subset_span ⟨ρ.1, ρ.2, rfl⟩
      have h1 := LinearMap.finrank_range_of_inj hφ_inj
      have h2 := Submodule.finrank_mono hsub
      omega
    have hHA_eq : W_A = H_A := Submodule.eq_of_le_of_finrank_eq hWA_le (by have := Submodule.finrank_mono hWA_le; omega)
    -- Find another active group `g'` with `η τ' ∉ span {η τ}`:
    have hex_g' : ∃ (g' : d.G_idx) (τ' : d.K_g g'), η τ'.1 ∉ Submodule.span K {η τ} := by
      by_contra! hall
      have hF_le1 : finrank K F ≤ 1 := by
        have hle : F ≤ Submodule.span K {η τ} := fun x hx => by
          obtain ⟨s, hs⟩ := hη_surj x hx; rw [← hs, ← d.hproj_sum s, map_sum]
          exact Submodule.sum_mem _ fun g' _ => hall g' (d.proj g' s)
        exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card (R := K) _).trans (by simp))
      omega
    obtain ⟨g', τ', hη'_not⟩ := hex_g'
    have hli_η : LinearIndependent K ![η τ'.1, η τ] := by
      rw [linearIndependent_fin2]; exact ⟨hητ_ne, fun a ha => by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
        exact hη'_not (ha ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))⟩
    obtain ⟨x'_alt2, x'_alt, h_alt1, h_alt0, _, _⟩ := exists_dual_pair_fin3 (η τ'.1) (η τ) hli_η
    have hg'_ne : d.K_g g' ≠ ⊥ := fun hb => hη'_not (by
      have hm : τ'.1 ∈ (⊥ : Submodule K d.S) := hb ▸ τ'.2
      rw [Submodule.mem_bot] at hm; rw [hm, map_zero]; exact Submodule.zero_mem _)
    have hBg'_le2 : finrank K ((d.B_g g').map eZ) ≤ 2 :=
      (Submodule.finrank_map_le _ _).trans (by rw [← d.hr_def g']; exact (hact_pair2 g' hg'_ne).1.le)
    have horth'_pos : 1 ≤ finrank K (coordinateOrthogonal ((d.B_g g').map eZ)) := by
      rw [finrank_coordinateOrthogonal, Fintype.card_fin]; omega
    obtain ⟨ρ₀, hρ0_mem, hρ0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := coordinateOrthogonal ((d.B_g g').map eZ))
      (fun hb => by rw [hb, finrank_bot] at horth'_pos; omega)
    have hkill_H : ∀ M ∈ H_A, x'_alt2 ᵥ* M = 0 := fun M hM => by
      rw [← hHA_eq] at hM
      induction hM using Submodule.span_induction with
      | mem _ h => obtain ⟨ρ, _, rfl⟩ := h; rw [vecMul_vecMulVec_w7, h_alt0, zero_smul]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [Matrix.vecMul_add, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [Matrix.vecMul_smul, ih, smul_zero]
    have hsl' := haxis_slice g' τ' ρ₀ (fun b hb => hρ0_mem (eZ b) ⟨b, hb, rfl⟩)
    have hv0 := congrArg (fun M => x'_alt2 ᵥ* M) hsl'
    rw [vecMul_vecMulVec_w7, h_alt1, one_smul,
      Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul,
      hkill_H _ (Submodule.subset_span (by simp)),
      hkill_H _ (Submodule.subset_span (by simp)), smul_zero, smul_zero, add_zero] at hv0
    exact hρ0_ne hv0
  -- Now build `g₁, g₂, ρ₁, ρ₂, L` for Case 2 exactly as in Case 1:
  have hex_g1 : ∃ (g₁ : d.G_idx) (τ₁ : d.K_g g₁), η τ₁.1 ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := hη_surj x₀ hx₀F
    by_contra! hall0; apply hx₀_ne; rw [← hs₀, ← d.hproj_sum s₀, map_sum]
    exact Finset.sum_eq_zero fun g _ => hall0 g (d.proj g s₀)
  obtain ⟨g₁, τ₁, hη1_ne⟩ := hex_g1
  have hex_g2 : ∃ (g₂ : d.G_idx) (τ₂ : d.K_g g₂), η τ₂.1 ∉ Submodule.span K {η τ₁.1} := by
    by_contra! hall
    have hF_le1 : finrank K F ≤ 1 := by
      have hle : F ≤ Submodule.span K {η τ₁.1} := fun x hx => by
        obtain ⟨s, hs⟩ := hη_surj x hx; rw [← hs, ← d.hproj_sum s, map_sum]
        exact Submodule.sum_mem _ fun g _ => hall g (d.proj g s)
      exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card (R := K) _).trans (by simp))
    omega
  obtain ⟨g₂, τ₂, hη2_notin⟩ := hex_g2
  have hg1_ne : d.K_g g₁ ≠ ⊥ := fun hb => hη1_ne (by
    have hm : τ₁.1 ∈ (⊥ : Submodule K d.S) := hb ▸ τ₁.2; rw [Submodule.mem_bot] at hm; rw [hm, map_zero])
  have hg2_ne : d.K_g g₂ ≠ ⊥ := fun hb => hη2_notin (by
    have hm : τ₂.1 ∈ (⊥ : Submodule K d.S) := hb ▸ τ₂.2; rw [Submodule.mem_bot] at hm; rw [hm, map_zero]; exact Submodule.zero_mem _)
  have hBg1_dim2 : finrank K ((d.B_g g₁).map eZ) = 2 := le_antisymm
    ((Submodule.finrank_map_le _ _).trans (by rw [← d.hr_def g₁]; exact (hact_pair2 g₁ hg1_ne).1.le)) (h2B_all g₁ hg1_ne)
  have hBg2_dim2 : finrank K ((d.B_g g₂).map eZ) = 2 := le_antisymm
    ((Submodule.finrank_map_le _ _).trans (by rw [← d.hr_def g₂]; exact (hact_pair2 g₂ hg2_ne).1.le)) (h2B_all g₂ hg2_ne)
  have horth1_dim1 : finrank K (coordinateOrthogonal ((d.B_g g₁).map eZ)) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hBg1_dim2]
  have horth2_dim1 : finrank K (coordinateOrthogonal ((d.B_g g₂).map eZ)) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hBg2_dim2]
  obtain ⟨ρ₁, hρ1_mem, hρ1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := coordinateOrthogonal ((d.B_g g₁).map eZ))
    (fun hb => by rw [hb, finrank_bot] at horth1_dim1; omega)
  obtain ⟨ρ₂, hρ2_mem, hρ2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := coordinateOrthogonal ((d.B_g g₂).map eZ))
    (fun hb => by rw [hb, finrank_bot] at horth2_dim1; omega)
  let L : Submodule K (Fin 3 → K) := Submodule.span K {ρ₁, ρ₂}
  have hL2 : finrank K L ≤ 2 := by
    have h := finrank_span_le_card (R := K) ({ρ₁, ρ₂} : Set (Fin 3 → K))
    rw [← Set.ncard_eq_toFinset_card'] at h
    exact h.trans ((Set.ncard_insert_le _ _).trans (by simp))
  have h_all_orth_L : ∀ y₀ ∈ coordinateOrthogonal L, alg.U H₁ *ᵥ y₀ = 0 ∧ alg.U H₂ *ᵥ y₀ = 0 := by
    let H_A : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {alg.U H₁, alg.U H₂}
    have hHA_le2 : finrank K H_A ≤ 2 := by
      have h := finrank_span_le_card (R := K) ({alg.U H₁, alg.U H₂} : Set (Matrix (Fin 3) (Fin 3) K))
      rw [← Set.ncard_eq_toFinset_card'] at h
      exact h.trans ((Set.ncard_insert_le _ _).trans (by simp))
    have hm1 : vecMulVec (η τ₁.1) ρ₁ ∈ H_A := by
      have hsl := haxis_slice g₁ τ₁ ρ₁ (fun b hb => hρ1_mem (eZ b) ⟨b, hb, rfl⟩)
      rw [hsl]; exact H_A.add_mem (H_A.smul_mem _ (Submodule.subset_span (by simp))) (H_A.smul_mem _ (Submodule.subset_span (by simp)))
    have hm2 : vecMulVec (η τ₂.1) ρ₂ ∈ H_A := by
      have hsl := haxis_slice g₂ τ₂ ρ₂ (fun b hb => hρ2_mem (eZ b) ⟨b, hb, rfl⟩)
      rw [hsl]; exact H_A.add_mem (H_A.smul_mem _ (Submodule.subset_span (by simp))) (H_A.smul_mem _ (Submodule.subset_span (by simp)))
    have hli_m : LinearIndependent K ![vecMulVec (η τ₁.1) ρ₁, vecMulVec (η τ₂.1) ρ₂] := by
      rw [linearIndependent_fin2]; refine ⟨fun hz => by
        change vecMulVec (η τ₂.1) ρ₂ = 0 at hz
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (show η τ₂.1 ≠ 0 from fun h => hη2_notin (by rw [h]; exact Submodule.zero_mem _))
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hρ2_ne
        exact mul_ne_zero hi hj (congrFun (congrFun hz i) j), fun a ha => ?_⟩
      change a • vecMulVec (η τ₂.1) ρ₂ = vecMulVec (η τ₁.1) ρ₁ at ha
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hρ1_ne
      have hv : ∀ i, a * (η τ₂.1 i * ρ₂ j) = η τ₁.1 i * ρ₁ j := fun i => by
        have := congrFun (congrFun ha i) j; simpa [vecMulVec] using this
      have ha_ne : a ≠ 0 := fun ha0 => by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη1_ne
        have h0 := hv i₀; rw [ha0, zero_mul] at h0; exact mul_ne_zero hi₀ hj h0.symm
      have hρ2j_ne : ρ₂ j ≠ 0 := fun h0 => by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη1_ne
        have h1 := hv i₀; rw [h0, mul_zero, mul_zero] at h1; exact mul_ne_zero hi₀ hj h1.symm
      have hc_eq : ((a * ρ₂ j)⁻¹ * ρ₁ j) • η τ₁.1 = η τ₂.1 := by
        ext i; change ((a * ρ₂ j)⁻¹ * ρ₁ j) * η τ₁.1 i = η τ₂.1 i
        have h1 := hv i
        calc ((a * ρ₂ j)⁻¹ * ρ₁ j) * η τ₁.1 i = (a * ρ₂ j)⁻¹ * (η τ₁.1 i * ρ₁ j) := by ring
          _ = (a * ρ₂ j)⁻¹ * (a * (η τ₂.1 i * ρ₂ j)) := by rw [← h1]
          _ = η τ₂.1 i := by field_simp [ha_ne, hρ2j_ne]
      exact hη2_notin (hc_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hHA_eq : Submodule.span K {vecMulVec (η τ₁.1) ρ₁, vecMulVec (η τ₂.1) ρ₂} = H_A := by
      have hle : Submodule.span K {vecMulVec (η τ₁.1) ρ₁, vecMulVec (η τ₂.1) ρ₂} ≤ H_A :=
        Submodule.span_le.mpr (by rintro M (rfl | h2); exact hm1; rw [Set.mem_singleton_iff.mp h2]; exact hm2)
      have hdm := Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [pair_set_eq_range_w7, finrank_span_eq_card hli_m, Fintype.card_fin] at hdm ⊢; omega)
    intro y₀ hy₀
    have hkill_M : ∀ M ∈ H_A, M *ᵥ y₀ = 0 := fun M hM => by
      rw [← hHA_eq] at hM
      induction hM using Submodule.span_induction with
      | mem _ h =>
        rcases h with rfl | h2
        · rw [mulVec_vecMulVec_w7, show ρ₁ ⬝ᵥ y₀ = 0 from hy₀ ρ₁ (Submodule.subset_span (Set.mem_insert _ _)), zero_smul]
        · rw [Set.mem_singleton_iff.mp h2, mulVec_vecMulVec_w7, show ρ₂ ⬝ᵥ y₀ = 0 from hy₀ ρ₂ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), zero_smul]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [Matrix.add_mulVec, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [Matrix.smul_mulVec, ih, smul_zero]
    exact ⟨hkill_M _ (Submodule.subset_span (by simp)), hkill_M _ (Submodule.subset_span (by simp))⟩
  have hkill_other : ∀ g_ext : {g : d.G_idx // d.K_g g ≠ ⊥}, d.dirs g_ext.1 ∉ L →
      ∀ s_idx : Fin 2, finrank K (↥(⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ g_ext.1),
        ((d.K_g g').map (if s_idx = 0 then row0 else row1) : Submodule K (Fin 3 → K)))) ≤ 1 := by
    intro g_ext hg_notL s_idx
    let evalG : PUnit.{1} → (coordinateOrthogonal L) →ₗ[K] K := fun _ =>
      { toFun := fun y => d.dirs g_ext.1 ⬝ᵥ y.1, map_add' := fun a b => dotProduct_add _ _ _, map_smul' := fun c a => dotProduct_smul c _ _ }
    obtain ⟨y₀_sub, _, hy₀_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
      (⊤ : Submodule K (coordinateOrthogonal L)) evalG fun _ => by
        have hnot_sub : ¬ Submodule.span K ({d.dirs g_ext.1} : Set (Fin 3 → K)) ≤ L := fun hle => hg_notL (hle (Submodule.subset_span rfl))
        have hnot_orth : ¬ coordinateOrthogonal L ≤ coordinateOrthogonal (Submodule.span K {d.dirs g_ext.1}) := fun hle => by
          apply hnot_sub
          have h1 := coordinateOrthogonal_involutive L
          have h2 := coordinateOrthogonal_involutive (Submodule.span K {d.dirs g_ext.1})
          rw [← h1, ← h2]
          exact fun v hv w hw => hv w (hle hw)
        by_contra! hall0
        apply hnot_orth
        intro y₀ hy₀_L w hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hz : d.dirs g_ext.1 ⬝ᵥ y₀ = 0 := Classical.not_not.mp fun hne => hne (hall0 ⟨y₀, hy₀_L⟩ Submodule.mem_top)
        change (c • d.dirs g_ext.1) ⬝ᵥ y₀ = 0
        rw [smul_dotProduct, smul_eq_mul, hz, mul_zero]
    let y₀ := y₀_sub.1
    have hy₀_dir : d.dirs g_ext.1 ⬝ᵥ y₀ ≠ 0 := hy₀_nz PUnit.unit
    have hy₀_H := h_all_orth_L y₀ y₀_sub.2
    let row_s := if s_idx = 0 then row0 else row1
    let z_s := if s_idx = 0 then z₀ else z₁
    let f_s := if s_idx = 0 then f₀ else f₁
    have hLg_single : ∀ (g' : d.G_idx), g' ≠ g_ext.1 → ∀ (τ : d.K_g g'),
        d.L_g g_ext.1 (row_s τ.1) ∈ Submodule.span K {d.L_g g_ext.1 f_s} := fun g' hg' τ => by
      have hslice : vecMulVec y₀ (row_s τ.1) ∈ d.B_g g' ⊔ matricesInto (S := Fin 3) (Submodule.span K {f_s}) := by
        fin_cases s_idx
        · refine ext_row_slice_inclusion_w7 d g' τ (Cnorm τ.1) (hprops.1 τ.1) x'₀ (Submodule.span K {y₀})
            (matricesInto (S := Fin 3) (Submodule.span K {f₀})) ?_ y₀ (Submodule.subset_span rfl)
          intro i hiG w hw
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [hG_split] at hiG
          rcases hiG with (hi0 | hi1) | (rfl | hi2)
          · exact Or.inr (hV_I₀_D0 i hi0)
          · obtain ⟨u, hu⟩ := hI₁_pure i hi1
            change vecMulVec x₁ u = alg.U i at hu
            exact Or.inl (by rw [← hu, vecMul_vecMulVec_w7, h01, zero_smul, zero_dotProduct])
          · exact Or.inl (by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_smul, hy₀_H.1, smul_zero, dotProduct_zero])
          · rw [Set.mem_singleton_iff.mp hi2]
            exact Or.inl (by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_smul, hy₀_H.2, smul_zero, dotProduct_zero])
        · refine ext_row_slice_inclusion_w7 d g' τ (Cnorm τ.1) (hprops.1 τ.1) x'₁ (Submodule.span K {y₀})
            (matricesInto (S := Fin 3) (Submodule.span K {f₁})) ?_ y₀ (Submodule.subset_span rfl)
          intro i hiG w hw
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [hG_split] at hiG
          rcases hiG with (hi0 | hi1) | (rfl | hi2)
          · obtain ⟨u, hu⟩ := hI₀_pure i hi0
            change vecMulVec x₀ u = alg.U i at hu
            exact Or.inl (by rw [← hu, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct])
          · exact Or.inr (hV_I₁_D1 i hi1)
          · exact Or.inl (by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_smul, hy₀_H.1, smul_zero, dotProduct_zero])
          · rw [Set.mem_singleton_iff.mp hi2]
            exact Or.inl (by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_smul, hy₀_H.2, smul_zero, dotProduct_zero])
      obtain ⟨b, hb, M_d, hMd, hbm⟩ := Submodule.mem_sup.mp hslice
      have hP := congrArg (d.P_g g_ext.1) hbm
      rw [map_add, d.hPg_orth g_ext.1 g' hg'.symm b hb, zero_add, d.hPg_factor g_ext.1 y₀ (row_s τ.1)] at hP
      have hMd_span : d.P_g g_ext.1 M_d ∈ Submodule.span K {d.L_g g_ext.1 f_s} := by
        have hM_rows : M_d = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M_d r) := by
          ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
        rw [hM_rows, map_sum]; refine Submodule.sum_mem _ fun r _ => ?_
        have hmr : M_d r ∈ Submodule.span K ({f_s} : Set (Fin 3 → K)) := by
          have h' := (mem_matricesInto _ M_d).mp hMd ⟨Pi.single r 1, rfl⟩
          have heq : M_d.vecMulLinear (Pi.single r 1) = M_d r := by
            ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
          rwa [heq] at h'
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr
        rw [show M_d r = k • f_s from hk.symm]
        have hsc : vecMulVec (Pi.single r (1 : K)) (k • f_s) = vecMulVec (k • Pi.single r 1) f_s := by ext a b; simp [vecMulVec]; ring
        rw [hsc, d.hPg_factor]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hL_in : (d.dirs g_ext.1 ⬝ᵥ y₀) • d.L_g g_ext.1 (row_s τ.1) ∈ Submodule.span K {d.L_g g_ext.1 f_s} := by
        rw [← hP]; exact hMd_span
      simpa [hy₀_dir] using (Submodule.span K {d.L_g g_ext.1 f_s}).smul_mem (d.dirs g_ext.1 ⬝ᵥ y₀)⁻¹ hL_in
    have hfz : f_s ⬝ᵥ z_s = 1 := by fin_cases s_idx <;> simp [f_s, z_s, hf00, hf11]
    let U_other := ⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ g_ext.1), (d.K_g g').map row_s
    have hU_ann : U_other ≤ coordinateHyperplane z_s :=
      iSup_le fun g' => iSup_le fun _ => by rintro _ ⟨τ, _, rfl⟩; fin_cases s_idx <;> [exact hprops.2.1 τ; exact hprops.2.2.1 τ]
    have hU_comap : U_other ≤ (Submodule.span K {d.L_g g_ext.1 f_s}).comap (d.L_g g_ext.1) :=
      iSup_le fun g' => iSup_le fun hg' => by rintro _ ⟨τ, hτ, rfl⟩; exact hLg_single g' (Finset.mem_filter.mp hg').2 ⟨τ, hτ⟩
    let M_full := U_other ⊔ Submodule.span K {f_s}
    have hM_comap : M_full ≤ (Submodule.span K {d.L_g g_ext.1 f_s}).comap (d.L_g g_ext.1) :=
      sup_le hU_comap (Submodule.span_le.mpr (by rintro _ hv; rw [Set.mem_singleton_iff.mp hv]; exact Submodule.subset_span rfl))
    have hM_le2 : finrank K M_full ≤ 2 := by
      let φ := (d.L_g g_ext.1).domRestrict M_full; have hd := φ.finrank_range_add_finrank_ker
      have hrng_le1 : finrank K φ.range ≤ 1 :=
        (Submodule.finrank_mono (by rintro _ ⟨⟨v, hv⟩, rfl⟩; exact hM_comap hv)).trans ((finrank_span_le_card (R := K) _).trans (by simp))
      have hker_le1 : finrank K φ.ker ≤ 1 := by
        have hker_sub : φ.ker.map M_full.subtype ≤ (d.L_g g_ext.1).ker := by rintro _ ⟨y, hky, rfl⟩; exact hky
        have hk_dim : finrank K φ.ker ≤ finrank K (d.L_g g_ext.1).ker :=
          (Submodule.equivMapOfInjective M_full.subtype (Submodule.injective_subtype _) φ.ker).finrank_eq ▸ Submodule.finrank_mono hker_sub
        have hL_d := (d.L_g g_ext.1).finrank_range_add_finrank_ker
        have hrng2 : finrank K (d.L_g g_ext.1).range = 2 := by
          rw [LinearMap.range_eq_top.mpr (d.hLg_surj g_ext.1), finrank_top, ← d.hr_def g_ext.1]
          exact (hact_pair2 g_ext.1 g_ext.2).1
        rw [hrng2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hL_d; omega
      omega
    have hU_disj : U_other ⊓ Submodule.span K {f_s} = ⊥ := by
      rw [eq_bot_iff]; rintro v ⟨hv1, hv2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv2
      have hd : (c • f_s) ⬝ᵥ z_s = 0 := by rw [dotProduct_comm]; exact hU_ann hv1
      rw [smul_dotProduct, smul_eq_mul, hfz, mul_one] at hd; rw [hd, zero_smul]
      exact Submodule.zero_mem _
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq U_other (Submodule.span K {f_s})
    have hf_ne : f_s ≠ 0 := fun hz => by rw [hz, zero_dotProduct] at hfz; exact one_ne_zero hfz.symm
    have hM_le2' : finrank K ↥(U_other ⊔ Submodule.span K {f_s}) ≤ 2 := hM_le2
    rw [hU_disj, finrank_bot, add_zero, finrank_span_singleton hf_ne] at hsup_eq
    change finrank K U_other ≤ 1; omega
  exact ⟨hact_pair2, ⟨L, g₁, g₂, hL2, fun g hg _ => h2B_all g hg,
    fun h1 => by omega, fun _ g hg => h2B_all g hg, fun g hg hgL s_idx => hkill_other ⟨g, hg⟩ hgL s_idx⟩⟩

set_option maxHeartbeats 1500000 in
/-- **Leaf 3 (`p ≤ 6`, `RemainingEightPlaneExteriorSubleaves.p6_exterior_four_groups_excluded`)**:
    Proved directly from `(alg.visibleTestLabels G).ncard ≤ 6` (used both by Leaf 3 and by
    Leaf 2's `m = 2, 3` reductions!). -/
theorem eight_plane_p6_exterior_excluded_core [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv6_le : (alg.visibleTestLabels G).ncard ≤ 6) :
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
  obtain ⟨_, _, hv_eq6, hhid2, A_t, B_t, z_star, hA_T, hB_T, hrA, hrB, _, hT_span,
    hAtomA, hAtomB, _, _, hdisj, huni, hz_ne, hall_z, hvis_kill, hhid_active⟩ :=
    alg.eight_plane_p6_atoms_and_hidden_axis_actual hl F hF G hG8 hGF hv6_le
  obtain ⟨x₀, f₀, hx₀_ne, hf₀_ne, hAt_eq⟩ := rank_one_matrix_eq_vecMulVec_epaux A_t (by rwa [Matrix.finrank_range_mulVecLin])
  obtain ⟨x₁, f₁, hx₁_ne, hf₁_ne, hBt_eq⟩ := rank_one_matrix_eq_vecMulVec_epaux B_t (by rwa [Matrix.finrank_range_mulVecLin])
  subst hAt_eq; subst hBt_eq
  have hx_mem : ∀ (x f : Fin 3 → K), f ≠ 0 → vecMulVec x f ∈ alg.toCoefficients.supportedTests G → x ∈ F := by
    intro x f hf hmem
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hf
    have hcols := alg.supportedTests_columns F G hGF ⟨_, hmem⟩
    have hcol0 : Pi.single c₀ (1 : K) ᵥ* (vecMulVec x f).transpose ∈ F :=
      (mem_matricesInto F _).mp hcols ⟨Pi.single c₀ 1, rfl⟩
    have heq : Pi.single c₀ (1 : K) ᵥ* (vecMulVec x f).transpose = f c₀ • x := by
      ext r; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.transpose_apply, vecMulVec, mul_comm]
    rw [heq] at hcol0
    simpa [smul_smul, inv_mul_cancel₀ hc₀] using F.smul_mem (f c₀)⁻¹ hcol0
  obtain ⟨_, _, _, _, hcol_le2, _⟩ := alg.eight_labels_actual_tests_and_axis hl F hF G hG8 hGF
  have hcol_not1 := alg.eight_plane_shared_image_excluded hl F hF G hG8 hGF
  have hrow2 := alg.six_visible_forces_row_dimension_two hl F hF G hG8 hGF hv6_le
  have hli_x : LinearIndependent K ![x₀, x₁] := by
    rw [linearIndependent_fin2]; refine ⟨hx₁_ne, fun a ha => ?_⟩
    have ha_eq : a • x₁ = x₀ := ha
    have hcol1 : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 1 := by
      have hle : matrixColumnSpan (alg.toCoefficients.supportedTests G) ≤ Submodule.span K {x₁} := by
        refine iSup_le fun C => ?_
        rw [range_vecMulLinear, Submodule.span_le]; rintro _ ⟨s, rfl⟩
        have hCsp : C.1 ∈ Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) :=
          hT_span ▸ C.2
        obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hCsp
        have hcs : C.1.transpose.row s = (u * a * f₀ s + v * f₁ s) • x₁ := by
          ext j; have hj := congrFun (congrFun huv j) s
          have haj : a * x₁ j = x₀ j := congrFun ha_eq j
          simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
            Matrix.transpose_apply, Matrix.row_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
          rw [← hj, ← haj]; ring
        rw [hcs]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have h := finrank_span_le_card (R := K) ({x₁} : Set (Fin 3 → K))
      rw [← Set.ncard_eq_toFinset_card'] at h
      exact (Submodule.finrank_mono hle).trans (h.trans (by simp))
    omega
  have hx₀F : x₀ ∈ F := hx_mem x₀ f₀ hf₀_ne hA_T
  have hx₁F : x₁ ∈ F := hx_mem x₁ f₁ hf₁_ne hB_T
  have hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by rintro v (rfl | hv); exact hx₀F; rw [Set.mem_singleton_iff.mp hv]; exact hx₁F))
      ?_).symm
    rw [pair_set_eq_range_w7, finrank_span_eq_card hli_x, hF]; decide
  have hli_f : LinearIndependent K ![f₀, f₁] := by
    rw [linearIndependent_fin2]; refine ⟨hf₁_ne, fun a ha => ?_⟩
    have ha_eq : a • f₁ = f₀ := ha
    have hle : alg.toCoefficients.supportedTestImage G ≤ Submodule.span K {f₁} := by
      refine iSup_le fun C => ?_
      rw [range_vecMulLinear, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      have hCsp : C.1 ∈ Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) :=
        hT_span ▸ C.2
      obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hCsp
      have hcr : C.1.row r = (u * x₀ r * a + v * x₁ r) • f₁ := by
        ext j; have hj := congrFun (congrFun huv r) j
        have haj : a * f₁ j = f₀ j := congrFun ha_eq j
        simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
          Matrix.row_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [← hj, ← haj]; ring
      rw [hcr]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h := finrank_span_le_card (R := K) ({f₁} : Set (Fin 3 → K))
    rw [← Set.ncard_eq_toFinset_card'] at h
    have := (Submodule.finrank_mono hle).trans (h.trans (by rw [Set.ncard_singleton]))
    omega
  obtain ⟨x'₀, x'₁, h00, h01, h10, h11⟩ := exists_dual_pair_fin3 x₀ x₁ hli_x
  obtain ⟨z₀, z₁, hf00', hf01', hf10', hf11'⟩ := exists_dual_pair_fin3 f₀ f₁ hli_f
  have hf00 : f₀ ⬝ᵥ z₀ = 1 := by rwa [dotProduct_comm]
  have hf01 : f₀ ⬝ᵥ z₁ = 0 := by rwa [dotProduct_comm]
  have hf10 : f₁ ⬝ᵥ z₀ = 0 := by rwa [dotProduct_comm]
  have hf11 : f₁ ⬝ᵥ z₁ = 1 := by rwa [dotProduct_comm]
  have hz₀_ne : z₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf00; exact one_ne_zero hf00.symm
  have hz₁_ne : z₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf11; exact one_ne_zero hf11.symm
  have hf0z : f₀ ⬝ᵥ z_star = 0 := by
    have hz := hall_z (vecMulVec x₀ f₀) hA_T
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx₀_ne
    have hmul := congrFun hz j₀; rw [mulVec_vecMulVec_w7, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hj₀
  have hf1z : f₁ ⬝ᵥ z_star = 0 := by
    have hz := hall_z (vecMulVec x₁ f₁) hB_T
    obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hx₁_ne
    have hmul := congrFun hz j₁; rw [mulVec_vecMulVec_w7, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hj₁
  obtain ⟨f_star, hfs0, hfs1, hfsz⟩ := exists_dual_third_of_axis f₀ f₁ z₀ z₁ z_star hz_ne hf00 hf01 hf10 hf11 hf0z hf1z
  let I₀ : Set I := {i | alg.toCoefficients.gamma (vecMulVec x₀ f₀) i ≠ 0}
  let I₁ : Set I := {i | alg.toCoefficients.gamma (vecMulVec x₁ f₁) i ≠ 0}
  have hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ := by
    rcases hAtomA with ⟨p, s, _, _, hps, hUspan, _, _, _⟩
    have hpx : p ∈ Submodule.span K ({x₀} : Set (Fin 3 → K)) := by
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hf₀_ne
      have hpc : vecMulVec p s *ᵥ Pi.single c₀ (1 : K) = (s c₀) • p := by
        ext a; simp [Matrix.mulVec, vecMulVec, dotProduct, Pi.single_apply, smul_eq_mul, mul_comm]
      have hxc : vecMulVec x₀ f₀ *ᵥ Pi.single c₀ (1 : K) = (f₀ c₀) • x₀ := by
        ext a; simp [Matrix.mulVec, vecMulVec, dotProduct, Pi.single_apply, smul_eq_mul, mul_comm]
      have hs0 : s c₀ ≠ 0 := fun hz => by
        have hv0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M *ᵥ Pi.single c₀ 1) hps
        rw [hpc, hxc, hz, zero_smul] at hv0
        exact hx₀_ne ((smul_eq_zero.mp hv0.symm).resolve_left hc₀)
      refine Submodule.mem_span_singleton.mpr ⟨(s c₀)⁻¹ * f₀ c₀, ?_⟩
      ext a
      have h1 := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M *ᵥ Pi.single c₀ 1) hps) a
      rw [hpc, hxc] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      calc ((s c₀)⁻¹ * f₀ c₀) * x₀ a = (s c₀)⁻¹ * (f₀ c₀ * x₀ a) := by ring
        _ = (s c₀)⁻¹ * (s c₀ * p a) := by rw [← h1]
        _ = p a := by field_simp [hs0]
    intro i hi
    have hiU : alg.U i ∈ fixedColumnSpace (Q := Fin 3) p := by
      rw [← hUspan]; exact Submodule.subset_span ⟨i, hi, rfl⟩
    obtain ⟨u, hu⟩ := hiU
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hpx
    exact ⟨c • u, by change vecMulVec (c • x₀) u = alg.U i at hu; change vecMulVec x₀ (c • u) = alg.U i; rw [← hu]; ext a b; simp only [vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ := by
    rcases hAtomB with ⟨p, s, _, _, hps, hUspan, _, _, _⟩
    have hpx : p ∈ Submodule.span K ({x₁} : Set (Fin 3 → K)) := by
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hf₁_ne
      have hpc : vecMulVec p s *ᵥ Pi.single c₀ (1 : K) = (s c₀) • p := by
        ext a; simp [Matrix.mulVec, vecMulVec, dotProduct, Pi.single_apply, smul_eq_mul, mul_comm]
      have hxc : vecMulVec x₁ f₁ *ᵥ Pi.single c₀ (1 : K) = (f₁ c₀) • x₁ := by
        ext a; simp [Matrix.mulVec, vecMulVec, dotProduct, Pi.single_apply, smul_eq_mul, mul_comm]
      have hs0 : s c₀ ≠ 0 := fun hz => by
        have hv0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M *ᵥ Pi.single c₀ 1) hps
        rw [hpc, hxc, hz, zero_smul] at hv0
        exact hx₁_ne ((smul_eq_zero.mp hv0.symm).resolve_left hc₀)
      refine Submodule.mem_span_singleton.mpr ⟨(s c₀)⁻¹ * f₁ c₀, ?_⟩
      ext a
      have h1 := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M *ᵥ Pi.single c₀ 1) hps) a
      rw [hpc, hxc] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      calc ((s c₀)⁻¹ * f₁ c₀) * x₁ a = (s c₀)⁻¹ * (f₁ c₀ * x₁ a) := by ring
        _ = (s c₀)⁻¹ * (s c₀ * p a) := by rw [← h1]
        _ = p a := by field_simp [hs0]
    intro i hi
    have hiU : alg.U i ∈ fixedColumnSpace (Q := Fin 3) p := by
      rw [← hUspan]; exact Submodule.subset_span ⟨i, hi, rfl⟩
    obtain ⟨u, hu⟩ := hiU
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hpx
    exact ⟨c • u, by change vecMulVec (c • x₁) u = alg.U i at hu; change vecMulVec x₁ (c • u) = alg.U i; rw [← hu]; ext a b; simp only [vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  obtain ⟨H₁, H₂, hHne, hH_eq⟩ := ncard_eq_two_w7 hhid2
  have hH1_G : H₁ ∈ G := (hH_eq ▸ Set.mem_insert H₁ {H₂}).1
  have hH2_G : H₂ ∈ G := (hH_eq ▸ Set.mem_insert_of_mem H₁ (Set.mem_singleton H₂)).1
  have hH1_nvis : H₁ ∉ alg.visibleTestLabels G := (hH_eq ▸ Set.mem_insert H₁ {H₂}).2
  have hH2_nvis : H₂ ∉ alg.visibleTestLabels G := (hH_eq ▸ Set.mem_insert_of_mem H₁ (Set.mem_singleton H₂)).2
  have hG_split : G = I₀ ∪ I₁ ∪ {H₁, H₂} := by
    rw [huni, ← hH_eq, Set.union_diff_cancel (alg.visibleTestLabels_subset G)]
  let D0_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₀})
  let D1_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₁})
  let H_B : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {alg.V H₁, alg.V H₂}
  have hHB_le2 : finrank K H_B ≤ 2 := by
    have h := finrank_span_le_card (R := K) ({alg.V H₁, alg.V H₂} : Set (Matrix (Fin 3) (Fin 3) K))
    rw [← Set.ncard_eq_toFinset_card'] at h
    exact h.trans ((Set.ncard_insert_le _ _).trans (by simp))
  have hD0_b_dim3 : finrank K D0_base = 3 := by
    rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hf₀_ne]
  have hD1_b_dim3 : finrank K D1_base = 3 := by
    rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hf₁_ne]
  let D0_hat := D0_base ⊔ H_B
  let D1_hat := D1_base ⊔ H_B
  have hD0_hat_le5 : finrank K D0_hat ≤ 5 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq D0_base H_B
    change finrank K ↥(D0_base ⊔ H_B) ≤ 5; omega
  have hD1_hat_le5 : finrank K D1_hat ≤ 5 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq D1_base H_B
    change finrank K ↥(D1_base ⊔ H_B) ≤ 5; omega
  have hV_I₀_D0 : ∀ i ∈ I₀, alg.V i ∈ D0_base := fun i hi => by
    rcases hAtomA with ⟨p, s, _, _, hps, _, hVspan, _, _⟩
    have hs_in : s ∈ Submodule.span K ({f₀} : Set (Fin 3 → K)) := by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hx₀_ne
      have hpr : Pi.single r₀ (1 : K) ᵥ* vecMulVec p s = p r₀ • s := by
        ext c; simp [Matrix.vecMul, vecMulVec, dotProduct, Pi.single_apply, smul_eq_mul]
      have hxr : Pi.single r₀ (1 : K) ᵥ* vecMulVec x₀ f₀ = x₀ r₀ • f₀ := by
        ext c; simp [Matrix.vecMul, vecMulVec, dotProduct, Pi.single_apply, smul_eq_mul]
      have hp0 : p r₀ ≠ 0 := fun hz => by
        have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => Pi.single r₀ (1 : K) ᵥ* M) hps
        rw [hpr, hxr, hz, zero_smul] at h1
        exact hf₀_ne ((smul_eq_zero.mp h1.symm).resolve_left hr₀)
      refine Submodule.mem_span_singleton.mpr ⟨(p r₀)⁻¹ * x₀ r₀, ?_⟩
      ext c
      have h1 := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) K => Pi.single r₀ (1 : K) ᵥ* M) hps) c
      rw [hpr, hxr] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      calc ((p r₀)⁻¹ * x₀ r₀) * f₀ c = (p r₀)⁻¹ * (x₀ r₀ * f₀ c) := by ring
        _ = (p r₀)⁻¹ * (p r₀ * s c) := by rw [← h1]
        _ = s c := by field_simp [hp0]
    have hVi_s : (alg.V i).transpose ∈ fixedColumnSpace (Q := Fin 3) s := by
      rw [← hVspan]; exact Submodule.subset_span ⟨i, hi, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs_in
    rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
    have hlin : (alg.V i).vecMulLinear r = ∑ p : Fin 3, r p • alg.V i p := by
      ext q; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    rw [hlin]; refine Submodule.sum_mem _ fun p _ => ?_
    obtain ⟨w', hw'⟩ := hVi_s
    have hrow_p : alg.V i p = (w' p * c) • f₀ := by
      change vecMulVec (c • f₀) w' = (alg.V i).transpose at hw'
      ext q; have hqp := congrFun (congrFun hw' q) p
      simp only [Matrix.transpose_apply, vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hqp ⊢
      rw [← hqp]; ring
    rw [hrow_p, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hV_I₁_D1 : ∀ i ∈ I₁, alg.V i ∈ D1_base := fun i hi => by
    rcases hAtomB with ⟨p, s, _, _, hps, _, hVspan, _, _⟩
    have hs_in : s ∈ Submodule.span K ({f₁} : Set (Fin 3 → K)) := by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hx₁_ne
      have hpr : Pi.single r₀ (1 : K) ᵥ* vecMulVec p s = p r₀ • s := by
        ext c; simp [Matrix.vecMul, vecMulVec, dotProduct, Pi.single_apply, smul_eq_mul]
      have hxr : Pi.single r₀ (1 : K) ᵥ* vecMulVec x₁ f₁ = x₁ r₀ • f₁ := by
        ext c; simp [Matrix.vecMul, vecMulVec, dotProduct, Pi.single_apply, smul_eq_mul]
      have hp0 : p r₀ ≠ 0 := fun hz => by
        have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => Pi.single r₀ (1 : K) ᵥ* M) hps
        rw [hpr, hxr, hz, zero_smul] at h1
        exact hf₁_ne ((smul_eq_zero.mp h1.symm).resolve_left hr₀)
      refine Submodule.mem_span_singleton.mpr ⟨(p r₀)⁻¹ * x₁ r₀, ?_⟩
      ext c
      have h1 := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) K => Pi.single r₀ (1 : K) ᵥ* M) hps) c
      rw [hpr, hxr] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      calc ((p r₀)⁻¹ * x₁ r₀) * f₁ c = (p r₀)⁻¹ * (x₁ r₀ * f₁ c) := by ring
        _ = (p r₀)⁻¹ * (p r₀ * s c) := by rw [← h1]
        _ = s c := by field_simp [hp0]
    have hVi_s : (alg.V i).transpose ∈ fixedColumnSpace (Q := Fin 3) s := by
      rw [← hVspan]; exact Submodule.subset_span ⟨i, hi, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs_in
    rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
    have hlin : (alg.V i).vecMulLinear r = ∑ p : Fin 3, r p • alg.V i p := by
      ext q; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    rw [hlin]; refine Submodule.sum_mem _ fun p _ => ?_
    obtain ⟨w', hw'⟩ := hVi_s
    have hrow_p : alg.V i p = (w' p * c) • f₁ := by
      change vecMulVec (c • f₁) w' = (alg.V i).transpose at hw'
      ext q; have hqp := congrFun (congrFun hw' q) p
      simp only [Matrix.transpose_apply, vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hqp ⊢
      rw [← hqp]; ring
    rw [hrow_p, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G := hT_span.symm.le
  let d := buildEightPlaneRegularExtData alg hl F hF G hG8 hGF
  let Cnorm := extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub
  have hprops := extNormMatrix_props d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let ePair := extNormPairEquiv d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hz₀_ne hz₁_ne
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let row0 : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => x'₀ ᵥ* (Cnorm s).1
      map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
      map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
  let row1 : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => x'₁ ᵥ* (Cnorm s).1
      map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
      map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
  have hrow0_inc : ∀ g : d.G_idx, ∀ y : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row0 y.1) ∈ d.B_g g ⊔ D0_hat := fun g y w => by
    refine ext_row_slice_inclusion_w7 d g y (Cnorm y.1) (hprops.1 y.1) x'₀ ⊤ D0_hat ?_ w Submodule.mem_top
    intro i hiG _ _
    rw [hG_split] at hiG
    rcases hiG with (hi0 | hi1) | (rfl | hi2)
    · exact Or.inr (Submodule.mem_sup_left (hV_I₀_D0 i hi0))
    · obtain ⟨u, hu⟩ := hI₁_pure i hi1
      change vecMulVec x₁ u = alg.U i at hu
      exact Or.inl (by rw [← hu, vecMul_vecMulVec_w7, h01, zero_smul, zero_dotProduct])
    · exact Or.inr (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    · rw [Set.mem_singleton_iff.mp hi2]
      exact Or.inr (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  have hrow1_inc : ∀ g : d.G_idx, ∀ y : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row1 y.1) ∈ d.B_g g ⊔ D1_hat := fun g y w => by
    refine ext_row_slice_inclusion_w7 d g y (Cnorm y.1) (hprops.1 y.1) x'₁ ⊤ D1_hat ?_ w Submodule.mem_top
    intro i hiG _ _
    rw [hG_split] at hiG
    rcases hiG with (hi0 | hi1) | (rfl | hi2)
    · obtain ⟨u, hu⟩ := hI₀_pure i hi0
      change vecMulVec x₀ u = alg.U i at hu
      exact Or.inl (by rw [← hu, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct])
    · exact Or.inr (Submodule.mem_sup_left (hV_I₁_D1 i hi1))
    · exact Or.inr (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    · rw [Set.mem_singleton_iff.mp hi2]
      exact Or.inr (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  have hrow0_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row0) ≤ 1 := fun g =>
    ext_row_proj_dim_le_one (d.K_g g) row0 z₀ f₀ hf00 (fun y => hprops.2.1 y.1)
      (d.B_g g) D0_hat (d.r g) 2 (d.hr_def g).symm hD0_hat_le5 le_sup_left (hrow0_inc g) (by have := d.hr_le3 g; omega)
  have hrow1_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row1) ≤ 1 := fun g =>
    ext_row_proj_dim_le_one (d.K_g g) row1 z₁ f₁ hf11 (fun y => hprops.2.2.1 y.1)
      (d.B_g g) D1_hat (d.r g) 2 (d.hr_def g).symm hD1_hat_le5 le_sup_left (hrow1_inc g) (by have := d.hr_le3 g; omega)
  have hd_le2 : ∀ g : d.G_idx, finrank K (d.K_g g) ≤ 2 := fun g => by
    have hinj : Function.Injective (fun y : d.K_g g => (row0 y.1, row1 y.1)) := fun y₁ y₂ heq =>
      Subtype.ext (hprops.2.2.2 (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
    let ψ : d.K_g g →ₗ[K] ((d.K_g g).map row0 × (d.K_g g).map row1) :=
      { toFun := fun y => (⟨row0 y.1, ⟨y.1, y.2, rfl⟩⟩, ⟨row1 y.1, ⟨y.1, y.2, rfl⟩⟩)
        map_add' := fun _ _ => by ext <;> simp [map_add]
        map_smul' := fun _ _ => by ext <;> simp [map_smul] }
    have hψ_inj : Function.Injective ψ := fun _ _ h => hinj
      (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h)))
    have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Module.finrank_prod] at h1
    have := hrow0_le1 g; have := hrow1_le1 g; omega
  have hr_le2 : ∀ g : d.G_idx, d.r g ≤ 2 :=
    ext_no_full_group_of_d_le_two hl hF hG8 hGF d x₀ x₁ f₀ f₁ z₀ z₁
      hx₀F hx₁F hF_span hf00 hf01 hf10 hf11 hA_T hB_T hd_le2
  let eZ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
    { toFun := fun M => M *ᵥ z_star
      map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ z_star
      map_smul' := fun c M => Matrix.smul_mulVec c M z_star }
  have hD0_eZ : D0_base ≤ eZ.ker := fun M hM => by
    rw [LinearMap.mem_ker]; change M *ᵥ z_star = 0; ext r
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩)
    have hrow : M r = c • f₀ := by
      ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using (congrFun hc j).symm
    change M r ⬝ᵥ z_star = 0; rw [hrow, smul_dotProduct, smul_eq_mul, hf0z, mul_zero]
  have hD1_eZ : D1_base ≤ eZ.ker := fun M hM => by
    rw [LinearMap.mem_ker]; change M *ᵥ z_star = 0; ext r
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩)
    have hrow : M r = c • f₁ := by
      ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using (congrFun hc j).symm
    change M r ⬝ᵥ z_star = 0; rw [hrow, smul_dotProduct, smul_eq_mul, hf1z, mul_zero]
  let β₁ : Fin 3 → K := alg.V H₁ *ᵥ z_star
  let β₂ : Fin 3 → K := alg.V H₂ *ᵥ z_star
  let AxSpan : Submodule K (Fin 3 → K) := Submodule.span K {β₁, β₂}
  have hHB_eZ : H_B.map eZ = AxSpan := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨M, hM, rfl⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hM
      rw [map_add, map_smul, map_smul]
      exact AxSpan.add_mem (AxSpan.smul_mem a (Submodule.subset_span (Set.mem_insert _ _)))
        (AxSpan.smul_mem b (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [Submodule.span_le]; rintro v (rfl | hv)
      · exact ⟨alg.V H₁, Submodule.subset_span (by simp), rfl⟩
      · rw [Set.mem_singleton_iff.mp hv]; exact ⟨alg.V H₂, Submodule.subset_span (by simp), rfl⟩
  have hAx_pos : 1 ≤ finrank K AxSpan := by
    obtain ⟨h, hh_mem, hh_act⟩ := hhid_active
    rw [hH_eq] at hh_mem
    have hmem : alg.V h *ᵥ z_star ∈ AxSpan := by
      rcases hh_mem with rfl | hh2
      · exact Submodule.subset_span (by simp [β₁])
      · rw [Set.mem_singleton_iff.mp hh2]; exact Submodule.subset_span (by simp [β₂])
    have hne : AxSpan ≠ ⊥ := fun hb => hh_act (by rwa [hb, Submodule.mem_bot] at hmem)
    exact Nat.pos_of_ne_zero fun hz => hne (Submodule.finrank_eq_zero.mp hz)
  have hAx_le2 : finrank K AxSpan ≤ 2 := by
    have h := finrank_span_le_card (R := K) ({β₁, β₂} : Set (Fin 3 → K))
    rw [← Set.ncard_eq_toFinset_card'] at h
    exact h.trans ((Set.ncard_insert_le _ _).trans (by simp))
  have hCnorm_eq : ∀ s : d.S, (Cnorm s).1 = vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s) := fun s => by
    have hF' : F ≤ Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := hF_span.le
    have h1 : x₀ ∈ Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := hF' hx₀F
    have h2 : x₁ ∈ Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := hF' hx₁F
    have hli3 : LinearIndependent K ![x'₀, x'₁, d.x₀_orth] := by
      have horth_x0 : d.x₀_orth ⬝ᵥ x₀ = 0 := by rw [dotProduct_comm]; exact d.hx₀_orth_mem x₀ hx₀F
      have horth_x1 : d.x₀_orth ⬝ᵥ x₁ = 0 := by rw [dotProduct_comm]; exact d.hx₀_orth_mem x₁ hx₁F
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc0 : c 0 = 0 := by
        have hd := congrArg (fun v : Fin 3 → K => v ⬝ᵥ x₀) hc
        rw [Fin.sum_univ_three, add_dotProduct, add_dotProduct,
          smul_dotProduct, smul_dotProduct, smul_dotProduct,
          show (![x'₀, x'₁, d.x₀_orth] : Fin 3 → Fin 3 → K) 0 = x'₀ from rfl,
          show (![x'₀, x'₁, d.x₀_orth] : Fin 3 → Fin 3 → K) 1 = x'₁ from rfl,
          show (![x'₀, x'₁, d.x₀_orth] : Fin 3 → Fin 3 → K) 2 = d.x₀_orth from rfl,
          h00, h10, horth_x0, zero_dotProduct] at hd
        simpa using hd
      have hc1 : c 1 = 0 := by
        have hd := congrArg (fun v : Fin 3 → K => v ⬝ᵥ x₁) hc
        rw [Fin.sum_univ_three, add_dotProduct, add_dotProduct,
          smul_dotProduct, smul_dotProduct, smul_dotProduct,
          show (![x'₀, x'₁, d.x₀_orth] : Fin 3 → Fin 3 → K) 0 = x'₀ from rfl,
          show (![x'₀, x'₁, d.x₀_orth] : Fin 3 → Fin 3 → K) 1 = x'₁ from rfl,
          show (![x'₀, x'₁, d.x₀_orth] : Fin 3 → Fin 3 → K) 2 = d.x₀_orth from rfl,
          h01, h11, horth_x1, zero_dotProduct] at hd
        simpa using hd
      have hc2 : c 2 = 0 := by
        have hc' : c 2 • d.x₀_orth = 0 := by simpa [Fin.sum_univ_three, hc0, hc1] using hc
        exact (smul_eq_zero.mp hc').resolve_right d.hx₀_orth_ne
      intro i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]
    have htop3 : Submodule.span K (Set.range ![x'₀, x'₁, d.x₀_orth]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    ext r c
    have h0_eq : x'₀ ᵥ* (Cnorm s).1 = x'₀ ᵥ* (vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s)) := by
      rw [Matrix.vecMul_add, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h00, h01, one_smul, zero_smul, add_zero]; rfl
    have h1_eq : x'₁ ᵥ* (Cnorm s).1 = x'₁ ᵥ* (vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s)) := by
      rw [Matrix.vecMul_add, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h10, h11, zero_smul, one_smul, zero_add]; rfl
    have horth_eq : d.x₀_orth ᵥ* (Cnorm s).1 = d.x₀_orth ᵥ* (vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s)) := by
      rw [(Cnorm s).2, Matrix.vecMul_add, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7,
        dotProduct_comm d.x₀_orth x₀, dotProduct_comm d.x₀_orth x₁,
        show x₀ ⬝ᵥ d.x₀_orth = 0 from d.hx₀_orth_mem x₀ hx₀F,
        show x₁ ⬝ᵥ d.x₀_orth = 0 from d.hx₀_orth_mem x₁ hx₁F, zero_smul, zero_smul, add_zero]
    have hr_mem : Pi.single r (1 : K) ∈ Submodule.span K (Set.range ![x'₀, x'₁, d.x₀_orth]) :=
      htop3 ▸ Submodule.mem_top
    have hall : ∀ v ∈ Submodule.span K (Set.range ![x'₀, x'₁, d.x₀_orth]),
        v ᵥ* (Cnorm s).1 = v ᵥ* (vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s)) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨k, rfl⟩ := h
        fin_cases k <;> [exact h0_eq; exact h1_eq; exact horth_eq]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [Matrix.add_vecMul, Matrix.add_vecMul, ih1, ih2]
      | smul k _ _ ih => rw [Matrix.smul_vecMul, Matrix.smul_vecMul, ih]
    have hv := congrFun (hall (Pi.single r 1) hr_mem) c
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hv
  let η : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => (row0 s ⬝ᵥ z_star) • x₀ + (row1 s ⬝ᵥ z_star) • x₁
      map_add' := fun s₁ s₂ => by simp only [map_add, add_dotProduct, add_smul]; abel
      map_smul' := fun c s => by simp only [map_smul, smul_dotProduct, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hCnorm_z : ∀ s : d.S, (Cnorm s).1 *ᵥ z_star = η s := fun s => by
    rw [hCnorm_eq s, Matrix.add_mulVec, mulVec_vecMulVec_w7, mulVec_vecMulVec_w7]
    rfl
  have hη_surj : ∀ x ∈ F, ∃ s : d.S, η s = x := fun x hx => by
    rw [hF_span] at hx; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨s, hs⟩ := ePair.surjective
      (⟨a • f_star, by change z₀ ⬝ᵥ (a • f_star) = 0; rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hfs0, mul_zero]⟩,
       ⟨b • f_star, by change z₁ ⬝ᵥ (b • f_star) = 0; rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hfs1, mul_zero]⟩)
    have h0 : row0 s = a • f_star := congrArg Subtype.val (congrArg Prod.fst hs)
    have h1 : row1 s = b • f_star := congrArg Subtype.val (congrArg Prod.snd hs)
    refine ⟨s, ?_⟩
    change (row0 s ⬝ᵥ z_star) • x₀ + (row1 s ⬝ᵥ z_star) • x₁ = a • x₀ + b • x₁
    rw [h0, h1, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hfsz, mul_one, mul_one]
  -- Exact hidden-terms axis slice formula whenever `ρ ⊥ (B_g g *ᵥ z_star)`:
  have haxis_slice : ∀ (g : d.G_idx) (τ : d.K_g g) (ρ : Fin 3 → K),
      (∀ b ∈ d.B_g g, (b *ᵥ z_star) ⬝ᵥ ρ = 0) →
      vecMulVec (η τ.1) ρ =
        (((alg.V H₁ *ᵥ z_star) ⬝ᵥ ρ) * trace (alg.W H₁ * (Cnorm τ.1).1)) • alg.U H₁ +
        (((alg.V H₂ *ᵥ z_star) ⬝ᵥ ρ) * trace (alg.W H₂ * (Cnorm τ.1).1)) • alg.U H₂ := by
    intro g τ ρ hBρ
    have hex := alg.rotate.exact_formula (vecMulVec z_star ρ) (Cnorm τ.1).1
    have hlhs : (Cnorm τ.1).1 * vecMulVec z_star ρ = vecMulVec (η τ.1) ρ := by
      rw [matrix_mul_vecMulVec_w7, hCnorm_z]
    rw [hlhs] at hex
    -- Kill all `i ∉ ({H₁, H₂} : Set I)`:
    have hsum_pair : (∑ i : I, (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ.1).1)) • alg.U i) =
        (trace (alg.V H₁ * vecMulVec z_star ρ) * trace (alg.W H₁ * (Cnorm τ.1).1)) • alg.U H₁ +
        (trace (alg.V H₂ * vecMulVec z_star ρ) * trace (alg.W H₂ * (Cnorm τ.1).1)) • alg.U H₂ := by
      have hsub : ∀ i : I, i ≠ H₁ → i ≠ H₂ →
          (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ.1).1)) • alg.U i = 0 := by
        intro i hi1 hi2
        by_cases hiG : i ∈ G
        · by_cases hiV : i ∈ alg.visibleTestLabels G
          · have hVz := hvis_kill i hiV
            rw [trace_mul_vecMulVec_w7, hVz, dotProduct_zero, zero_mul, zero_smul]
          · exfalso; have him : i ∈ G \ alg.visibleTestLabels G := ⟨hiG, hiV⟩
            rw [hH_eq] at him
            rcases him with rfl | h2
            · exact hi1 rfl
            · exact hi2 (Set.mem_singleton_iff.mp h2)
        · by_cases hα : d.α i = d.dirs g
          · have hBi : alg.V i ∈ d.B_g g := by
              rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hiG⟩, hα⟩, rfl⟩
            rw [trace_mul_vecMulVec_w7, dotProduct_comm, hBρ _ hBi, zero_mul, zero_smul]
          · have hsupp := d.hsupp g τ ⟨i, hiG⟩ hα
            have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ.1)) ⟨i, hiG⟩
            rw [d.hq_eval (Cnorm τ.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
            obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
            have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by
              rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
            rw [hdot1] at hsupp
            rw [(mul_eq_zero.mp hsupp).resolve_left hc_nz, mul_zero, zero_smul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ H₁)]
      rw [← Finset.add_sum_erase (Finset.univ.erase H₁) _ (Finset.mem_erase.mpr ⟨hHne.symm, Finset.mem_univ H₂⟩)]
      have hrest0 : ∑ x ∈ (Finset.univ.erase H₁).erase H₂,
          (trace (alg.V x * vecMulVec z_star ρ) * trace (alg.W x * (Cnorm τ.1).1)) • alg.U x = 0 :=
        Finset.sum_eq_zero fun x hx =>
          hsub x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
      rw [hrest0, add_zero]
    rw [hex]; change (∑ i : I, (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ.1).1)) • alg.U i) = _
    rw [hsum_pair, trace_mul_vecMulVec_w7, trace_mul_vecMulVec_w7, dotProduct_comm ρ, dotProduct_comm ρ]
  -- Helper showing any group `g` with `row_s τ ≠ 0` and `row_s τ ⬝ᵥ z_star = 0` gives `3 ≤ finrank ((B_g g ⊔ H_B) ⊓ eZ.ker)`:
  have hvec_expand : ∀ (v : Fin 3 → K),
      v = (v ⬝ᵥ z₀) • f₀ + (v ⬝ᵥ z₁) • f₁ + (v ⬝ᵥ z_star) • f_star := fun v => by
    have hli_z : LinearIndependent K ![z₀, z₁, z_star] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc0 : c 0 = 0 := by
        have hd := congrArg (fun u => f₀ ⬝ᵥ u) hc
        rw [Fin.sum_univ_three, dotProduct_add, dotProduct_add,
          dotProduct_smul, dotProduct_smul, dotProduct_smul,
          show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 0 = z₀ from rfl,
          show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 1 = z₁ from rfl,
          show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 2 = z_star from rfl,
          hf00, hf01, hf0z, dotProduct_zero] at hd
        simpa using hd
      have hc1 : c 1 = 0 := by
        have hd := congrArg (fun u => f₁ ⬝ᵥ u) hc
        rw [Fin.sum_univ_three, dotProduct_add, dotProduct_add,
          dotProduct_smul, dotProduct_smul, dotProduct_smul,
          show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 0 = z₀ from rfl,
          show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 1 = z₁ from rfl,
          show (![z₀, z₁, z_star] : Fin 3 → Fin 3 → K) 2 = z_star from rfl,
          hf10, hf11, hf1z, dotProduct_zero] at hd
        simpa using hd
      have hc2 : c 2 = 0 := by
        have hc' : c 2 • z_star = 0 := by simpa [Fin.sum_univ_three, hc0, hc1] using hc
        exact (smul_eq_zero.mp hc').resolve_right hz_ne
      intro i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]
    have htop_z : Submodule.span K (Set.range ![z₀, z₁, z_star]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli_z, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    let w : Fin 3 → K := (v ⬝ᵥ z₀) • f₀ + (v ⬝ᵥ z₁) • f₁ + (v ⬝ᵥ z_star) • f_star
    have heq_z : ∀ z ∈ Submodule.span K (Set.range ![z₀, z₁, z_star]), v ⬝ᵥ z = w ⬝ᵥ z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨k, rfl⟩ := h
        fin_cases k
        · dsimp [w]; simp only [Matrix.cons_val_zero, add_dotProduct, smul_dotProduct, smul_eq_mul, hf00, hf10, hfs0, mul_one, mul_zero, add_zero]
        · dsimp [w]; simp only [Matrix.cons_val_one, add_dotProduct, smul_dotProduct, smul_eq_mul, hf01, hf11, hfs1, mul_one, mul_zero, zero_add, add_zero]
        · dsimp [w]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf0z, hf1z, hfsz, mul_one, mul_zero, zero_add]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => simp only [dotProduct_add, ih1, ih2]
      | smul r _ _ ih => simp only [dotProduct_smul, smul_eq_mul, ih]
    ext j
    have h1 := heq_z (Pi.single j 1) (htop_z ▸ Submodule.mem_top)
    simpa [w, dotProduct, Pi.single_apply] using h1
  -- Wait: simplify `ext j` of `heq_z`:
  have hvec_expand' : ∀ (v : Fin 3 → K),
      v = (v ⬝ᵥ z₀) • f₀ + (v ⬝ᵥ z₁) • f₁ + (v ⬝ᵥ z_star) • f_star := fun v => by
    have hv := hvec_expand v; exact hv
  have hanti_dim3 : ∀ (g : d.G_idx) (τ : d.K_g g),
      ((row0 τ.1 ≠ 0 ∧ row0 τ.1 ⬝ᵥ z_star = 0) ∨ (row1 τ.1 ≠ 0 ∧ row1 τ.1 ⬝ᵥ z_star = 0)) →
      3 ≤ finrank K ↥((d.B_g g ⊔ H_B) ⊓ eZ.ker) := by
    intro g τ hanti
    let KerZ : Submodule K (Matrix (Fin 3) (Fin 3) K) := (d.B_g g ⊔ H_B) ⊓ eZ.ker
    have hfrom_opp : ∀ (f_opp z_opp : Fin 3 → K) (D_s : Submodule K (Matrix (Fin 3) (Fin 3) K)),
        D_s ≤ eZ.ker →
        (∀ M ∈ D_s, M *ᵥ z_opp = 0) →
        f_opp ⬝ᵥ z_opp = 1 → f_opp ⬝ᵥ z_star = 0 →
        (∀ w : Fin 3 → K, vecMulVec w f_opp ∈ d.B_g g ⊔ D_s ⊔ H_B) →
        3 ≤ finrank K KerZ := by
      intro f_opp z_opp D_s hDs_eZ hDs_opp hf_opp hf_opp_z hinc_opp
      let eOpp : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
        { toFun := fun M => M *ᵥ z_opp
          map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ z_opp
          map_smul' := fun c M => Matrix.smul_mulVec c M z_opp }
      have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ KerZ.map eOpp := fun w _ => by
        have hm := hinc_opp w
        rw [sup_assoc] at hm
        obtain ⟨b, hb, M2, hM2, hbm⟩ := Submodule.mem_sup.mp hm
        obtain ⟨ds, hds, h, hh, hdsh⟩ := Submodule.mem_sup.mp hM2
        have hbh_ker : b + h ∈ eZ.ker := by
          rw [LinearMap.mem_ker]; change (b + h) *ᵥ z_star = 0
          have hwf : vecMulVec w f_opp *ᵥ z_star = 0 := by rw [mulVec_vecMulVec_w7, hf_opp_z, zero_smul]
          have hdsz : ds *ᵥ z_star = 0 := LinearMap.mem_ker.mp (hDs_eZ hds)
          have hsum : vecMulVec w f_opp = (b + h) + ds := by rw [← hbm, ← hdsh]; abel
          have hmul := congrArg (fun M => M *ᵥ z_star) hsum
          rw [hwf, Matrix.add_mulVec, hdsz, add_zero] at hmul
          exact hmul.symm
        have hbh_mem : b + h ∈ KerZ := ⟨Submodule.mem_sup.mpr ⟨b, hb, h, hh, rfl⟩, hbh_ker⟩
        refine ⟨b + h, hbh_mem, ?_⟩
        change (b + h) *ᵥ z_opp = w
        have hwf : vecMulVec w f_opp *ᵥ z_opp = w := by rw [mulVec_vecMulVec_w7, hf_opp, one_smul]
        have hdso : ds *ᵥ z_opp = 0 := hDs_opp ds hds
        have hsum : vecMulVec w f_opp = (b + h) + ds := by rw [← hbm, ← hdsh]; abel
        have hmul := congrArg (fun M => M *ᵥ z_opp) hsum
        rw [hwf, Matrix.add_mulVec, hdso, add_zero] at hmul
        exact hmul.symm
      have hdim_top := Submodule.finrank_mono htop_le
      have hle_dom := Submodule.finrank_map_le eOpp KerZ
      rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_top
      exact hdim_top.trans hle_dom
    rcases hanti with ⟨h0_ne, h0_z⟩ | ⟨h1_ne, h1_z⟩
    · have hexp := hvec_expand' (row0 τ.1)
      have hz0 : row0 τ.1 ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact hprops.2.1 τ.1
      rw [hz0, h0_z, zero_smul, zero_smul, zero_add, add_zero] at hexp
      have hc_ne : row0 τ.1 ⬝ᵥ z₁ ≠ 0 := fun hc0 => h0_ne (by rw [hexp, hc0, zero_smul])
      refine hfrom_opp f₁ z₁ D0_base hD0_eZ (fun M hM => by
        ext r
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩)
        have hrow : M r = c • f₀ := by
          ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using (congrFun hc j).symm
        change M r ⬝ᵥ z₁ = 0; rw [hrow, smul_dotProduct, smul_eq_mul, hf01, mul_zero]) hf11 hf1z (fun w => ?_)
      have hmem := hrow0_inc g τ ((row0 τ.1 ⬝ᵥ z₁)⁻¹ • w)
      have heq : vecMulVec ((row0 τ.1 ⬝ᵥ z₁)⁻¹ • w) (row0 τ.1) = vecMulVec w f₁ := by
        rw [hexp]; ext a b; simp only [vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_dotProduct, smul_eq_mul, hf11, mul_one]; field_simp [hc_ne]
      rw [heq] at hmem; simpa [D0_hat, sup_assoc] using hmem
    · have hexp := hvec_expand' (row1 τ.1)
      have hz1 : row1 τ.1 ⬝ᵥ z₁ = 0 := by rw [dotProduct_comm]; exact hprops.2.2.1 τ.1
      rw [hz1, h1_z, zero_smul, zero_smul, add_zero, add_zero] at hexp
      have hc_ne : row1 τ.1 ⬝ᵥ z₀ ≠ 0 := fun hc0 => h1_ne (by rw [hexp, hc0, zero_smul])
      refine hfrom_opp f₀ z₀ D1_base hD1_eZ (fun M hM => by
        ext r
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩)
        have hrow : M r = c • f₁ := by
          ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using (congrFun hc j).symm
        change M r ⬝ᵥ z₀ = 0; rw [hrow, smul_dotProduct, smul_eq_mul, hf10, mul_zero]) hf00 hf0z (fun w => ?_)
      have hmem := hrow1_inc g τ ((row1 τ.1 ⬝ᵥ z₀)⁻¹ • w)
      have heq : vecMulVec ((row1 τ.1 ⬝ᵥ z₀)⁻¹ • w) (row1 τ.1) = vecMulVec w f₀ := by
        rw [hexp]; ext a b; simp only [vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_dotProduct, smul_eq_mul, hf00, mul_one]; field_simp [hc_ne]
      rw [heq] at hmem; simpa [D1_hat, sup_assoc] using hmem
  -- Also prove helper: if `d.r g = 2` and `finrank (d.K_g g) = 2`, then if `KerZ_g ⊓ D0_base = ⊥` & `KerZ_g ⊓ D1_base = ⊥`
  -- Wait: first show `∀ g : d.G_idx, finrank (d.K_g g) ≤ 1 ∧ (d.K_g g ≠ ⊥ → d.r g = 2)` in BOTH `dim AxSpan = 1` & `dim AxSpan = 2`!
  -- Wait: let's prove `∀ g : d.G_idx, (∃ τ : d.K_g g, η τ.1 ≠ 0) → 2 ≤ finrank ((d.B_g g).map eZ ⊔ AxSpan) ...`
  -- Let's split directly on `hAx_12 : finrank K AxSpan = 1 ∨ finrank K AxSpan = 2`:
  have hact_props :
      (∀ g : d.G_idx, d.K_g g ≠ ⊥ → d.r g = 2 ∧ finrank K (d.K_g g) = 1) ∧
      (∃ (L : Submodule K (Fin 3 → K)) (g₁ g₂ : d.G_idx),
        finrank K L ≤ 2 ∧
        (∀ g : d.G_idx, d.K_g g ≠ ⊥ → (∃ τ : d.K_g g, η τ.1 ≠ 0) → 2 ≤ finrank K ((d.B_g g).map eZ)) ∧
        (finrank K AxSpan = 1 →
          (∃ β : Fin 3 → K, β ≠ 0 ∧ AxSpan = Submodule.span K {β} ∧
            (∃ h ∈ L, h ⬝ᵥ β = 1) ∧
            (∀ g : d.G_idx, d.K_g g ≠ ⊥ → (∀ τ : d.K_g g, η τ.1 = 0) →
              ∃ b ∈ d.B_g g, b *ᵥ z_star = β))) ∧
        (finrank K AxSpan = 2 →
          ∀ g : d.G_idx, d.K_g g ≠ ⊥ → 2 ≤ finrank K ((d.B_g g).map eZ)) ∧
        (∀ g : d.G_idx, d.K_g g ≠ ⊥ → d.dirs g ∉ L →
          (∀ s_idx : Fin 2, finrank K (↥(⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ g),
            ((d.K_g g').map (if s_idx = 0 then row0 else row1) : Submodule K (Fin 3 → K)))) ≤ 1))) := by
    have hactive_group_r2_and_d1_when_eta :
        (∀ g : d.G_idx, (∃ τ : d.K_g g, η τ.1 ≠ 0) → finrank K ↥((d.B_g g).map eZ ⊔ AxSpan) = 3) := by
      intro g ⟨τ, hη_ne⟩
      by_contra hne3
      have hle2 : finrank K ↥((d.B_g g).map eZ ⊔ AxSpan) ≤ 2 := by
        have hm := Submodule.finrank_le ((d.B_g g).map eZ ⊔ AxSpan)
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm; omega
      have horth_pos : 1 ≤ finrank K (coordinateOrthogonal ((d.B_g g).map eZ ⊔ AxSpan)) := by
        rw [finrank_coordinateOrthogonal, Fintype.card_fin]; omega
      obtain ⟨ρ, hρ_mem, hρ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := coordinateOrthogonal ((d.B_g g).map eZ ⊔ AxSpan))
        (fun hb => by rw [hb, finrank_bot] at horth_pos; omega)
      have hBρ : ∀ b ∈ d.B_g g, (b *ᵥ z_star) ⬝ᵥ ρ = 0 := fun b hb =>
        hρ_mem (eZ b) (Submodule.mem_sup_left ⟨b, hb, rfl⟩)
      have h1ρ : (alg.V H₁ *ᵥ z_star) ⬝ᵥ ρ = 0 :=
        hρ_mem β₁ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _)))
      have h2ρ : (alg.V H₂ *ᵥ z_star) ⬝ᵥ ρ = 0 :=
        hρ_mem β₂ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hslice := haxis_slice g τ ρ hBρ
      rw [h1ρ, h2ρ, zero_mul, zero_mul, zero_smul, zero_smul, add_zero] at hslice
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη_ne
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hρ_ne
      have h0 := congrFun (congrFun hslice i₀) j₀
      simp only [vecMulVec, Matrix.of_apply, Matrix.zero_apply] at h0
      exact mul_ne_zero hi₀ hj₀ h0
    -- Split `finrank K AxSpan = 1` vs `finrank K AxSpan = 2`!
    have hAx_cases : finrank K AxSpan = 1 ∨ finrank K AxSpan = 2 := by omega
    rcases hAx_cases with hAx1 | hAx2
    · exact p6_ext_case1_axspan1 alg hl F hF G hG8 hGF hv6_le x₀ f₀ x₁ f₁ x'₀ x'₁ z₀ z₁ f_star z_star I₀ I₁ H₁ H₂ hT_sub d
        hx₀_ne hli_x hx₀F hx₁F hF_span hli_f h00 h01 h10 h11 hf00 hf01 hf10 hf11
        hz₀_ne hz₁_ne hf0z hf1z hfs0 hfs1 hfsz hv_eq6 hdisj huni hI₀_pure hI₁_pure
        hHne hH_eq hH1_G hH2_G hH1_nvis hH2_nvis hG_split hvis_kill
        hHB_le2 hD0_b_dim3 hD1_b_dim3 hV_I₀_D0 hV_I₁_D1 hprops
        hrow0_inc hrow1_inc hrow0_le1 hrow1_le1 hd_le2 hr_le2
        hD0_eZ hD1_eZ hHB_eZ hAx_pos hCnorm_z hη_surj haxis_slice hvec_expand' hanti_dim3
        hactive_group_r2_and_d1_when_eta hAx1
    · exact p6_ext_case2_axspan2 alg hl F hF G hG8 hGF hv6_le x₀ f₀ x₁ f₁ x'₀ x'₁ z₀ z₁ f_star z_star I₀ I₁ H₁ H₂ hT_sub d
        hx₀_ne hli_x hx₀F hx₁F hF_span hli_f h00 h01 h10 h11 hf00 hf01 hf10 hf11
        hz₀_ne hz₁_ne hf0z hf1z hfs0 hfs1 hfsz hv_eq6 hdisj huni hI₀_pure hI₁_pure
        hHne hH_eq hH1_G hH2_G hH1_nvis hH2_nvis hG_split hvis_kill
        hHB_le2 hD0_b_dim3 hD1_b_dim3 hV_I₀_D0 hV_I₁_D1 hprops
        hrow0_inc hrow1_inc hrow0_le1 hrow1_le1 hd_le2 hr_le2
        hD0_eZ hD1_eZ hHB_eZ hAx_pos hCnorm_z hη_surj haxis_slice hvec_expand' hanti_dim3
        hactive_group_r2_and_d1_when_eta hAx2
  -- Shared `W61` finisher from `hact_props`!
  obtain ⟨hact_pair, L, g₁, g₂, hL2, h2B_eta, hAx1_prop, hAx2_prop, hkill_other⟩ := hact_props
  let G_act := {g : d.G_idx // d.K_g g ≠ ⊥}
  have hact_sum4 : (∑ g : d.G_idx, finrank K (d.K_g g)) = 4 := by
    -- Use `hproj_sum` to compute `∑ g, finrank (K_g g) = finrank S = 4`:
    let e_sum : (∀ g : d.G_idx, d.K_g g) ≃ₗ[K] d.S :=
      { toFun := fun f => ∑ g : d.G_idx, (f g).1
        map_add' := fun a b => by simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
        map_smul' := fun c a => by simp only [Pi.smul_apply, Submodule.coe_smul, Finset.smul_sum, RingHom.id_apply]
        invFun := fun s g => d.proj g s
        left_inv := fun f => by
          funext g; apply Subtype.ext; change (d.proj g (∑ h : d.G_idx, (f h).1)).1 = (f g).1
          rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g)]
          have h0 : ∑ h ∈ Finset.univ.erase g, ((d.proj g (f h).1) : d.S) = 0 :=
            Finset.sum_eq_zero fun h hh => by rw [d.hproj_orth g h (Finset.mem_erase.mp hh).1.symm (f h)]; rfl
          rw [Submodule.coe_add, Submodule.coe_sum, h0, add_zero, d.hproj_self g (f g)]
        right_inv := fun s => d.hproj_sum s }
    have hd := e_sum.finrank_eq
    exact (leaf23_pi K d.G_idx (fun g => d.K_g g)).symm.trans (hd.trans d.hS_dim4)
  have hcard4 : Fintype.card G_act = 4 := by
    have hsum_filt : (∑ g : d.G_idx, finrank K (d.K_g g)) =
        (Finset.univ.filter fun g : d.G_idx => d.K_g g ≠ ⊥).card := by
      have heq : (∑ g : d.G_idx, finrank K (d.K_g g)) =
          ∑ g : d.G_idx, if d.K_g g ≠ ⊥ then 1 else 0 := by
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hg : d.K_g g ≠ ⊥
        · simp [hg, (hact_pair g hg).2]
        · simp [hg, not_not.mp hg]
      rw [heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hact_sum4] at hsum_filt
    rw [Fintype.card_subtype]; exact hsum_filt.symm
  have h_ext_le1 : (Finset.univ.filter (fun g : G_act => d.dirs g.1 ∉ L)).card ≤ 1 := by
    by_contra! hgt1
    obtain ⟨gA, hgA, gB, hgB, hgAB⟩ := Finset.one_lt_card.mp hgt1
    have hgA_notL : d.dirs gA.1 ∉ L := (Finset.mem_filter.mp hgA).2
    have hgB_notL : d.dirs gB.1 ∉ L := (Finset.mem_filter.mp hgB).2
    have hgA_ne_gB : gA.1 ≠ gB.1 := fun h => hgAB (Subtype.ext h)
    have hkill_g_other : ∀ g_other : G_act, g_other ≠ gA → g_other ≠ gB → False := fun g_other hneA hneB => by
      have hneA' : g_other.1 ≠ gA.1 := fun h => hneA (Subtype.ext h)
      have hneB' : g_other.1 ≠ gB.1 := fun h => hneB (Subtype.ext h)
      have hboth_0 : ∀ s_idx : Fin 2, (d.K_g g_other.1).map (if s_idx = 0 then row0 else row1) = ⊥ := fun s_idx => by
        let row_s := if s_idx = 0 then row0 else row1
        let z_s := if s_idx = 0 then z₀ else z₁
        let U_A := ⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ gA.1), (d.K_g g').map row_s
        let U_B := ⨆ g' ∈ Finset.univ.filter (fun h : d.G_idx => h ≠ gB.1), (d.K_g g').map row_s
        have hUA_le1 : finrank K U_A ≤ 1 := hkill_other gA.1 gA.2 hgA_notL s_idx
        have hUB_le1 : finrank K U_B ≤ 1 := hkill_other gB.1 gB.2 hgB_notL s_idx
        have hsurj_s : (⨆ g : d.G_idx, (d.K_g g).map row_s) = coordinateHyperplane z_s := by
          refine le_antisymm (iSup_le fun g => by
            rintro _ ⟨τ, _, rfl⟩; fin_cases s_idx <;> [exact hprops.2.1 τ; exact hprops.2.2.1 τ]) fun v hv => by
            obtain ⟨s, hs⟩ : ∃ s : d.S, row_s s = v := by
              fin_cases s_idx
              · obtain ⟨s, hs⟩ := ePair.surjective (⟨v, hv⟩, 0)
                exact ⟨s, congrArg Subtype.val (congrArg Prod.fst hs)⟩
              · obtain ⟨s, hs⟩ := ePair.surjective (0, ⟨v, hv⟩)
                exact ⟨s, congrArg Subtype.val (congrArg Prod.snd hs)⟩
            rw [← hs, ← d.hproj_sum s, map_sum]
            exact Submodule.sum_mem _ fun g _ => Submodule.mem_iSup_of_mem g ⟨(d.proj g s).1, (d.proj g s).2, rfl⟩
        have hdim2 : finrank K (coordinateHyperplane z_s) = 2 := by
          have hz_ne' : z_s ≠ 0 := by fin_cases s_idx <;> [exact hz₀_ne; exact hz₁_ne]
          have hh := finrank_coordinateHyperplane_add_one z_s hz_ne'; rw [Fintype.card_fin] at hh; omega
        have hnot_A : ¬ (d.K_g gA.1).map row_s ≤ U_A := fun hle => by
          have htop : coordinateHyperplane z_s ≤ U_A := by
            rw [← hsurj_s]; refine iSup_le fun g => ?_
            by_cases hga : g = gA.1
            · rw [hga]; exact hle
            · exact le_iSup_of_le g (le_iSup_of_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩) le_rfl)
          have := Submodule.finrank_mono htop; rw [hdim2] at this; omega
        have hnot_B : ¬ (d.K_g gB.1).map row_s ≤ U_B := fun hle => by
          have htop : coordinateHyperplane z_s ≤ U_B := by
            rw [← hsurj_s]; refine iSup_le fun g => ?_
            by_cases hgb : g = gB.1
            · rw [hgb]; exact hle
            · exact le_iSup_of_le g (le_iSup_of_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩) le_rfl)
          have := Submodule.finrank_mono htop; rw [hdim2] at this; omega
        have hA_in_B : (d.K_g gA.1).map row_s ≤ U_B :=
          le_iSup_of_le gA.1 (le_iSup_of_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgA_ne_gB⟩) le_rfl)
        have hA_pos : 1 ≤ finrank K ((d.K_g gA.1).map row_s) :=
          Nat.pos_of_ne_zero fun h0 => hnot_A (by rw [Submodule.finrank_eq_zero.mp h0]; exact bot_le)
        have hle_AB : finrank K ((d.K_g gA.1).map row_s) ≤ finrank K U_B := Submodule.finrank_mono hA_in_B
        have hUB_eq_A : (d.K_g gA.1).map row_s = U_B :=
          Submodule.eq_of_le_of_finrank_eq hA_in_B (by omega)
        have hAB_disj : U_A ⊓ U_B = ⊥ := by
          by_contra hne_bot
          obtain ⟨v, ⟨hvA, hvB⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          have hsp_B : U_B = Submodule.span K {v} :=
            eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hvB hv0
          have hB_le_A : U_B ≤ U_A := by rw [hsp_B, Submodule.span_le]; simpa using hvA
          exact hnot_A (hUB_eq_A ▸ hB_le_A)
        have hoth_le_AB : (d.K_g g_other.1).map row_s ≤ U_A ⊓ U_B := le_inf
          (le_iSup_of_le g_other.1 (le_iSup_of_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneA'⟩) le_rfl))
          (le_iSup_of_le g_other.1 (le_iSup_of_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneB'⟩) le_rfl))
        rw [hAB_disj] at hoth_le_AB; exact le_antisymm hoth_le_AB bot_le
      obtain ⟨τ, hτ_mem, hτ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot g_other.2
      have m0 : row0 τ ∈ (d.K_g g_other.1).map row0 := ⟨τ, hτ_mem, rfl⟩
      have m1 : row1 τ ∈ (d.K_g g_other.1).map row1 := ⟨τ, hτ_mem, rfl⟩
      have hb0 : (d.K_g g_other.1).map row0 = ⊥ := hboth_0 0
      have hb1 : (d.K_g g_other.1).map row1 = ⊥ := hboth_0 1
      rw [hb0, Submodule.mem_bot] at m0; rw [hb1, Submodule.mem_bot] at m1
      exact hτ_ne (hprops.2.2.2 (Prod.ext (m0.trans (map_zero row0).symm) (m1.trans (map_zero row1).symm)))
    have hsub_pair : (Finset.univ : Finset G_act) ⊆ {gA, gB} := fun g _ => by
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hkill_g_other g hnot.1 hnot.2
    have hcard_le2 : Fintype.card G_act ≤ 2 :=
      (Finset.card_le_card hsub_pair).trans ((Finset.card_insert_le gA {gB}).trans (by simp))
    omega
  let α_act : G_act → (Fin 3 → K) := fun g => d.dirs g.1
  let D_dual_act : G_act → Submodule K (Matrix (Fin 3) (Fin 3) K) := fun g => d.D_dual g.1
  let B_dual_act : G_act → Submodule K (Matrix (Fin 3) (Fin 3) K) := fun g => d.B_g g.1
  have hD_dim : ∀ g : G_act, finrank K (D_dual_act g) = 2 := fun g => by
    rw [d.hD_dim g.1, (hact_pair g.1 g.2).1]
  have hD_disj : ∀ S : Finset G_act, finrank K ↥(⨆ g : S, D_dual_act g.1) = ∑ g : S, finrank K (D_dual_act g.1) := by
    intro S
    let S' : Finset d.G_idx := S.image Subtype.val
    have heq_sup : (⨆ g : S, D_dual_act g.1) = ⨆ g : S', d.D_dual g.1 := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun ⟨g, hg⟩ => ?_
        exact le_iSup_of_le ⟨g.1, Finset.mem_image_of_mem _ hg⟩ le_rfl
      · refine iSup_le fun ⟨g, hg⟩ => ?_
        obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hg
        exact le_iSup_of_le ⟨g0, hg0⟩ le_rfl
    have heq_sum : (∑ g : S, finrank K (D_dual_act g.1)) = ∑ g : S', finrank K (d.D_dual g.1) := by
      have h1 : (∑ g : S, finrank K (D_dual_act g.1)) = ∑ g ∈ S, finrank K (d.D_dual g.1) :=
        Finset.sum_coe_sort S (fun g => finrank K (d.D_dual g.1))
      have h2 : (∑ g : S', finrank K (d.D_dual g.1)) = ∑ g ∈ S', finrank K (d.D_dual g) :=
        Finset.sum_coe_sort S' (fun g => finrank K (d.D_dual g))
      rw [h1, h2, Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    rw [heq_sup, heq_sum]; exact d.hD_disj S'
  have hD_in_L : ∀ g : G_act, α_act g ∈ L → ∀ M ∈ D_dual_act g, M.transpose ∈ matricesInto (S := Fin 3) L :=
    fun g hg M hM => d.hD_in_L g.1 L hg M hM
  have h_orth : ∀ g₁ g₂ : G_act, g₁ ≠ g₂ → ∀ M ∈ D_dual_act g₁, ∀ b ∈ B_dual_act g₂, trace (M.transpose * b) = 0 :=
    fun g₁ g₂ hne M hM b hb => d.hD_orth g₁.1 g₂.1 (fun h => hne (Subtype.ext h)) M hM b hb
  by_cases hex_ind : ∀ g : G_act, α_act g ∉ L → 2 ≤ finrank K ((B_dual_act g).map eZ)
  · refine eight_plane_six_independent_null_contradiction hcard4 α_act L hL2 D_dual_act B_dual_act
      hD_dim hD_disj hD_in_L h_ext_le1 h_orth z_star fun g hg => ?_
    have heq_map : ∀ (f : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K)),
        (∀ M, f M = M *ᵥ z_star) → (B_dual_act g).map f = (B_dual_act g).map eZ := fun f hf => by
      ext v; simp only [Submodule.mem_map]; constructor
      · rintro ⟨M, hM, rfl⟩; exact ⟨M, hM, (hf M).symm⟩
      · rintro ⟨M, hM, rfl⟩; exact ⟨M, hM, hf M⟩
    rw [heq_map _ (fun _ => rfl)]
    exact hex_ind g hg
  · push Not at hex_ind
    obtain ⟨g_col, hg_col_notL, hg_col_lt2⟩ := hex_ind
    have hAx1 : finrank K AxSpan = 1 := by
      by_contra hne1
      have hAx2 : finrank K AxSpan = 2 := by omega
      exact (not_le.mpr hg_col_lt2) (hAx2_prop hAx2 g_col.1 g_col.2)
    obtain ⟨β, _, _, hLβ, h_b_ax⟩ := hAx1_prop hAx1
    refine eight_plane_six_collinear_null_contradiction hcard4 α_act L hL2 D_dual_act B_dual_act
      hD_dim hD_disj hD_in_L h_ext_le1 h_orth β z_star hLβ fun g hg => ?_
    have hg_eq : g = g_col := Finset.card_le_one.mp h_ext_le1 g
      (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩) g_col
      (Finset.mem_filter.mpr ⟨Finset.mem_univ g_col, hg_col_notL⟩)
    subst hg_eq
    exact h_b_ax g.1 g.2 fun τ => by
      by_contra hη_ne; exact (not_le.mpr hg_col_lt2) (h2B_eta g.1 g.2 ⟨τ, hη_ne⟩)

end Leaf3SixVisibleExterior

end MMRank.ExactAlgorithm
