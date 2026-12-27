import Cap.W59PlaneCapDimOneAndCommonInputExclusion

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section DoublePlaneNineExclusion

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private lemma finrank_iSup_le_sum_finrank_w60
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

/-- Over `[Infinite K]`, for a `9`-label physical column plane `I_set` (`|J| = 12`) with
    `finrank K (supportedTests I_set) = 3`, `W58`'s `seven_plane_actual_ext_extraction` forces
    `finrank K Q = 3 = finrank K (ker B_J)`, hence **`Q = ker E = ker B_J`** (`rk(E) = 9`,
    `D_y`-invariant `ker B_J`). -/
theorem double_plane_nine_ext_ker_eq_B_ker [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (hI9 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 9)
    (hT3 : finrank K (alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) = 3) :
    let I_set : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
    let J : Set I := I_setᶜ
    ∃ (α : I → (Fin 3 → K)) (y₀ : Fin 3 → K),
      (∀ j ∈ J, α j ⬝ᵥ y₀ = 1) ∧
      finrank K (sevenPlaneMapB alg J).ker = 3 ∧
      (sevenPlaneExtMapE alg α J).ker = (sevenPlaneMapB alg J).ker ∧
      (∀ y : Fin 3 → K, ∀ s ∈ (sevenPlaneMapB alg J).ker,
        sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ (sevenPlaneMapB alg J).ker) := by
  let I_set : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := I_setᶜ
  obtain ⟨α, y₀, hy₀, hB9, Q, hQ_le, hsumQ⟩ := alg.seven_plane_actual_ext_extraction F hF
  have hQ3 : finrank K Q = 3 := by
    change finrank K Q + finrank K _ = 6 at hsumQ; rw [hT3] at hsumQ; omega
  have hJcard_set : J.ncard = 12 := by
    have hs : I_set.ncard + J.ncard = Fintype.card I := by
      simpa [I_set, J] using Set.ncard_add_ncard_compl I_set
    rw [hI9, hl] at hs; omega
  have hJcard : Fintype.card J = 12 := by rw [Set.fintypeCard_eq_ncard, hJcard_set]
  have hdimB := (sevenPlaneMapB alg J).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, hJcard, hB9] at hdimB
  have hKB3 : finrank K (sevenPlaneMapB alg J).ker = 3 := by omega
  have hker_le : (sevenPlaneExtMapE alg α J).ker ≤ (sevenPlaneMapB alg J).ker :=
    seven_plane_ext_kernel_le_B_kernel alg α J y₀ hy₀
  have hmono1 : 3 ≤ finrank K (sevenPlaneExtMapE alg α J).ker := by
    have h1 : finrank K Q ≤ finrank K (sevenPlaneExtMapE alg α J).ker := by
      convert Submodule.finrank_mono hQ_le
    omega
  have hmono2 : finrank K (sevenPlaneExtMapE alg α J).ker ≤ 3 := by
    have h2 := Submodule.finrank_mono hker_le; omega
  have hker_eq : (sevenPlaneExtMapE alg α J).ker = (sevenPlaneMapB alg J).ker :=
    Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
  have hinv : ∀ y : Fin 3 → K, ∀ s ∈ (sevenPlaneMapB alg J).ker,
      sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ (sevenPlaneMapB alg J).ker := by
    intro y s hs
    rw [← hker_eq] at hs
    exact (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J s).mp hs y
  exact ⟨α, y₀, hy₀, hKB3, hker_eq, hinv⟩

/-- Arbitrary-`[Field K]` one-sided `3 × 4` spectral-group saturation (`double_plane_exclusion.md` §2):
    when `Q_out` (`finrank = 3`) splits across `α`-groups `Q_g : G_idx → Submodule K Q_out` with
    each label `j ∈ J` mapping to `c_j ∈ Q_{grp j}`, `P_out ≤ Q_out` (`finrank = 2`),
    `P_out.map (proj g) ≠ ⊥ ⇒ (r g, d g, g_card g) = (3, 1, 4)`, `P_out.map (proj g) = ⊥ ⇒ d g ≤ 1`,
    and `5 ≤ {j : J | c_j ∉ P_out}.ncard`, then **all three** active groups satisfy
    `P_out.map (proj g) ≠ ⊥` and `(r g, d g, g_card g) = (3, 1, 4)`. -/
theorem double_plane_nine_one_sided_three_four_groups
    {J G_idx Q_out : Type*} [Fintype J] [Fintype G_idx]
    [AddCommGroup Q_out] [Module K Q_out] [Module.Finite K Q_out]
    (hQ3 : finrank K Q_out = 3)
    (P_out : Submodule K Q_out) (hP2 : finrank K P_out = 2)
    (Q_g : G_idx → Submodule K Q_out) (proj : ∀ g : G_idx, Q_out →ₗ[K] Q_g g)
    (hproj_sum : ∀ q : Q_out, (∑ g : G_idx, (proj g q : Q_out)) = q)
    (hproj_self : ∀ (g : G_idx) (y : Q_g g), proj g y.1 = y)
    (hproj_orth : ∀ (g h : G_idx), g ≠ h → ∀ (y : Q_g h), proj g y.1 = 0)
    (grp : J → G_idx) (c_out : J → Q_out)
    (hc_mem : ∀ j : J, c_out j ∈ Q_g (grp j))
    (r : G_idx → ℕ) (hr_le3 : ∀ g, r g ≤ 3)
    (hsize : ∀ g : G_idx, (Finset.univ.filter (fun j : J => grp j = g)).card = r g + finrank K (Q_g g))
    (hP_nonvanish : ∀ g, P_out.map (proj g) ≠ ⊥ → r g = 3 ∧ finrank K (Q_g g) = 1)
    (hP_vanish : ∀ g, P_out.map (proj g) = ⊥ → finrank K (Q_g g) ≤ 1)
    (hchi5 : 5 ≤ {j : J | c_out j ∉ P_out}.ncard) :
    let act := Finset.univ.filter (fun g : G_idx => 0 < finrank K (Q_g g))
    act.card = 3 ∧ ∀ g ∈ act,
      P_out.map (proj g) ≠ ⊥ ∧ r g = 3 ∧ finrank K (Q_g g) = 1 ∧
      (Finset.univ.filter (fun j : J => grp j = g)).card = 4 := by
  classical
  let d : G_idx → ℕ := fun g => finrank K (Q_g g)
  have hd_le1 : ∀ g, d g ≤ 1 := by
    intro g
    by_cases hp : P_out.map (proj g) = ⊥
    · exact hP_vanish g hp
    · exact (hP_nonvanish g hp).2.le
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
      · intro h _ hne
        rw [hproj_orth g h hne.symm (y h)]
      · intro hm; exact False.elim (hm (Finset.mem_univ g))
  have hd_sum : (∑ g : G_idx, d g) = 3 := by
    have heq := (LinearEquiv.ofBijective splitQ hsplit_bij).finrank_eq
    rw [Module.finrank_pi_fintype, hQ3] at heq
    exact heq.symm
  let act := Finset.univ.filter (fun g : G_idx => 0 < d g)
  have hsum_act : (∑ g ∈ act, d g) = 3 := by
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => 0 < d g) d).symm
    have hz : (∑ g ∈ Finset.univ.filter (fun g => ¬ 0 < d g), d g) = 0 := by
      apply Finset.sum_eq_zero; intro g hg
      have h0 : ¬ 0 < d g := (Finset.mem_filter.mp hg).2; omega
    rw [hd_sum, hz, add_zero] at hsp
    exact hsp.symm
  have hle_card : (∑ g ∈ act, d g) ≤ act.card := by
    have h1 : (∑ g ∈ act, d g) ≤ ∑ _g ∈ act, 1 := Finset.sum_le_sum (fun g _ => hd_le1 g)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h1
  have hge_card : act.card ≤ (∑ g ∈ act, d g) := by
    have h1 : (∑ _g ∈ act, 1) ≤ ∑ g ∈ act, d g :=
      Finset.sum_le_sum (fun g hg => (Finset.mem_filter.mp hg).2)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h1
  have hcard3 : act.card = 3 := by omega
  have hd1_act : ∀ g ∈ act, d g = 1 := by
    intro g hg
    have hpos : 0 < d g := (Finset.mem_filter.mp hg).2
    have hle := hd_le1 g
    omega
  have hP_all_act : ∀ g ∈ act, P_out.map (proj g) ≠ ⊥ := by
    intro g₀ hg₀ hp₀
    let S := act \ {g₀}
    let W_S : Submodule K Q_out := ⨆ g ∈ S, Q_g g
    have hP_le_WS : P_out ≤ W_S := by
      intro p hp
      rw [← hproj_sum p]
      apply Submodule.sum_mem
      intro g _
      by_cases hgS : g ∈ S
      · exact (le_biSup Q_g hgS) (proj g p).2
      · have hp0 : (proj g p : Q_out) = 0 := by
          by_cases hg_act : g ∈ act
          · have hgg₀ : g = g₀ := by
              by_contra hne
              exact hgS (Finset.mem_sdiff.mpr ⟨hg_act, Finset.notMem_singleton.mpr hne⟩)
            rw [hgg₀]
            have hmem_bot : proj g₀ p ∈ P_out.map (proj g₀) := ⟨p, hp, rfl⟩
            rw [hp₀, Submodule.mem_bot] at hmem_bot
            exact congrArg Subtype.val hmem_bot
          · have hd0 : d g = 0 := by
              have hnot : ¬ 0 < d g := fun hpos =>
                hg_act (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hpos⟩)
              omega
            have hbot : Q_g g = ⊥ := Submodule.finrank_eq_zero.mp hd0
            exact (Submodule.mem_bot K).mp (hbot ▸ (proj g p).2)
        rw [hp0]
        exact Submodule.zero_mem W_S
    have hWS_dim : finrank K W_S ≤ 2 := by
      have hbi : W_S = ⨆ g : S, Q_g g.1 := by
        apply le_antisymm
        · exact iSup₂_le (fun g hg => le_iSup (fun x : S => Q_g x.1) ⟨g, hg⟩)
        · exact iSup_le (fun g => le_biSup Q_g g.2)
      rw [hbi]
      have hle_sum : finrank K ↥(⨆ g : S, Q_g g.1) ≤ ∑ g : S, finrank K (Q_g g.1) :=
        finrank_iSup_le_sum_finrank_w60 (fun g : S => Q_g g.1)
      have hsum_S : (∑ g : S, finrank K (Q_g g.1)) = 2 := by
        have heq1 : (∑ g : S, d g.1) = ∑ _g : S, 1 :=
          Finset.sum_congr rfl (fun g _ => hd1_act g.1 (Finset.sdiff_subset g.2))
        rw [heq1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hg₀), hcard3,
          Finset.card_singleton]
      exact hle_sum.trans hsum_S.le
    have hmono_P : finrank K P_out ≤ finrank K W_S := Submodule.finrank_mono hP_le_WS
    have hP_eq_WS : P_out = W_S := Submodule.eq_of_le_of_finrank_eq hP_le_WS (by omega)
    have hchi_sub : {j : J | c_out j ∉ P_out} ⊆
        ((Finset.univ.filter (fun j : J => grp j = g₀) : Finset J) : Set J) := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hne
      apply hj
      rw [hP_eq_WS]
      by_cases hact : grp j ∈ act
      · have hS : grp j ∈ S := Finset.mem_sdiff.mpr ⟨hact, Finset.notMem_singleton.mpr hne⟩
        exact (le_biSup Q_g hS) (hc_mem j)
      · have hd0 : d (grp j) = 0 := by
          have hnot : ¬ 0 < d (grp j) := fun hpos =>
            hact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
          omega
        have hbot : Q_g (grp j) = ⊥ := Submodule.finrank_eq_zero.mp hd0
        have hc0 : c_out j = 0 := (Submodule.mem_bot K).mp (hbot ▸ hc_mem j)
        rw [hc0]
        exact Submodule.zero_mem W_S
    have hd_g0 : finrank K (Q_g g₀) = 1 := hd1_act g₀ hg₀
    have h_le : r g₀ ≤ 3 := hr_le3 g₀
    have hcard_le4 : {j : J | c_out j ∉ P_out}.ncard ≤ 4 :=
      (Set.ncard_le_ncard hchi_sub (Set.toFinite _)).trans (by
        rw [Set.ncard_coe_finset, hsize g₀, hd_g0]; omega)
    omega
  refine ⟨hcard3, fun g hg => ?_⟩
  have hPne := hP_all_act g hg
  have ⟨hr3, hd1⟩ := hP_nonvanish g hPne
  have hsz := hsize g
  rw [hr3, hd1] at hsz
  exact ⟨hPne, hr3, hd1, hsz⟩

/-- Arbitrary-`[Field K]` bipartite incompatibility (`double_plane_exclusion.md` §3):
    on any `4`-element α-group `g₀`, if `k : g₀ → K` is everywhere nonzero (`∀ j, k j ≠ 0`),
    `∑ j, k j • β (h j) = 0`, `h : g₀ → Fin 3` is surjective (`∀ c, ∃ j, h j = c`), and
    `β : Fin 3 → (Fin 3 → K)` is linearly independent, then every `c : Fin 3` must appear at least
    twice in `g₀`, yielding `6 ≤ Fintype.card g₀ = 4`, `False`! -/
theorem double_plane_nine_bipartite_incompatible
    {g₀ : Type*} [Fintype g₀] (hg₀ : Fintype.card g₀ = 4)
    (k : g₀ → K) (hk : ∀ j, k j ≠ 0)
    (h : g₀ → Fin 3) (hsurj : Function.Surjective h)
    (β : Fin 3 → (Fin 3 → K)) (hβ_li : LinearIndependent K β)
    (hrel : (∑ j : g₀, k j • β (h j)) = 0) :
    False := by
  classical
  have hcoeff_sum : ∀ c : Fin 3, (∑ j ∈ Finset.univ.filter (fun j : g₀ => h j = c), k j) = 0 := by
    have hsum : (∑ c : Fin 3,
        (∑ j ∈ Finset.univ.filter (fun j : g₀ => h j = c), k j) • β c) = 0 := by
      have h1 : (∑ j : g₀, k j • β (h j)) =
          ∑ c : Fin 3, (∑ j ∈ Finset.univ.filter (fun j : g₀ => h j = c), k j) • β c := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 3)))
          (fun j _ => Finset.mem_univ (h j)) (fun j => k j • β (h j))]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [(Finset.mem_filter.mp hj).2]
      rw [← h1, hrel]
    exact (Fintype.linearIndependent_iff.mp hβ_li) _ hsum
  have hcard_ge2 : ∀ c : Fin 3, 2 ≤ (Finset.univ.filter (fun j : g₀ => h j = c)).card := by
    intro c
    obtain ⟨j₀, hj₀⟩ := hsurj c
    have hpos : 0 < (Finset.univ.filter (fun j : g₀ => h j = c)).card :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    by_contra hlt
    have h1 : (Finset.univ.filter (fun j : g₀ => h j = c)).card = 1 := by omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp h1
    have hzc := hcoeff_sum c
    rw [hj₁, Finset.sum_singleton] at hzc
    exact hk j₁ hzc
  have htot : (∑ c : Fin 3, (Finset.univ.filter (fun j : g₀ => h j = c)).card) = Fintype.card g₀ := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset g₀))
      (t := (Finset.univ : Finset (Fin 3))) (f := h) (fun j _ => Finset.mem_univ (h j))
    rw [Finset.card_univ] at hfib
    exact hfib.symm
  have hge6 : 6 ≤ Fintype.card g₀ := by
    have h1 : (∑ _c : Fin 3, 2) ≤ ∑ c : Fin 3, (Finset.univ.filter (fun j : g₀ => h j = c)).card :=
      Finset.sum_le_sum (fun c _ => hcard_ge2 c)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, htot] at h1
    omega
  omega

/-- Over `[Infinite K]`, packages the complete `double_plane_exclusion.md` `9`-label double-plane
    contradiction on `MMRank.ExactAlgorithm`: wires `double_plane_nine_ext_ker_eq_B_ker`
    (`Q = ker E = ker B_J`, automatic `D_y`-invariance) + `W56`'s
    `seven_plane_diag_invariance_spectral_split` + `double_plane_nine_one_sided_three_four_groups`
    + `double_plane_nine_bipartite_incompatible`. -/
theorem double_plane_nine_excluded [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (hI9 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 9)
    (hT3 : finrank K (alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) = 3)
    (hsplit_data :
      let I_set : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
      let J : Set I := I_setᶜ
      ∀ (α : I → Fin 3 → K) (y₀ : Fin 3 → K),
        (∀ j ∈ J, α j ⬝ᵥ y₀ = 1) →
        finrank K (sevenPlaneMapB alg J).ker = 3 →
        (∀ y : Fin 3 → K, ∀ s ∈ (sevenPlaneMapB alg J).ker,
          sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ (sevenPlaneMapB alg J).ker) →
        ∀ (G_idx : Type uK) [Fintype G_idx] (dirs : G_idx → Fin 3 → K)
          (K_g : G_idx → Submodule K (sevenPlaneMapB alg J).ker)
          (proj : ∀ g : G_idx, (sevenPlaneMapB alg J).ker →ₗ[K] K_g g),
          (∀ (g : G_idx) (y : K_g g) (j : J), α j.1 ≠ dirs g → (y.1 : J → K) j = 0) →
          (∀ s, (∑ g, (proj g s : (sevenPlaneMapB alg J).ker)) = s) →
          (∀ (g : G_idx) (y : K_g g), proj g y.1 = y) →
          (∀ (g h : G_idx), g ≠ h → ∀ (y : K_g h), proj g y.1 = 0) →
          ∃ (Q_out : Type uK) (_ : AddCommGroup Q_out) (_ : Module K Q_out) (_ : Module.Finite K Q_out)
            (_ : finrank K Q_out = 3)
            (P_out : Submodule K Q_out) (_ : finrank K P_out = 2)
            (Q_g : G_idx → Submodule K Q_out) (proj_out : ∀ g : G_idx, Q_out →ₗ[K] Q_g g),
            (∀ q, (∑ g, (proj_out g q : Q_out)) = q) ∧ (∀ (g : G_idx) (y : Q_g g), proj_out g y.1 = y) ∧
            (∀ (g h : G_idx), g ≠ h → ∀ (y : Q_g h), proj_out g y.1 = 0) ∧
            ∃ (grp : J → G_idx) (c_out : J → Q_out), (∀ j, c_out j ∈ Q_g (grp j)) ∧
              ∃ r : G_idx → ℕ, (∀ g, r g ≤ 3) ∧
                (∀ g, (Finset.univ.filter (fun j : J => grp j = g)).card = r g + finrank K (Q_g g)) ∧
                (∀ g, P_out.map (proj_out g) ≠ ⊥ → r g = 3 ∧ finrank K (Q_g g) = 1) ∧
                (∀ g, P_out.map (proj_out g) = ⊥ → finrank K (Q_g g) ≤ 1) ∧ 5 ≤ {j : J | c_out j ∉ P_out}.ncard ∧
                ∀ g₀ : G_idx, (Finset.univ.filter (fun j : J => grp j = g₀)).card = 4 →
                  ∃ (k : {j : J // grp j = g₀} → K) (_ : ∀ j, k j ≠ 0) (h : {j : J // grp j = g₀} → Fin 3)
                    (_ : Function.Surjective h) (β : Fin 3 → Fin 3 → K) (_ : LinearIndependent K β),
                    (∑ j, k j • β (h j)) = 0) :
    False := by
  let I_set : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := I_setᶜ
  obtain ⟨α, y₀, hy₀, hKB3, _, hinv⟩ := alg.double_plane_nine_ext_ker_eq_B_ker hl F hF hI9 hT3
  obtain ⟨G_idx, _, dirs, K_g, proj, _, hsupp, hsum, hself, horth⟩ :=
    seven_plane_diag_invariance_spectral_split (fun j : J => α j.1) (sevenPlaneMapB alg J).ker hinv
  obtain ⟨Q_out, _, _, _, hQ3, P_out, hP2, Q_g, proj_out, hpsum, hpself, hporth,
    grp, c_out, hcmem, r, hr_le3, hsize, hPn, hPv, hchi5, hbip⟩ :=
    hsplit_data α y₀ hy₀ hKB3 hinv G_idx dirs K_g proj hsupp hsum hself horth
  obtain ⟨hcard3, hact⟩ := double_plane_nine_one_sided_three_four_groups hQ3 P_out hP2 Q_g proj_out
    hpsum hpself hporth grp c_out hcmem r hr_le3 hsize hPn hPv hchi5
  have hne : (Finset.univ.filter (fun g : G_idx => 0 < finrank K (Q_g g))).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨g₀, hg₀⟩ := hne
  have hg₀_4 := (hact g₀ hg₀).2.2.2
  obtain ⟨k, hk, h, hsurj, β, hβ_li, hrel⟩ := hbip g₀ hg₀_4
  have hcard_g₀ : Fintype.card {j : J // grp j = g₀} = 4 := by
    rw [Fintype.card_subtype]; exact hg₀_4
  exact double_plane_nine_bipartite_incompatible hcard_g₀ k hk h hsurj β hβ_li hrel
end DoublePlaneNineExclusion
section AdjacentPlanesEightExclusion

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Over `[Infinite K]`, for an `8`-label physical column plane `I_set` (`|J| = 13`),
    `W58` gives `dim (supportedTests I_set) = 2`, `finrank ker B_J = 4`, and `finrank Q = 4`,
    forcing **`Q = ker E = ker B_J`** (`D_y`-invariant `ker B_J`) automatically! -/
theorem adjacent_planes_eight_ext_ker_eq_B_ker [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (hI8 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 8) :
    let I_set : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
    let J : Set I := I_setᶜ
    ∃ (α : I → (Fin 3 → K)) (y₀ : Fin 3 → K),
      (∀ j ∈ J, α j ⬝ᵥ y₀ = 1) ∧
      finrank K (sevenPlaneMapB alg J).ker = 4 ∧
      (sevenPlaneExtMapE alg α J).ker = (sevenPlaneMapB alg J).ker ∧
      (∀ y : Fin 3 → K, ∀ s ∈ (sevenPlaneMapB alg J).ker,
        sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ (sevenPlaneMapB alg J).ker) := by
  let I_set : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := I_setᶜ
  have hT2 := alg.plane_supportedTests_dim_eq_two_of_card_eq_eight hl F hF I_set hI8 (fun _ hi => hi)
  obtain ⟨α, y₀, hy₀, hB9, Q, hQ_le, hsumQ⟩ := alg.seven_plane_actual_ext_extraction F hF
  have hQ4 : finrank K Q = 4 := by
    change finrank K Q + finrank K _ = 6 at hsumQ; rw [hT2] at hsumQ; omega
  have hJcard_set : J.ncard = 13 := by
    have hs : I_set.ncard + J.ncard = Fintype.card I := by
      simpa [I_set, J] using Set.ncard_add_ncard_compl I_set
    rw [hI8, hl] at hs; omega
  have hJcard : Fintype.card J = 13 := by rw [Set.fintypeCard_eq_ncard, hJcard_set]
  have hdimB := (sevenPlaneMapB alg J).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, hJcard, hB9] at hdimB
  have hKB4 : finrank K (sevenPlaneMapB alg J).ker = 4 := by omega
  have hker_le : (sevenPlaneExtMapE alg α J).ker ≤ (sevenPlaneMapB alg J).ker :=
    seven_plane_ext_kernel_le_B_kernel alg α J y₀ hy₀
  have hmono1 : 4 ≤ finrank K (sevenPlaneExtMapE alg α J).ker := by
    rw [← hQ4]; exact Submodule.finrank_mono hQ_le
  have hmono2 : finrank K (sevenPlaneExtMapE alg α J).ker ≤ 4 := by
    rw [← hKB4]; exact Submodule.finrank_mono hker_le
  have hker_eq : (sevenPlaneExtMapE alg α J).ker = (sevenPlaneMapB alg J).ker :=
    Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
  have hinv : ∀ y : Fin 3 → K, ∀ s ∈ (sevenPlaneMapB alg J).ker,
      sevenPlaneDiagOp (fun j : J => α j.1) y s ∈ (sevenPlaneMapB alg J).ker := by
    intro y s hs
    rw [← hker_eq] at hs
    exact (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J s).mp hs y
  exact ⟨α, y₀, hy₀, hKB4, hker_eq, hinv⟩

/-- Arbitrary-`[Field K]` `double_plane_exclusion.md` §2 lines 56–62 (`8`-label adjacent-plane
    exclusion): on `Q_out = P_out ⊕ H₂` (`finrank Q_out = 4, finrank P_out = 2`) with
    `∑ g, r g ≤ 9`, `P_out.map (proj g) ≠ ⊥ ⇒ (r g = 3 ∧ d g = 1 ∧ |g| = 4)`, and
    `P_out.map (proj g) = ⊥ → 0 < d g → 1 ≤ r g`:
    - `3` groups with `P_out.map (proj g) ≠ ⊥` exhaust `∑ r g = 9`, forcing all other `d g = 0`
      and hence `finrank Q_out = 3 < 4`;
    - `≤ 2` such groups force `2` groups covering `P_out` (`2 * 4 = 8` disjoint labels) into the
      `≤ 7`-capacity physical cross `C_cross`, `False`! -/
theorem adjacent_planes_eight_excluded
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
    have h1 := finrank_iSup_le_sum_finrank_w60 (fun g : P_act => Q_g g.1)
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

end AdjacentPlanesEightExclusion
end MMRank.ExactAlgorithm
