import Cap.D4PhysicalCapacityReal
import Cap.W56PlaneCapChainingAndShearClosure
import Cap.W57PhysicalPlaneCapacitySixUnconditional
import Cap.W58PlaneCapSevenAndTestExtraction
import Cap.WP1A_CrossEight
import MMRank.RankOneMatrixSpaces
import MMRank.TraceDuality

set_option autoImplicit false




set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open MMRank Matrix Module
open scoped Classical BigOperators

universe uK

section CommonRow8Core

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private abbrev CR8Vec (K : Type uK) := Fin 3 → K
private abbrev CR8Mat (K : Type uK) := Matrix (Fin 3) (Fin 3) K

/-- Row space `{M | ∃ q, M = vecMulVec q f}` (`3`-D physical row line along nonzero `f`). -/
private def rowLineCR8 (f : CR8Vec K) : Submodule K (CR8Mat K) :=
  ((vecMulVecBilin K K).flip f).range

private lemma mem_rowLineCR8 (f : CR8Vec K) (M : CR8Mat K) :
    M ∈ rowLineCR8 f ↔ ∃ q : CR8Vec K, vecMulVec q f = M := Iff.rfl

private lemma finrank_rowLineCR8 {f : CR8Vec K} (hf : f ≠ 0) :
    finrank K (rowLineCR8 f) = 3 := by
  have hinj : Function.Injective ((vecMulVecBilin K K).flip f : CR8Vec K →ₗ[K] CR8Mat K) := by
    intro q₁ q₂ h
    obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by simpa [funext_iff] using hf
    ext r
    have hrc : q₁ r * f k = q₂ r * f k := congrFun (congrFun h r) k
    exact mul_right_cancel₀ hk hrc
  rw [rowLineCR8, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma trace_transpose_mul_vecMulVec_cr8 (M : CR8Mat K) (y f : CR8Vec K) :
    trace (M.transpose * vecMulVec y f) = y ⬝ᵥ (M *ᵥ f) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma trace_vecMulVec_mul_cr8 (y f : CR8Vec K) (C : CR8Mat K) :
    trace (vecMulVec y f * C) = f ⬝ᵥ (C *ᵥ y) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma trace_mul_vecMulVec_cr8 (M : CR8Mat K) (y x : CR8Vec K) :
    trace (M * vecMulVec y x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma vecMulVec_add_cr8 (a b c : CR8Vec K) :
    vecMulVec a (b + c) = vecMulVec a b + vecMulVec a c := by
  ext r k; simp [vecMulVec_apply]; ring

private lemma vecMulVec_smul_cr8 (t : K) (a b : CR8Vec K) :
    vecMulVec a (t • b) = t • vecMulVec a b := by
  ext r k; simp [vecMulVec_apply]; ring

private lemma smul_vecMulVec_cr8 (t : K) (a b : CR8Vec K) :
    vecMulVec (t • a) b = t • vecMulVec a b := by
  ext r k; simp [vecMulVec_apply]; ring

private lemma vecMul_vecMulVec_cr8 (u a b : CR8Vec K) :
    u ᵥ* vecMulVec a b = (u ⬝ᵥ a) • b := by
  ext j; simp [Matrix.vecMul, dotProduct, vecMulVec, mul_comm, mul_left_comm, Finset.mul_sum]

private lemma vecMulVec_mulVec_cr8 (a b c : CR8Vec K) :
    vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext i; simp [Matrix.mulVec, dotProduct, vecMulVec, mul_comm, mul_left_comm, Finset.mul_sum]

private lemma vecMulVec_mul_cr8 (a b : CR8Vec K) (B : CR8Mat K) :
    vecMulVec a b * B = vecMulVec a (b ᵥ* B) := by
  ext p q; simp [Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct, mul_assoc, ← Finset.mul_sum]

private lemma trace_mul_single_one_cr8 (A : CR8Mat K) (r c : Fin 3) :
    trace (A * Matrix.single c r (1 : K)) = A r c := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single r _ (fun hm => False.elim (hm (Finset.mem_univ r)))]
  · rw [Finset.sum_eq_single c _ (fun hm => False.elim (hm (Finset.mem_univ c)))]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
  · intro i _ hi
    apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]

private lemma sum_card_fiber_eq_card_cr8 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) :
    (∑ b : β, (Finset.univ.filter (fun a : α => g a = b)).card) = Fintype.card α := by
  have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset β)) (g := g) (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
  simpa [Finset.card_univ] using h

private lemma card_filter_add_card_filter_not_cr8 {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun a => ¬ p a)).card = Fintype.card α := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) p (fun _ => (1 : ℕ))
  simpa [Finset.card_univ] using h

private lemma ncard_diff_of_subset_cr8 {α : Type*} [Fintype α] {A B : Set α} (hAB : A ⊆ B) :
    (B \ A).ncard + A.ncard = B.ncard := by
  classical
  have h1 : B.ncard = (Finset.univ.filter (fun x : α => x ∈ B)).card := by
    rw [← Set.fintypeCard_eq_ncard B]; simp [Fintype.card_subtype]
  have h2 : A.ncard = (Finset.univ.filter (fun x : α => x ∈ A)).card := by
    rw [← Set.fintypeCard_eq_ncard A]; simp [Fintype.card_subtype]
  have h3 : (B \ A).ncard = (Finset.univ.filter (fun x : α => x ∈ B ∧ x ∉ A)).card := by
    rw [← Set.fintypeCard_eq_ncard (B \ A)]; simp [Fintype.card_subtype, Set.mem_diff]
  rw [h1, h2, h3]
  have hsp := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun x : α => x ∈ B)) (fun x : α => x ∈ A) (fun _ => (1 : ℕ))
  have hf1 : (Finset.univ.filter (fun x : α => x ∈ B)).filter (fun x : α => x ∈ A) =
      Finset.univ.filter (fun x : α => x ∈ A) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hAB h, h⟩⟩
  have hf2 : (Finset.univ.filter (fun x : α => x ∈ B)).filter (fun x : α => ¬ x ∈ A) =
      Finset.univ.filter (fun x : α => x ∈ B ∧ x ∉ A) := by
    ext x; simp [Finset.mem_filter]
  rw [hf1, hf2] at hsp
  simpa [add_comm] using hsp

private lemma exists_mem_of_ncard_ne_zero_cr8 {α : Type*} [Fintype α] {A : Set α}
    (hA : A.ncard ≠ 0) : ∃ x : α, x ∈ A := by
  by_contra! hall
  have h0 : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr hall
  rw [h0, Set.ncard_empty] at hA
  exact hA rfl

private lemma ncard_eq_two_cr8 {α : Type*} [Fintype α] {A : Set α} (hA : A.ncard = 2) :
    ∃ x y : α, x ≠ y ∧ A = {x, y} := by
  classical
  have hf : (Set.toFinite A).toFinset.card = 2 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hA
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hf
  refine ⟨x, y, hxy, ?_⟩
  ext z
  have hz : z ∈ A ↔ z ∈ (Set.toFinite A).toFinset := (Set.Finite.mem_toFinset _).symm
  rw [hz, heq]; simp

private lemma map_comap_subtype_eq_cr8 {V : Type*} [AddCommGroup V] [Module K V]
    {S T : Submodule K V} (h : T ≤ S) :
    (T.comap S.subtype).map S.subtype = T := by
  rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h]

private lemma map_iSup_eq_cr8 {V W ι : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : ι → Submodule K V) :
    (⨆ i : ι, S i).map f = ⨆ i : ι, (S i).map f := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    exact iSup_le fun i => Submodule.map_le_iff_le_comap.mp (le_iSup (fun j => (S j).map f) i)
  · exact iSup_le fun i => Submodule.map_mono (le_iSup S i)

/-- If `W` maps `F = coordinateHyperplane x₀` into `span {z_g}` (because `s, f` are independent
    and both kill `W *ᵥ v` for `v ∈ F`), then `W ∈ crossSubspace x₀ z_g`. -/
private lemma mem_crossSubspace_of_two_killed_rows_cr8
    (F : Submodule K (CR8Vec K)) (x₀ : CR8Vec K) (hx₀ : x₀ ≠ 0)
    (hF_eq : F = coordinateHyperplane x₀)
    (s f : CR8Vec K) (hli_sf : LinearIndependent K ![s, f])
    (z_g : CR8Vec K) (hzg : z_g ≠ 0) (hzs : s ⬝ᵥ z_g = 0) (hzf : f ⬝ᵥ z_g = 0)
    (W : CR8Mat K)
    (hWs : ∀ v ∈ F, s ⬝ᵥ (W *ᵥ v) = 0)
    (hWf : ∀ v ∈ F, f ⬝ᵥ (W *ᵥ v) = 0) :
    W ∈ crossSubspace x₀ z_g := by
  have hsf_orth : coordinateOrthogonal (Submodule.span K ({s, f} : Set (CR8Vec K))) =
      Submodule.span K {z_g} := by
    have hsp2 : finrank K (Submodule.span K ({s, f} : Set (CR8Vec K))) = 2 := by
      have hr : Set.range (![s, f] : Fin 2 → CR8Vec K) = {s, f} := by ext v; simp [eq_comm, or_comm]
      rw [← hr, finrank_span_eq_card hli_sf, Fintype.card_fin]
    have hdim1 : finrank K (coordinateOrthogonal (Submodule.span K ({s, f} : Set (CR8Vec K)))) = 1 := by
      rw [finrank_coordinateOrthogonal, Fintype.card_fin, hsp2]
    have hzg_mem : z_g ∈ coordinateOrthogonal (Submodule.span K ({s, f} : Set (CR8Vec K))) := by
      intro w hw
      rw [Submodule.span_insert] at hw
      obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hw1
      obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hw2
      change (c1 • s + c2 • f) ⬝ᵥ z_g = 0
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hzs, hzf, smul_zero, smul_zero, add_zero]
    exact eq_span_singleton_of_mem_of_finrank_eq_one hdim1 hzg_mem hzg
  have hWF : ∀ v ∈ F, W *ᵥ v ∈ Submodule.span K {z_g} := by
    intro v hv
    rw [← hsf_orth]
    intro w hw
    rw [Submodule.span_insert] at hw
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hw1
    obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hw2
    change (c1 • s + c2 • f) ⬝ᵥ (W *ᵥ v) = 0
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hWs v hv, hWf v hv,
      smul_zero, smul_zero, add_zero]
  obtain ⟨x_star, hx_star⟩ := exists_dotProduct_eq_one x₀ hx₀
  obtain ⟨z_dual, hz_dual⟩ := exists_dotProduct_eq_one z_g hzg
  let u : CR8Vec K := fun j => z_dual ⬝ᵥ (W *ᵥ (Pi.single j 1 - (x₀ j) • x_star))
  let w : CR8Vec K := W *ᵥ x_star
  refine ⟨u, w, ?_⟩
  ext r c
  have hproj_mem : Pi.single c (1 : K) - x₀ c • x_star ∈ F := by
    rw [hF_eq]
    change x₀ ⬝ᵥ (Pi.single c (1 : K) - x₀ c • x_star) = 0
    rw [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, dotProduct_comm x₀ x_star,
      hx_star, smul_eq_mul, mul_one, sub_self]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hWF _ hproj_mem)
  have hu_c : u c = t := by
    dsimp only [u]
    rw [← ht, dotProduct_smul, hz_dual, smul_eq_mul, mul_one]
  have hcol_split : Pi.single c (1 : K) = (Pi.single c (1 : K) - x₀ c • x_star) + x₀ c • x_star := by
    abel
  have hWc : (W *ᵥ Pi.single c 1) r = W r c := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hWc]
  conv_lhs => rw [hcol_split, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, vecMulVec_apply, w]
  rw [← ht, hu_c]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `cross_subspace_capacity_le_seven` rotated onto `alg.V` (`alg.rotate.rotate.W = alg.V`). -/
private lemma cross_subspace_V_card_le_seven_cr8 [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (x₀ z₁ : CR8Vec K) (hx₀ : x₀ ≠ 0) (hz₁ : z₁ ≠ 0) :
    {i : I | alg.V i ∈ crossSubspace x₀ z₁}.ncard ≤ 7 :=
  alg.rotate.rotate.cross_subspace_capacity_le_seven hl x₀ z₁ hx₀ hz₁

/-- Direct-sum projections from `⨆ g, S g = ⊤` and `∑ g, finrank (S g) = finrank V`. -/
private lemma exists_direct_sum_projections_cr8
    {V G_idx : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype G_idx]
    (S : G_idx → Submodule K V)
    (hsup : (⨆ g : G_idx, S g) = ⊤)
    (hsum : (∑ g : G_idx, finrank K (S g)) = finrank K V) :
    ∃ P : G_idx → (V →ₗ[K] V),
      (∀ g v, P g v ∈ S g) ∧
      (∀ v, (∑ g : G_idx, P g v) = v) ∧
      (∀ g, ∀ v ∈ S g, P g v = v) ∧
      (∀ g h, g ≠ h → ∀ v ∈ S h, P g v = 0) := by
  classical
  let σ : (∀ g : G_idx, S g) →ₗ[K] V := {
    toFun := fun x => ∑ g : G_idx, (x g : V)
    map_add' := fun x y => by simp [Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [Finset.smul_sum] }
  have hsurj : Function.Surjective σ := by
    rw [← LinearMap.range_eq_top, ← hsup]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ (fun g _ => Submodule.mem_iSup_of_mem g (x g).2)
    · apply iSup_le; intro g v hv
      refine ⟨fun h => if hh : h = g then hh ▸ ⟨v, hv⟩ else 0, ?_⟩
      change ∑ h : G_idx, _ = v
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne; simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ g))
  have hdim_dom : finrank K (∀ g : G_idx, S g) = finrank K V := by
    rw [Module.finrank_pi_fintype, hsum]
  have hinj : Function.Injective σ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dom).mpr hsurj
  let e := LinearEquiv.ofBijective σ ⟨hinj, hsurj⟩
  let P : G_idx → (V →ₗ[K] V) := fun g =>
    (S g).subtype.comp ((LinearMap.proj g).comp e.symm.toLinearMap)
  refine ⟨P, fun g v => (e.symm v g).2, ?_, ?_, ?_⟩
  · intro v; exact e.apply_symm_apply v
  · intro g v hv
    let x : ∀ h : G_idx, S h := fun h => if hh : h = g then hh ▸ ⟨v, hv⟩ else 0
    have hσx : σ x = v := by
      change ∑ h : G_idx, (x h : V) = v
      rw [Finset.sum_eq_single g]
      · simp [x]
      · intro h _ hne; simp [x, hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ g))
    have hinv : e.symm v = x := e.injective (by rw [e.apply_symm_apply]; exact hσx.symm)
    change (e.symm v g : V) = v; rw [hinv]; simp [x]
  · intro g h hgh v hv
    let x : ∀ k : G_idx, S k := fun k => if hk : k = h then hk ▸ ⟨v, hv⟩ else 0
    have hσx : σ x = v := by
      change ∑ k : G_idx, (x k : V) = v
      rw [Finset.sum_eq_single h]
      · simp [x]
      · intro k _ hne; simp [x, hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ h))
    have hinv : e.symm v = x := e.injective (by rw [e.apply_symm_apply]; exact hσx.symm)
    change (e.symm v g : V) = 0; rw [hinv]; simp [x, hgh]

/-- Helper: trace-dual space `D_g g` from a direct-sum decomposition `Mat3 K = ⊕_g B_g g`
    with projections `P_g`. -/
private lemma exists_dual_direct_sum_cr8
    {G_idx : Type*} [Fintype G_idx]
    (B_g : G_idx → Submodule K (CR8Mat K))
    (P_g : G_idx → (CR8Mat K →ₗ[K] CR8Mat K))
    (hPg_mem : ∀ g M, P_g g M ∈ B_g g)
    (hPg_sum : ∀ M, (∑ g : G_idx, P_g g M) = M)
    (hPg_self : ∀ g, ∀ b ∈ B_g g, P_g g b = b)
    (hPg_orth : ∀ g h, g ≠ h → ∀ b ∈ B_g h, P_g g b = 0)
    (dirs : G_idx → CR8Vec K)
    (L_g : G_idx → (CR8Vec K →ₗ[K] CR8Mat K))
    (hPg_outer : ∀ g (y f : CR8Vec K), P_g g (vecMulVec y f) = (dirs g ⬝ᵥ y) • L_g g f) :
    let D_g : G_idx → Submodule K (CR8Mat K) := fun g =>
      { carrier := {M | ∀ h : G_idx, h ≠ g → ∀ b ∈ B_g h, trace (M.transpose * b) = 0}
        zero_mem' := fun _ _ _ _ => by simp
        add_mem' := fun h1 h2 h hne b hb => by
          rw [Matrix.transpose_add, Matrix.add_mul, trace_add, h1 h hne b hb, h2 h hne b hb, add_zero]
        smul_mem' := fun c _ h1 h hne b hb => by
          rw [Matrix.transpose_smul, Matrix.smul_mul, trace_smul, h1 h hne b hb, smul_zero] }
    ∃ Pd : G_idx → (CR8Mat K →ₗ[K] CR8Mat K),
      (∀ g M, Pd g M ∈ D_g g) ∧
      (∀ M, (∑ g : G_idx, Pd g M) = M) ∧
      (∀ g, ∀ M ∈ D_g g, Pd g M = M) ∧
      (∀ g h, g ≠ h → ∀ M ∈ D_g h, Pd g M = 0) ∧
      (∀ g M b, trace ((Pd g M).transpose * b) = trace (M.transpose * P_g g b)) ∧
      (∀ g, finrank K (D_g g) = finrank K (B_g g)) ∧
      (∀ g, ∀ M ∈ D_g g, ∃ z : CR8Vec K, M = vecMulVec (dirs g) z) := by
  classical
  intro D_g
  let Pd : G_idx → (CR8Mat K →ₗ[K] CR8Mat K) := fun g => {
    toFun := fun M => Matrix.of fun r c => trace (M.transpose * P_g g (Matrix.single r c 1))
    map_add' := fun M₁ M₂ => by ext r c; simp [Matrix.transpose_add, Matrix.add_mul, trace_add]
    map_smul' := fun a M => by ext r c; simp [Matrix.transpose_smul, Matrix.smul_mul, trace_smul] }
  have hAdj (g : G_idx) (M b : CR8Mat K) :
      trace ((Pd g M).transpose * b) = trace (M.transpose * P_g g b) := by
    have hb : b = ∑ r : Fin 3, ∑ c : Fin 3, b r c • Matrix.single r c (1 : K) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single i (fun r _ hr => Finset.sum_eq_zero (fun c _ => by simp [hr]))
        (fun hm => False.elim (hm (Finset.mem_univ i)))]
      rw [Finset.sum_eq_single j (fun c _ hc => by simp [hc])
        (fun hm => False.elim (hm (Finset.mem_univ j)))]
      simp
    have htr_lhs : trace ((Pd g M).transpose * b) = ∑ r : Fin 3, ∑ c : Fin 3, (Pd g M) r c * b r c := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    rw [htr_lhs]
    conv_rhs => rw [hb]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    simp [Pd, mul_comm]
  have hExt (M₁ M₂ : CR8Mat K) (h : ∀ b : CR8Mat K, trace (M₁.transpose * b) = trace (M₂.transpose * b)) :
      M₁ = M₂ := by
    ext r c
    have hrc := h (Matrix.single r c 1)
    simpa only [trace_mul_single_one_cr8, Matrix.transpose_apply] using hrc
  have hPd_mem (g : G_idx) (M : CR8Mat K) : Pd g M ∈ D_g g := by
    intro h hne b hb
    rw [hAdj, hPg_orth g h hne.symm b hb, Matrix.mul_zero, trace_zero]
  have hPd_sum (M : CR8Mat K) : (∑ g : G_idx, Pd g M) = M := by
    apply hExt; intro b
    rw [Matrix.transpose_sum, Finset.sum_mul, trace_sum]
    simp_rw [hAdj]
    rw [← trace_sum, ← Matrix.mul_sum, hPg_sum]
  have hPd_self (g : G_idx) (M : CR8Mat K) (hM : M ∈ D_g g) : Pd g M = M := by
    apply hExt; intro b
    rw [hAdj]
    conv_rhs => rw [← hPg_sum b, Matrix.mul_sum, trace_sum]
    symm
    apply Finset.sum_eq_single g
    · intro h _ hne; exact hM h hne (P_g h b) (hPg_mem h b)
    · intro hm; exact False.elim (hm (Finset.mem_univ g))
  have hPd_orth (g h : G_idx) (hgh : g ≠ h) (M : CR8Mat K) (hM : M ∈ D_g h) : Pd g M = 0 := by
    apply hExt; intro b
    rw [hAdj, Matrix.transpose_zero, Matrix.zero_mul, trace_zero]
    exact hM g hgh (P_g g b) (hPg_mem g b)
  have hDg_dim (g : G_idx) : finrank K (D_g g) = finrank K (B_g g) := by
    let pair : D_g g →ₗ[K] (B_g g →ₗ[K] K) := {
      toFun := fun M => {
        toFun := fun b => trace (M.1.transpose * b.1)
        map_add' := fun b1 b2 => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun c b => by simp [Matrix.mul_smul, trace_smul] }
      map_add' := fun M1 M2 => by ext b; simp [Matrix.transpose_add, Matrix.add_mul, trace_add]
      map_smul' := fun c M => by ext b; simp [Matrix.transpose_smul, Matrix.smul_mul, trace_smul] }
    have hinj : Function.Injective pair := by
      intro M1 M2 h
      apply Subtype.ext; apply hExt; intro b
      rw [← hPd_self g M1.1 M1.2, ← hPd_self g M2.1 M2.2, hAdj, hAdj]
      have h1 := LinearMap.congr_fun h ⟨P_g g b, hPg_mem g b⟩
      exact h1
    have hle : finrank K (D_g g) ≤ finrank K (B_g g) := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_linearMap, finrank_self, mul_one] at h1
    -- Sum of `finrank (D_g g)` is `≥ 9 = ∑ finrank (B_g g)` since `∑ Pd g M = M`!
    have hsupD : (⨆ h : G_idx, D_g h) = ⊤ := by
      rw [eq_top_iff]; intro M _
      rw [← hPd_sum M]
      exact Submodule.sum_mem _ (fun h _ => Submodule.mem_iSup_of_mem h (hPd_mem h M))
    have hle_all (h : G_idx) : finrank K (D_g h) ≤ finrank K (B_g h) := by
      let pair' : D_g h →ₗ[K] (B_g h →ₗ[K] K) := {
        toFun := fun M => {
          toFun := fun b => trace (M.1.transpose * b.1)
          map_add' := fun b1 b2 => by simp [Matrix.mul_add, trace_add]
          map_smul' := fun c b => by simp [Matrix.mul_smul, trace_smul] }
        map_add' := fun M1 M2 => by ext b; simp [Matrix.transpose_add, Matrix.add_mul, trace_add]
        map_smul' := fun c M => by ext b; simp [Matrix.transpose_smul, Matrix.smul_mul, trace_smul] }
      have hinj' : Function.Injective pair' := by
        intro M1 M2 hm; apply Subtype.ext; apply hExt; intro b
        rw [← hPd_self h M1.1 M1.2, ← hPd_self h M2.1 M2.2, hAdj, hAdj]
        exact LinearMap.congr_fun hm ⟨P_g h b, hPg_mem h b⟩
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj'
      rwa [Module.finrank_linearMap, finrank_self, mul_one] at h1
    have hsum_ge : 9 ≤ ∑ h : G_idx, finrank K (D_g h) := by
      have h9 : finrank K (CR8Mat K) = 9 := by
        rw [Module.finrank_matrix, Fintype.card_fin]; norm_num
      let σD : (∀ h : G_idx, D_g h) →ₗ[K] CR8Mat K := {
        toFun := fun x => ∑ h : G_idx, (x h : CR8Mat K)
        map_add' := fun x y => by simp [Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.smul_sum] }
      have hsurjD : Function.Surjective σD := fun M =>
        ⟨fun h => ⟨Pd h M, hPd_mem h M⟩, hPd_sum M⟩
      have hge := LinearMap.finrank_le_finrank_of_surjective hsurjD
      rw [Module.finrank_pi_fintype, h9] at hge
      exact hge
    have hsumB : (∑ h : G_idx, finrank K (B_g h)) = 9 := by
      let σB : (∀ h : G_idx, B_g h) →ₗ[K] CR8Mat K := {
        toFun := fun x => ∑ h : G_idx, (x h : CR8Mat K)
        map_add' := fun x y => by simp [Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.smul_sum] }
      have hbijB : Function.Bijective σB := by
        refine ⟨?_, fun M => ⟨fun h => ⟨P_g h M, hPg_mem h M⟩, hPg_sum M⟩⟩
        intro x y hxy
        funext h
        have h1 := congrArg (P_g h) hxy
        simp only [σB, LinearMap.coe_mk, AddHom.coe_mk, map_sum] at h1
        rw [Finset.sum_eq_single h (fun k _ hk => hPg_orth h k hk.symm _ (x k).2) (by simp),
            Finset.sum_eq_single h (fun k _ hk => hPg_orth h k hk.symm _ (y k).2) (by simp),
            hPg_self h _ (x h).2, hPg_self h _ (y h).2] at h1
        exact Subtype.ext h1
      have heq := (LinearEquiv.ofBijective σB hbijB).finrank_eq
      rw [Module.finrank_pi_fintype, Module.finrank_matrix, Fintype.card_fin] at heq
      norm_num at heq; exact heq
    by_contra hne
    have hlt : finrank K (D_g g) < finrank K (B_g g) := lt_of_le_of_ne hle hne
    have hsum_lt : (∑ h : G_idx, finrank K (D_g h)) < ∑ h : G_idx, finrank K (B_g h) :=
      Finset.sum_lt_sum (fun h _ => hle_all h) ⟨g, Finset.mem_univ g, hlt⟩
    omega
  have hDg_vec (g : G_idx) (M : CR8Mat K) (hM : M ∈ D_g g) :
      ∃ z : CR8Vec K, M = vecMulVec (dirs g) z := by
    refine ⟨fun c => trace (M.transpose * L_g g (Pi.single c 1)), ?_⟩
    ext r c
    have hrc : M r c = trace (M.transpose * vecMulVec (Pi.single r 1) (Pi.single c 1)) := by
      rw [trace_transpose_mul_vecMulVec_cr8, Matrix.mulVec_single_one, single_dotProduct, one_mul]; rfl
    calc M r c
      _ = trace ((Pd g M).transpose * vecMulVec (Pi.single r 1) (Pi.single c 1)) := by
          rw [hPd_self g M hM]; exact hrc
      _ = trace (M.transpose * P_g g (vecMulVec (Pi.single r 1) (Pi.single c 1))) := hAdj g M _
      _ = vecMulVec (dirs g) (fun c => trace (M.transpose * L_g g (Pi.single c 1))) r c := by
          rw [hPg_outer, Matrix.mul_smul, trace_smul, smul_eq_mul, dotProduct_single, mul_one,
            vecMulVec_apply]
  exact ⟨Pd, hPd_mem, hPd_sum, hPd_self, hPd_orth, hAdj, hDg_dim, hDg_vec⟩

private theorem cr8_injective (k X Y : Type*) [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (f : X →ₗ[k] Y) (h : ∀ x ∈ f.ker, x = 0) : Function.Injective f := by
  exact LinearMap.ker_eq_bot.mp (le_antisymm (fun x hx => h x hx) bot_le)

private theorem cr8_dimension (k : Type*) (ι : Type*) (v : ι → Type*) [Field k] [Fintype ι]
    [∀ i, AddCommGroup (v i)] [∀ i, Module k (v i)] [∀ i, Module.Finite k (v i)] :
    finrank k (∀ i, v i) = ∑ i, finrank k (v i) := by
  rw [Module.finrank_pi_fintype]

set_option maxHeartbeats 6000000 in
/-- Complete §1–§5 contradiction for an `8`-label physical column plane with a `2`-D common-row
    test space (`eight_plane_common_row.md` §§1–5, all fields `[IsAlgClosed K]`). -/
theorem eight_plane_common_row_excluded [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (CR8Vec K)) (hF : finrank K F = 2)
    (s : CR8Vec K) (hs : s ≠ 0)
    (hG8 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 8)
    (hT2 : finrank K (alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) = 2)
    (hT_cr : ∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) :
    False := by
  classical
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := Gᶜ
  have hJ13 : Fintype.card J = 13 := by
    have hc := G.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card, hl, hG8, ← Set.fintypeCard_eq_ncard Gᶜ] at hc
    dsimp only [J]; omega
  -- §0: Coordinates `x₀ ∈ F^⊥ \ {0}`, `z_s` with `z_s ⬝ᵥ s = 1`, projection `pr₀` along `B_s`.
  have horth : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  have horth_ne : coordinateOrthogonal F ≠ ⊥ := fun h => by rw [h, finrank_bot] at horth; omega
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hF_eq : F = coordinateHyperplane x₀ := by
    have hle : F ≤ coordinateHyperplane x₀ := fun v hv => by
      change x₀ ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hx₀_mem v hv
    have hdim : finrank K (coordinateHyperplane x₀) = 2 := by
      have hh := finrank_coordinateHyperplane_add_one x₀ hx₀_ne; rw [Fintype.card_fin] at hh; omega
    exact Submodule.eq_of_le_of_finrank_eq hle (hF.trans hdim.symm)
  obtain ⟨x_star, hx_star⟩ := exists_dotProduct_eq_one x₀ hx₀_ne
  obtain ⟨z_s, hsz⟩ := exists_dotProduct_eq_one s hs
  let B_s : Submodule K (CR8Mat K) := rowLineCR8 s
  let B₀ : Submodule K (CR8Mat K) := {
    carrier := {M | M *ᵥ z_s = 0}
    zero_mem' := by simp
    add_mem' := fun h1 h2 => by change (_ + _) *ᵥ z_s = 0; rw [Matrix.add_mulVec, h1, h2, add_zero]
    smul_mem' := fun c _ h => by change (_ • _) *ᵥ z_s = 0; rw [Matrix.smul_mulVec, h, smul_zero] }
  let pr₀ : CR8Mat K →ₗ[K] CR8Mat K := {
    toFun := fun M => M - vecMulVec (M *ᵥ z_s) s
    map_add' := fun M₁ M₂ => by
      ext r c; simp [Matrix.add_mulVec, vecMulVec_apply]; ring
    map_smul' := fun a M => by
      ext r c; simp [Matrix.smul_mulVec, vecMulVec_apply]; ring }
  have hpr₀_B0 (M : CR8Mat K) : pr₀ M ∈ B₀ := by
    change (M - vecMulVec (M *ᵥ z_s) s) *ᵥ z_s = 0
    rw [Matrix.sub_mulVec, vecMulVec_mulVec_cr8, dotProduct_comm, hsz, one_smul, sub_self]
  have hpr₀_Bs (M : CR8Mat K) (hM : M ∈ B_s) : pr₀ M = 0 := by
    obtain ⟨q, rfl⟩ := hM
    change vecMulVec q s - vecMulVec (vecMulVec q s *ᵥ z_s) s = 0
    rw [vecMulVec_mulVec_cr8, dotProduct_comm, hsz, one_smul, sub_self]
  have hpr₀_id (M : CR8Mat K) (hM : M ∈ B₀) : pr₀ M = M := by
    change M - vecMulVec (M *ᵥ z_s) s = M
    rw [show M *ᵥ z_s = 0 from hM, show vecMulVec (0 : CR8Vec K) s = 0 from by ext r c; simp [vecMulVec], sub_zero]
  have hBs_B0_disj : B_s ⊓ B₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro M ⟨hMs, hM0⟩
    rw [← hpr₀_id M hM0, hpr₀_Bs M hMs]
  have hB0_dim : finrank K B₀ = 6 := by
    have hsup : B_s ⊔ B₀ = ⊤ := by
      rw [eq_top_iff]; intro M _
      rw [show M = vecMulVec (M *ᵥ z_s) s + pr₀ M by simp [pr₀]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨M *ᵥ z_s, rfl⟩)
        (Submodule.mem_sup_right (hpr₀_B0 M))
    have hs_dim := Submodule.finrank_sup_add_finrank_inf_eq B_s B₀
    rw [hsup, hBs_B0_disj, finrank_top, finrank_bot, add_zero, finrank_rowLineCR8 hs,
      Module.finrank_matrix, Fintype.card_fin] at hs_dim
    norm_num at hs_dim; omega
  -- `P := span (alg.V '' G)`, `E := span (pr₀ ∘ alg.V '' G) ≤ B₀`, `B_s ≤ P`, `P = B_s ⊔ E`.
  let P : Submodule K (CR8Mat K) := Submodule.span K (alg.V '' G)
  let e_vec : I → CR8Mat K := fun i => pr₀ (alg.V i)
  let E : Submodule K (CR8Mat K) := Submodule.span K (e_vec '' G)
  have hE_le_B0 : E ≤ B₀ := Submodule.span_le.mpr (by rintro _ ⟨i, _, rfl⟩; exact hpr₀_B0 _)
  have hBs_le_P : B_s ≤ P := by
    rintro _ ⟨q, rfl⟩
    have hFne : F ≠ ⊥ := fun h => by rw [h, finrank_bot] at hF; omega
    obtain ⟨v, hvF, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
    obtain ⟨p, hp⟩ := exists_dotProduct_eq_one v hv0
    have hrot := alg.rotate.rotate.exact_formula (vecMulVec v s) (vecMulVec q p)
    change vecMulVec q p * vecMulVec v s =
      ∑ i : I, (alg.toCoefficients.gamma (vecMulVec v s) i *
        alg.toCoefficients.alpha (vecMulVec q p) i) • alg.V i at hrot
    have hlhs : vecMulVec q p * vecMulVec v s = vecMulVec q s := by
      rw [vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, hp, one_smul]
    rw [hlhs] at hrot; change vecMulVec q s ∈ P; rw [hrot]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : i ∈ G
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [(Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hvF) i hi, zero_mul, zero_smul]
      exact P.zero_mem
  have hP_eq : P = B_s ⊔ E := by
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨i, hi, rfl⟩
      rw [show alg.V i = vecMulVec (alg.V i *ᵥ z_s) s + e_vec i by simp [e_vec, pr₀]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨alg.V i *ᵥ z_s, rfl⟩)
        (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩))
    · refine sup_le hBs_le_P (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, hi, rfl⟩
      exact P.sub_mem (Submodule.subset_span ⟨i, hi, rfl⟩) (hBs_le_P ⟨alg.V i *ᵥ z_s, rfl⟩)
  have hPE_inf : P ⊓ B₀ = E := by
    rw [hP_eq]
    apply le_antisymm
    · intro M ⟨hM1, hM0⟩
      obtain ⟨b, hb, e, he, rfl⟩ := Submodule.mem_sup.mp hM1
      have hb0 : b ∈ B₀ := by
        have := B₀.sub_mem hM0 (hE_le_B0 he)
        simpa using this
      have hb_bot : b ∈ (⊥ : Submodule K (CR8Mat K)) := by rw [← hBs_B0_disj]; exact ⟨hb, hb0⟩
      have hb_eq : b = 0 := (Submodule.mem_bot K).mp hb_bot
      simpa [hb_eq] using he
    · exact le_inf (le_sup_right) hE_le_B0
  -- §0b: Prove `finrank E ≤ 2` via `I_+ = {i ∈ G | ∃ v ∈ F, γ(vecMulVec v s) i ≠ 0}`!
  let I_pos : Set I := {i ∈ G | ∃ v ∈ F, alg.toCoefficients.gamma (vecMulVec v s) i ≠ 0}
  have hIpos_sub : I_pos ⊆ G := fun _ hi => hi.1
  let formI : I_pos → (F →ₗ[K] K) := fun i => {
    toFun := fun v => alg.toCoefficients.gamma (vecMulVec v.1 s) i.1
    map_add' := fun v1 v2 => by
      change alg.toCoefficients.gamma (vecMulVec (v1.1 + v2.1) s) i.1 = _
      simp [add_vecMulVec]
    map_smul' := fun c v => by
      change alg.toCoefficients.gamma (vecMulVec (c • v.1) s) i.1 = _
      simp [smul_vecMulVec_cr8] }
  obtain ⟨v₀, _, hv0_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K F) formI (fun i => by
      obtain ⟨v, hvF, hne⟩ := i.2.2; exact ⟨⟨v, hvF⟩, Submodule.mem_top, hne⟩)
  -- `U '' I_pos` spans all 6D of `F ⊗ Q*`:
  have hU_Ipos_span : finrank K (Submodule.span K (alg.U '' I_pos)) = 6 := by
    let U_F : Submodule K (CR8Mat K) :=
      (matricesInto (S := Fin 3) F).map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
    have hUF6 : finrank K U_F = 6 := by
      rw [LinearEquiv.finrank_map_eq, finrank_matricesInto, Fintype.card_fin, hF]
    have hle : Submodule.span K (alg.U '' I_pos) ≤ U_F := by
      apply Submodule.span_le.mpr; rintro _ ⟨i, hi, rfl⟩
      exact ⟨(alg.U i).transpose, hi.1, Matrix.transpose_transpose _⟩
    have hge : U_F ≤ Submodule.span K (alg.U '' I_pos) := by
      apply matricesColumns_le_of_le_core
      intro v hv q
      obtain ⟨B, hB⟩ := exists_vecMul_eq s hs q
      have hsupp_pos : ∀ j ∉ I_pos, alg.toCoefficients.gamma (vecMulVec v s) j = 0 := by
        intro j hj
        by_cases hjG : j ∈ G
        · by_contra hne; exact hj ⟨hjG, v, hv, hne⟩
        · exact (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hv) j hjG
      have hmul := alg.mul_mem_span_of_gamma_supported I_pos (vecMulVec v s) hsupp_pos B
      simpa only [vecMulVec_mul_cr8, hB] using hmul
    rw [le_antisymm hle hge, hUF6]
  let A_pos : (I_pos → K) →ₗ[K] CR8Mat K := {
    toFun := fun c => ∑ i : I_pos, (c i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1
    map_add' := fun c1 c2 => by simp [add_mul, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r c => by
      simp [Finset.smul_sum, smul_smul]; apply Finset.sum_congr rfl; intro i _; ring_nf }
  have hApos_rng : A_pos.range = Submodule.span K (alg.U '' I_pos) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩))
    · apply Submodule.span_le.mpr; rintro _ ⟨i, hi, rfl⟩
      let g0 := alg.toCoefficients.gamma (vecMulVec v₀.1 s) i
      have hg0 : g0 ≠ 0 := hv0_nz ⟨i, hi⟩
      refine ⟨Pi.single (M := fun _ : I_pos => K) ⟨i, hi⟩ (g0⁻¹ : K), ?_⟩
      change ∑ j : I_pos, (Pi.single (M := fun _ : I_pos => K) ⟨i, hi⟩ (g0⁻¹ : K) j *
        alg.toCoefficients.gamma (vecMulVec v₀.1 s) j.1) • alg.U j.1 = alg.U i
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp [g0, inv_mul_cancel₀ hg0]
  have hApos_ker_dim : finrank K A_pos.ker + 6 = I_pos.ncard := by
    have hrn := A_pos.finrank_range_add_finrank_ker
    rw [hApos_rng, hU_Ipos_span, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard] at hrn
    omega
  -- Every linear functional `φ : B₀ →ₗ[K] K` satisfies `(fun i : I_pos => φ ⟨e_vec i.1, ...⟩) ∈ A_pos.ker`
  -- AND in fact kills `∑ i : I_pos, (φ (e_vec i) * γ(vecMulVec v s) i) • alg.U i = 0` for ALL `v ∈ F`!
  have hE_orth_Apos (φ : CR8Mat K →ₗ[K] K) (hφBs : ∀ b ∈ B_s, φ b = 0) (v : F) :
      (∑ i : I_pos, (φ (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1) = 0 := by
    have htr (A : CR8Mat K) :
        trace ((∑ i : I_pos, (φ (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1) * A) = 0 := by
      have hrot := alg.rotate.rotate.exact_formula (vecMulVec v.1 s) A
      change A * vecMulVec v.1 s =
        ∑ i : I, (alg.toCoefficients.gamma (vecMulVec v.1 s) i *
          trace (alg.U i * A)) • alg.V i at hrot
      have hAC_Bs : A * vecMulVec v.1 s ∈ B_s := ⟨A *ᵥ v.1, (Matrix.mul_vecMulVec A v.1 s).symm⟩
      have hφ0 : φ (A * vecMulVec v.1 s) = 0 := hφBs _ hAC_Bs
      rw [hrot, map_sum] at hφ0
      have hterm (i : I) :
          φ ((alg.toCoefficients.gamma (vecMulVec v.1 s) i * trace (alg.U i * A)) • alg.V i) =
            (φ (e_vec i) * alg.toCoefficients.gamma (vecMulVec v.1 s) i) * trace (alg.U i * A) := by
        rw [map_smul, smul_eq_mul]
        have hVi : φ (alg.V i) = φ (e_vec i) := by
          have hsub : alg.V i - e_vec i = vecMulVec (alg.V i *ᵥ z_s) s := by simp [e_vec, pr₀]
          have h0 : φ (alg.V i - e_vec i) = 0 := hφBs _ (by rw [hsub]; exact ⟨alg.V i *ᵥ z_s, rfl⟩)
          rw [map_sub] at h0; exact sub_eq_zero.mp h0
        rw [hVi]; ring
      simp_rw [hterm] at hφ0
      rw [Finset.sum_mul, trace_sum]
      have hsum_pos :
          (∑ i : I_pos, trace (((φ (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1) * A)) =
          ∑ i : I, (φ (e_vec i) * alg.toCoefficients.gamma (vecMulVec v.1 s) i) * trace (alg.U i * A) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_pos)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ I_pos),
            (φ (e_vec i) * alg.toCoefficients.gamma (vecMulVec v.1 s) i) * trace (alg.U i * A) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          by_cases hiG : i ∈ G
          · have hg0 : alg.toCoefficients.gamma (vecMulVec v.1 s) i = 0 := by
              by_contra hne; exact hi' ⟨hiG, v.1, v.2, hne⟩
            simp [hg0]
          · simp [(Coefficients.mem_supportedTests _ _ _).mp (hT_cr v.1 v.2) i hiG]
        rw [hz, add_zero]
        refine Finset.sum_bij (fun (i : I_pos) _ => i.1)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul])
      exact hsum_pos.trans hφ0
    ext r c
    have h1 := htr (Matrix.single c r 1)
    simpa [trace_mul_single_one_cr8] using h1
  let E_pos : Submodule K (CR8Mat K) := Submodule.span K (e_vec '' I_pos)
  have hEpos_dim : finrank K E_pos ≤ I_pos.ncard - 6 := by
    let Wc := Classical.choose (Submodule.exists_isCompl E_pos)
    let hWc := Classical.choose_spec (Submodule.exists_isCompl E_pos)
    let projE : CR8Mat K →ₗ[K] E_pos := Submodule.projectionOnto E_pos Wc hWc
    let evE : (E_pos →ₗ[K] K) →ₗ[K] A_pos.ker := {
      toFun := fun ψ =>
        let ψ_ext : CR8Mat K →ₗ[K] K := (ψ.comp projE).comp pr₀
        ⟨fun i => ψ_ext (e_vec i.1), by
          change (∑ i : I_pos, (ψ_ext (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1) = 0
          exact hE_orth_Apos ψ_ext (fun b hb => by simp [ψ_ext, hpr₀_Bs b hb]) v₀⟩
      map_add' := fun ψ1 ψ2 => by
        ext i; simp [LinearMap.comp_apply]
      map_smul' := fun r ψ => by
        ext i; simp [LinearMap.comp_apply] }
    have hinj : Function.Injective evE := by
      intro ψ1 ψ2 h
      ext ⟨M, hM⟩
      have hgen (x : CR8Mat K) (hx : x ∈ E_pos) : ψ1 ⟨x, hx⟩ = ψ2 ⟨x, hx⟩ := by
        induction hx using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨i, hi, rfl⟩ := hy
            have hi' := congrFun (congrArg Subtype.val h) ⟨i, hi⟩
            dsimp only [evE, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at hi'
            have hpr : pr₀ (e_vec i) = e_vec i := hpr₀_id _ (hpr₀_B0 _)
            have hproj : projE (e_vec i) = ⟨e_vec i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ :=
              Submodule.projectionOnto_apply_left hWc ⟨e_vec i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
            rw [hpr, hproj] at hi'
            exact hi'
        | zero => change ψ1 0 = ψ2 0; simp only [map_zero]
        | add x y hx hy ihx ihy =>
            have h1 : (⟨x + y, E_pos.add_mem hx hy⟩ : E_pos) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
            rw [h1, map_add, map_add, ihx, ihy]
        | smul c x hx ihx =>
            have h1 : (⟨c • x, E_pos.smul_mem c hx⟩ : E_pos) = c • ⟨x, hx⟩ := rfl
            rw [h1, map_smul, map_smul, ihx]
      exact hgen M hM
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_linearMap, finrank_self, mul_one] at hle
    omega
  have hE_le2 : finrank K E ≤ 2 := by
    let I_zero : Set I := G \ I_pos
    have hE_split : E = E_pos ⊔ Submodule.span K (e_vec '' I_zero) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr; rintro _ ⟨i, hiG, rfl⟩
        by_cases hi : i ∈ I_pos
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩)
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, ⟨hiG, hi⟩, rfl⟩)
      · exact sup_le (Submodule.span_mono (Set.image_mono hIpos_sub))
          (Submodule.span_mono (Set.image_mono Set.diff_subset))
    have hIz_dim : finrank K (Submodule.span K (e_vec '' I_zero)) ≤ I_zero.ncard := by
      have h1 : Submodule.span K (e_vec '' I_zero) = Submodule.span K (Set.range fun i : I_zero => e_vec i.1) := by
        congr 1; ext M; exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩⟩
      rw [h1, ← Set.fintypeCard_eq_ncard I_zero]
      exact finrank_range_le_card (R := K) (fun i : I_zero => e_vec i.1)
    have hcard_diff : I_zero.ncard = 8 - I_pos.ncard := by
      have h := ncard_diff_of_subset_cr8 hIpos_sub
      rw [hG8] at h; dsimp only [I_zero]; omega
    have hIpos_ge6 : 6 ≤ I_pos.ncard := by
      have hle : finrank K (Submodule.span K (alg.U '' I_pos)) ≤ I_pos.ncard := by
        have h1 : Submodule.span K (alg.U '' I_pos) = Submodule.span K (Set.range fun i : I_pos => alg.U i.1) := by
          congr 1; ext M; exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩⟩
        rw [h1, ← Set.fintypeCard_eq_ncard I_pos]
        exact finrank_range_le_card (R := K) (fun i : I_pos => alg.U i.1)
      omega
    have hIpos_le8 : I_pos.ncard ≤ 8 :=
      (Set.ncard_le_ncard hIpos_sub (Set.toFinite G)).trans (le_of_eq hG8)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq E_pos (Submodule.span K (e_vec '' I_zero))
    rw [← hE_split] at hsup
    omega
  -- §1: Build the 13-term spectral grouping on `J = Gᶜ`!
  have hα_raw_ne : ∀ j : J, x₀ ᵥ* alg.U j.1 ≠ 0 := by
    intro j hz; apply j.2
    change (alg.U j.1).transpose ∈ matricesInto (S := Fin 3) F
    apply (mem_matricesInto F _).mpr; rintro _ ⟨y, rfl⟩
    rw [Matrix.vecMulLinear_apply, vecMul_transpose, hF_eq]
    change x₀ ⬝ᵥ (alg.U j.1 *ᵥ y) = 0
    rw [Matrix.dotProduct_mulVec, hz, zero_dotProduct]
  let evalForm : J → (CR8Vec K →ₗ[K] K) := fun j => {
    toFun := fun y => (x₀ ᵥ* alg.U j.1) ⬝ᵥ y
    map_add' := fun y₁ y₂ => dotProduct_add _ y₁ y₂
    map_smul' := fun r y => dotProduct_smul r _ y }
  obtain ⟨y₀, _, hy₀_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K (CR8Vec K)) evalForm (fun j => by
      obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (x₀ ᵥ* alg.U j.1) (hα_raw_ne j)
      exact ⟨y, Submodule.mem_top, by
        change (x₀ ᵥ* alg.U j.1) ⬝ᵥ y ≠ 0; rw [dotProduct_comm, hy]; exact one_ne_zero⟩)
  let γ : I → K := fun i => (x₀ ᵥ* alg.U i) ⬝ᵥ y₀
  have hγ_nz : ∀ j ∈ J, γ j ≠ 0 := fun j hj => hy₀_nz ⟨j, hj⟩
  let α : I → CR8Vec K := fun i => if hi : i ∈ J then (γ i)⁻¹ • (x₀ ᵥ* alg.U i) else 0
  have hα_y₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1 := fun j hj => by
    simp only [α, dif_pos hj, smul_dotProduct, smul_eq_mul]; exact inv_mul_cancel₀ (hγ_nz j hj)
  have hU_outer : ∀ j ∈ J, x₀ ᵥ* alg.U j = γ j • α j := fun j hj => by
    simp only [α, dif_pos hj, smul_smul, mul_inv_cancel₀ (hγ_nz j hj), one_smul]
  have hB9 : finrank K (sevenPlaneMapB alg J).range = 9 := alg.seven_plane_mapB_range_eq_nine F hF
  have hkerB4 : finrank K (sevenPlaneMapB alg J).ker = 4 := by
    have hrn := (sevenPlaneMapB alg J).finrank_range_add_finrank_ker
    rw [hB9, Module.finrank_fintype_fun_eq_card, hJ13] at hrn; omega
  -- `Q_rep = {C ∈ oldOutSubspace x₀ | C *ᵥ z_s = 0}` has dim 4 and complements `supportedTests G`!
  let Q_rep : Submodule K (CR8Mat K) := {
    carrier := {C | C ∈ oldOutSubspace x₀ ∧ C *ᵥ z_s = 0}
    zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
    add_mem' := fun h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, by simp [Matrix.add_mulVec, h1.2, h2.2]⟩
    smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1, by simp [Matrix.smul_mulVec, h.2]⟩ }
  have hCold_iff (C : CR8Mat K) : C ∈ oldOutSubspace x₀ ↔ C.transpose ∈ matricesInto (S := Fin 3) F := by
    constructor
    · intro hC; apply (mem_matricesInto F _).mpr; rintro _ ⟨v, rfl⟩
      rw [Matrix.vecMulLinear_apply, vecMul_transpose, hF_eq]
      change x₀ ⬝ᵥ (C *ᵥ v) = 0; rw [Matrix.dotProduct_mulVec, hC, zero_dotProduct]
    · intro hC; change x₀ ᵥ* C = 0; ext k
      have hk : C *ᵥ Pi.single k 1 ∈ F := by
        have hm := (mem_matricesInto F _).mp hC ⟨Pi.single k 1, rfl⟩
        simpa only [Matrix.vecMulLinear_apply, vecMul_transpose] using hm
      rw [hF_eq] at hk
      have hk' : x₀ ⬝ᵥ (C *ᵥ Pi.single k 1) = 0 := hk
      rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hk'
      exact hk'
  obtain ⟨hCold6, hT_le_Cold⟩ := alg.seven_plane_old_output_subspace_le F x₀ hx₀_ne hx₀_mem
  have hT_eq_cr : alg.toCoefficients.supportedTests G =
      ((vecMulVecBilin K K).flip s).range ⊓ oldOutSubspace x₀ := by
    let φ : F →ₗ[K] CR8Mat K := {
      toFun := fun v => vecMulVec v.1 s
      map_add' := fun u v => add_vecMulVec u.1 v.1 s
      map_smul' := fun c v => smul_vecMulVec_cr8 c v.1 s }
    have hφ_inj : Function.Injective φ := by
      intro u v h; apply Subtype.ext
      obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by simpa [funext_iff] using hs
      ext j; exact mul_right_cancel₀ hk (congrFun (congrFun h j) k)
    have hφ_le_T : φ.range ≤ alg.toCoefficients.supportedTests G := by
      rintro _ ⟨v, rfl⟩; exact hT_cr v.1 v.2
    have hφ_eq_T : φ.range = alg.toCoefficients.supportedTests G :=
      Submodule.eq_of_le_of_finrank_eq hφ_le_T
        (by rw [LinearMap.finrank_range_of_inj hφ_inj, hF, hT2])
    rw [← hφ_eq_T]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨⟨v.1, rfl⟩, hT_le_Cold (hT_cr v.1 v.2)⟩
    · rintro _ ⟨⟨v, rfl⟩, hv_old⟩
      have hvF : v ∈ F := by
        rw [hF_eq]; change x₀ ⬝ᵥ v = 0
        have hv_old' : x₀ ᵥ* vecMulVec v s = 0 := hv_old
        have h0 := congrFun hv_old' (Classical.choose (Function.ne_iff.mp hs))
        have hne := Classical.choose_spec (Function.ne_iff.mp hs)
        rw [vecMul_vecMulVec_cr8, Pi.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_right hne
      exact ⟨⟨v, hvF⟩, rfl⟩
  have hQrep_disj : Q_rep ⊓ alg.toCoefficients.supportedTests G = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro C ⟨hCQ, hCT⟩
    rw [hT_eq_cr] at hCT
    obtain ⟨⟨v, rfl⟩, _⟩ := hCT
    have hv0 : v = 0 := by
      have h : vecMulVec v s *ᵥ z_s = 0 := hCQ.2
      rw [vecMulVec_mulVec_cr8, dotProduct_comm, hsz, one_smul] at h; exact h
    simp [hv0, show vecMulVec (0 : CR8Vec K) s = 0 from by ext r c; simp [vecMulVec]]
  have hQrep_sup : Q_rep ⊔ alg.toCoefficients.supportedTests G = oldOutSubspace x₀ := by
    apply le_antisymm (sup_le (fun _ (hx : _ ∈ oldOutSubspace x₀ ∧ _) => hx.1) hT_le_Cold)
    intro C hC
    have hvF : C *ᵥ z_s ∈ F := by
      have h1 := (hCold_iff C).mp hC
      have h2 := (mem_matricesInto F _).mp h1 ⟨z_s, rfl⟩
      simpa only [Matrix.vecMulLinear_apply, vecMul_transpose] using h2
    have h1 : C - vecMulVec (C *ᵥ z_s) s ∈ Q_rep :=
      ⟨Submodule.sub_mem _ hC (hT_le_Cold (hT_cr _ hvF)),
       by rw [Matrix.sub_mulVec, vecMulVec_mulVec_cr8, dotProduct_comm, hsz, one_smul, sub_self]⟩
    rw [show C = (C - vecMulVec (C *ᵥ z_s) s) + vecMulVec (C *ᵥ z_s) s by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right (hT_cr _ hvF))
  have hQrep_dim : finrank K Q_rep = 4 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq Q_rep (alg.toCoefficients.supportedTests G)
    rw [hQrep_sup, hQrep_disj, finrank_bot, add_zero, hCold6, hT2] at hs; omega
  -- Map `qRep : Q_rep →ₗ[K] (J → K)` sends `C ↦ (fun j => γ j * trace (W j * C))` isomorphically onto `ker B_J`!
  let qRep : Q_rep →ₗ[K] (J → K) := {
    toFun := fun C j => γ j.1 * trace (alg.W j.1 * C.1)
    map_add' := fun C1 C2 => by ext j; simp [Matrix.mul_add, trace_add, mul_add]
    map_smul' := fun r C => by ext j; simp [Matrix.mul_smul, trace_smul, smul_eq_mul]; ring }
  have hqRep_inj : Function.Injective qRep := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro C hker
    have hCT : C.1 ∈ alg.toCoefficients.supportedTests G := by
      rw [Coefficients.mem_supportedTests]; intro j hjG
      have h0 : γ j * trace (alg.W j * C.1) = 0 := congrFun hker ⟨j, hjG⟩
      exact (mul_eq_zero.mp h0).resolve_left (hγ_nz j hjG)
    have hCbot : C.1 ∈ (⊥ : Submodule K (CR8Mat K)) := by rw [← hQrep_disj]; exact ⟨C.2, hCT⟩
    have h0 : C.1 = 0 := (Submodule.mem_bot K).mp hCbot
    exact Subtype.ext h0
  have hqRep_le_E : qRep.range ≤ (sevenPlaneExtMapE alg α J).ker := by
    rintro _ ⟨C, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro y
    apply Matrix.ext_iff_trace_mul_right.mpr; intro B
    simp only [LinearMap.zero_apply, Matrix.zero_mul, trace_zero]
    have htr0 : trace (C.1 * (B * vecMulVec y x₀)) = 0 := by
      rw [← Matrix.mul_assoc, trace_mul_vecMulVec_cr8, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_vecMul, show x₀ ᵥ* C.1 = 0 from C.2.1, Matrix.zero_vecMul, zero_dotProduct]
    have hform := alg.trace_identity (vecMulVec y x₀) B C.1
    rw [Matrix.mul_assoc, htr0] at hform
    have hsumG : (∑ i : I, trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B) * trace (alg.W i * C.1)) =
        ∑ j : J, trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B) * trace (alg.W j.1 * C.1) := by
      apply Finset.sum_congr_set J _ _ (fun _ _ => rfl)
      intro i hiJ
      have hiG : i ∈ G := not_not.mp hiJ
      have hxU : x₀ ᵥ* alg.U i = 0 := (hCold_iff (alg.U i)).mpr hiG
      rw [trace_mul_vecMulVec_cr8, Matrix.dotProduct_mulVec, hxU, zero_dotProduct, zero_mul, zero_mul]
    have hEeq : trace ((sevenPlaneExtMapE alg α J (qRep C)) y * B) =
        ∑ j : J, trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B) * trace (alg.W j.1 * C.1) := by
      simp only [sevenPlaneExtMapE, Fintype.linearCombination_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_mul, trace_sum]
      refine Finset.sum_congr (by ext; simp) fun j _ => ?_
      change trace ((qRep C j • ((α j.1 ⬝ᵥ y) • alg.V j.1)) * B) = _
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, qRep, LinearMap.coe_mk, AddHom.coe_mk]
      rw [trace_mul_vecMulVec_cr8, Matrix.dotProduct_mulVec, hU_outer j.1 j.2, smul_dotProduct, smul_eq_mul]
      ring
    rw [hEeq, ← hsumG, ← hform]
  have hkerE_le_kerB : (sevenPlaneExtMapE alg α J).ker ≤ (sevenPlaneMapB alg J).ker := by
    intro q hq
    exact seven_plane_ext_kernel_le_B_kernel alg α J y₀ hα_y₀ hq
  have hqRep_eq_kerB : qRep.range = (sevenPlaneMapB alg J).ker :=
    Submodule.eq_of_le_of_finrank_eq (hqRep_le_E.trans hkerE_le_kerB)
      (by rw [LinearMap.finrank_range_of_inj hqRep_inj, hQrep_dim, hkerB4])
  have hkerE_eq_kerB : (sevenPlaneExtMapE alg α J).ker = (sevenPlaneMapB alg J).ker :=
    le_antisymm hkerE_le_kerB (by rw [← hqRep_eq_kerB]; exact hqRep_le_E)
  have hinv_kerB : ∀ y : CR8Vec K, ∀ q ∈ (sevenPlaneMapB alg J).ker,
      sevenPlaneDiagOp (fun j : J => α j.1) y q ∈ (sevenPlaneMapB alg J).ker := by
    intro y q hq
    rw [← hkerE_eq_kerB] at hq
    exact (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J q).mp hq y
  -- Spectral split of `ker B_J` along `G_idx := image α`!
  let G_dirs : Finset (CR8Vec K) := Finset.univ.image (fun j : J => α j.1)
  let G_idx := ↥G_dirs
  let dirs : G_idx → CR8Vec K := Subtype.val
  have hdirs_inj : Function.Injective dirs := Subtype.val_injective
  let grp : J → G_idx := fun j => ⟨α j.1, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have hgrp_eq : ∀ j : J, α j.1 = dirs (grp j) := fun _ => rfl
  let K_g : G_idx → Submodule K (sevenPlaneMapB alg J).ker := fun g => {
    carrier := {q | ∀ j : J, grp j ≠ g → q.1 j = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun h1 h2 j hj => by simp [h1 j hj, h2 j hj]
    smul_mem' := fun c _ h j hj => by simp [h j hj] }
  -- Use `W56.seven_plane_diag_invariance_spectral_split` to get `∑ g, finrank (K_g g) = 4`!
  obtain ⟨G', _, dirs', K_g', proj', hdirs'_inj, hKg'_supp, hproj'_sum, hproj'_self, hproj'_orth⟩ :=
    seven_plane_diag_invariance_spectral_split (fun j : J => α j.1) (sevenPlaneMapB alg J).ker hinv_kerB
  have hKg_sup : (⨆ g : G_idx, K_g g) = ⊤ := by
    rw [eq_top_iff]; intro q _
    rw [← hproj'_sum q]
    refine Submodule.sum_mem _ (fun g' _ => ?_)
    by_cases h0 : (proj' g' q : (sevenPlaneMapB alg J).ker) = 0
    · rw [h0]; exact Submodule.zero_mem _
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, ((proj' g' q : (sevenPlaneMapB alg J).ker).1 j₀) ≠ 0 := by
        by_contra! hall; apply h0; apply Subtype.ext; ext j; exact hall j
      have hdg' : α j₀.1 = dirs' g' := by
        by_contra hne; exact hj₀ (hKg'_supp g' (proj' g' q) j₀ hne)
      let g : G_idx := grp j₀
      have hmem : (proj' g' q : (sevenPlaneMapB alg J).ker) ∈ K_g g := by
        intro j hj
        have hne : α j.1 ≠ dirs' g' := fun heq => hj (Subtype.ext (heq.trans hdg'.symm))
        exact hKg'_supp g' (proj' g' q) j hne
      exact Submodule.mem_iSup_of_mem g hmem
  have hKg_sum_dim : (∑ g : G_idx, finrank K (K_g g)) = 4 := by
    let σK : (∀ g : G_idx, K_g g) →ₗ[K] (sevenPlaneMapB alg J).ker := {
      toFun := fun x => ∑ g : G_idx, (x g : (sevenPlaneMapB alg J).ker)
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum] }
    have hinj : Function.Injective σK := by
      refine cr8_injective K (∀ g : G_idx, K_g g) (sevenPlaneMapB alg J).ker σK ?_
      intro x hx
      funext g
      apply Subtype.ext; apply Subtype.ext; funext j
      by_cases hj : grp j = g
      · have h0 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) j
        simp only [σK, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Finset.sum_apply] at h0
        rw [Finset.sum_eq_single g (fun h _ hne => (x h).2 j (by rw [hj]; exact hne.symm)) (by simp)] at h0
        exact h0
      · exact (x g).2 j hj
    have hsurj : Function.Surjective σK := by
      rw [← LinearMap.range_eq_top, ← hKg_sup]
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact Submodule.sum_mem _ (fun g _ => Submodule.mem_iSup_of_mem g (x g).2)
      · apply iSup_le; intro g v hv
        refine ⟨fun h => if hh : h = g then hh ▸ ⟨v, hv⟩ else 0, ?_⟩
        change ∑ h : G_idx, _ = v
        rw [Finset.sum_eq_single g (fun h _ hne => by simp [hne]) (by simp)]
        simp
    have heq := (LinearEquiv.ofBijective σK ⟨hinj, hsurj⟩).finrank_eq
    rw [hkerB4] at heq; exact (cr8_dimension K G_idx (fun g => K_g g)).symm.trans heq
  -- Group `B_g g := span {alg.V j | grp j = g}` and `U_g g := {C ∈ Q_rep | qRep C ∈ K_g g}`!
  let J_g : G_idx → Finset J := fun g => Finset.univ.filter (fun j : J => grp j = g)
  let B_g : G_idx → Submodule K (CR8Mat K) := fun g =>
    Submodule.span K (Set.range fun j : J_g g => alg.V j.1.1)
  have hBg_card_dim (g : G_idx) : (J_g g).card = finrank K (B_g g) + finrank K (K_g g) := by
    let ev : (J_g g → K) →ₗ[K] CR8Mat K := Fintype.linearCombination K (fun j : J_g g => alg.V j.1.1)
    have hrng : ev.range = B_g g := Fintype.range_linearCombination K _
    let ext0 : ev.ker →ₗ[K] K_g g := {
      toFun := fun c => ⟨⟨fun j => if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0, by
        have h0 : ∑ j : J, (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1 = 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => j ∈ J_g g)]
          have h2 : ∑ j ∈ Finset.univ.filter (fun j : J => j ∉ J_g g),
              (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1 = 0 :=
            Finset.sum_eq_zero (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          rw [h2, add_zero]
          have h1 : ∑ j ∈ Finset.univ.filter (fun j : J => j ∈ J_g g),
              (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1 =
              ∑ j : J_g g, c.1 j • alg.V j.1.1 := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.sum_coe_sort (J_g g) (fun j => (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1)]
            exact Finset.sum_congr rfl fun j _ => by rw [dif_pos j.2]
          have hker : ∑ j : J_g g, c.1 j • alg.V j.1.1 = 0 := by
            have hc2 := LinearMap.mem_ker.mp c.2
            dsimp only [ev] at hc2
            rw [Fintype.linearCombination_apply] at hc2
            exact hc2
          rw [h1]; exact hker
        rw [LinearMap.mem_ker, sevenPlaneMapB, Fintype.linearCombination_apply]
        convert h0⟩,
        fun j hj => by
          have hnot : j ∉ J_g g := fun hm => hj (Finset.mem_filter.mp hm).2
          simp [hnot]⟩
      map_add' := fun c1 c2 => by
        apply Subtype.ext; apply Subtype.ext; funext j
        change (if hj : j ∈ J_g g then (c1 + c2).1 ⟨j, hj⟩ else 0) =
          (if hj : j ∈ J_g g then c1.1 ⟨j, hj⟩ else 0) + (if hj : j ∈ J_g g then c2.1 ⟨j, hj⟩ else 0)
        by_cases hj : j ∈ J_g g
        · rw [dif_pos hj, dif_pos hj, dif_pos hj]
          exact congrFun (Submodule.coe_add c1 c2) ⟨j, hj⟩
        · rw [dif_neg hj, dif_neg hj, dif_neg hj, add_zero]
      map_smul' := fun r c => by
        apply Subtype.ext; apply Subtype.ext; funext j
        change (if hj : j ∈ J_g g then (r • c).1 ⟨j, hj⟩ else 0) =
          r • (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0)
        by_cases hj : j ∈ J_g g
        · rw [dif_pos hj, dif_pos hj]
          exact congrFun (Submodule.coe_smul r c) ⟨j, hj⟩
        · rw [dif_neg hj, dif_neg hj, smul_zero] }
    have hbij : Function.Bijective ext0 := by
      refine ⟨fun c1 c2 h => by
        apply Subtype.ext; funext ⟨j, hj⟩
        have h1 := congrFun (congrArg (fun x : K_g g => x.1.1) h) j
        simpa [ext0, hj] using h1,
        fun q => ?_⟩
      refine ⟨⟨fun j => q.1.1 j.1, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
        have h0 : ∑ j : J, q.1.1 j • alg.V j.1 = 0 := by
          have hq : q.1.1 ∈ (sevenPlaneMapB alg J).ker := q.1.2
          simp only [LinearMap.mem_ker, sevenPlaneMapB, Fintype.linearCombination_apply] at hq
          convert hq
        rw [← h0]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : J => grp j = g)]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g), q.1.1 j • alg.V j.1 = 0 :=
          Finset.sum_eq_zero (fun j hj => by rw [q.2 j (Finset.mem_filter.mp hj).2, zero_smul])
        rw [h2, add_zero]
        have hfilt : Finset.univ.filter (fun j : J => grp j = g) = J_g g := rfl
        rw [hfilt]
        exact (Finset.sum_coe_sort (J_g g) (fun j => q.1.1 j • alg.V j.1)).symm
      · apply Subtype.ext; apply Subtype.ext; funext j
        dsimp only [ext0, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hj : j ∈ J_g g
        · rw [dif_pos hj]
        · have hne : grp j ≠ g := fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
          rw [dif_neg hj, q.2 j hne]
    have hker_eq := (LinearEquiv.ofBijective ext0 hbij).finrank_eq
    have hrn := ev.finrank_range_add_finrank_ker
    rw [hrng, hker_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    omega
  have hBg_sum_dim : (∑ g : G_idx, finrank K (B_g g)) = 9 := by
    have hsum_card : (∑ g : G_idx, (J_g g).card) = 13 := by
      have h := sum_card_fiber_eq_card_cr8 grp
      rwa [hJ13] at h
    have hsum_add : (∑ g : G_idx, (J_g g).card) =
        (∑ g : G_idx, finrank K (B_g g)) + (∑ g : G_idx, finrank K (K_g g)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => hBg_card_dim g
    rw [hsum_card, hKg_sum_dim] at hsum_add; omega
  have hBg_sup : (⨆ g : G_idx, B_g g) = ⊤ := by
    have htop : (sevenPlaneMapB alg J).range = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hB9, Module.finrank_matrix, Fintype.card_fin]; norm_num)
    rw [← htop]
    apply le_antisymm (le_top.trans (by rw [htop]))
    rintro _ ⟨c, rfl⟩
    rw [sevenPlaneMapB, Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    have hm : j ∈ J_g (grp j) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
    exact Submodule.mem_iSup_of_mem (grp j)
      (Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨⟨j, hm⟩, rfl⟩))
  -- Direct-sum projections `P_g`, outer-row maps `L_g`, and trace-dual spaces `D_g`!
  obtain ⟨P_g, hPg_mem, hPg_sum, hPg_self, hPg_orth⟩ :=
    exists_direct_sum_projections_cr8 B_g hBg_sup (by rw [hBg_sum_dim, Module.finrank_matrix, Fintype.card_fin]; norm_num)
  let L_g : G_idx → (CR8Vec K →ₗ[K] CR8Mat K) := fun g => {
    toFun := fun f => ∑ j : J_g g, (γ j.1.1 * trace (alg.W j.1.1 * vecMulVec x_star f)) • alg.V j.1.1
    map_add' := fun f1 f2 => by
      simp only [vecMulVec_add_cr8, Matrix.mul_add, trace_add, mul_add, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r f => by
      simp only [vecMulVec_smul_cr8, Matrix.mul_smul, trace_smul, smul_eq_mul,
        RingHom.id_apply, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl; intro j _; congr 1; ring }
  have hPg_outer (g : G_idx) (y f : CR8Vec K) :
      P_g g (vecMulVec y f) = (dirs g ⬝ᵥ y) • L_g g f := by
    have hrot := alg.rotate.rotate.exact_formula (vecMulVec x_star f) (vecMulVec y x₀)
    change vecMulVec y x₀ * vecMulVec x_star f =
      ∑ i : I, (trace (alg.W i * vecMulVec x_star f) *
        trace (alg.U i * vecMulVec y x₀)) • alg.V i at hrot
    have hlhs : vecMulVec y x₀ * vecMulVec x_star f = vecMulVec y f := by
      rw [vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, dotProduct_comm x₀ x_star, hx_star, one_smul]
    rw [hlhs] at hrot
    have h1 := congrArg (P_g g) hrot
    rw [map_sum] at h1
    rw [h1]
    have hsumJ : (∑ i : I, P_g g ((trace (alg.W i * vecMulVec x_star f) *
        trace (alg.U i * vecMulVec y x₀)) • alg.V i)) =
        ∑ j : J, P_g g ((trace (alg.W j.1 * vecMulVec x_star f) *
          trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1) := by
      apply Finset.sum_congr_set J _ _ (fun _ _ => rfl)
      intro i hiJ
      have hxU : x₀ ᵥ* alg.U i = 0 := (hCold_iff (alg.U i)).mpr (not_not.mp hiJ)
      have htrU : trace (alg.U i * vecMulVec y x₀) = 0 := by
        rw [trace_mul_vecMulVec_cr8, Matrix.dotProduct_mulVec, hxU, zero_dotProduct]
      rw [htrU, mul_zero, zero_smul, map_zero]
    rw [hsumJ]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp j = g)]
    have hnotg : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g),
        P_g g ((trace (alg.W j.1 * vecMulVec x_star f) *
          trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hne : grp j ≠ g := (Finset.mem_filter.mp hj).2
      have hmem : alg.V j.1 ∈ B_g (grp j) :=
        Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩, rfl⟩
      rw [map_smul, hPg_orth g (grp j) hne.symm _ hmem, smul_zero]
    rw [hnotg, add_zero]
    change (∑ j ∈ J_g g, P_g g ((trace (alg.W j.1 * vecMulVec x_star f) *
      trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1)) = _
    rw [← Finset.sum_coe_sort (J_g g)]
    simp only [L_g, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem : alg.V j.1.1 ∈ B_g g := Submodule.subset_span ⟨j, rfl⟩
    have htrU : trace (alg.U j.1.1 * vecMulVec y x₀) = γ j.1.1 * (dirs g ⬝ᵥ y) := by
      rw [trace_mul_vecMulVec_cr8, Matrix.dotProduct_mulVec, hU_outer j.1.1 j.1.2,
        hgrp_eq j.1, (Finset.mem_filter.mp j.2).2, smul_dotProduct, smul_eq_mul, dotProduct_comm]
    rw [map_smul, hPg_self g _ hmem, htrU, smul_smul]
    congr 1; ring
  have hLg_rng (g : G_idx) : (L_g g).range = B_g g := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    · intro b hb
      have hb_eq : b = ∑ r : Fin 3, ∑ c : Fin 3, b r c • vecMulVec (Pi.single r 1) (Pi.single c 1) := by
        ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
      rw [← hPg_self g b hb, hb_eq, map_sum]
      refine Submodule.sum_mem _ (fun r _ => ?_)
      rw [map_sum]
      refine Submodule.sum_mem _ (fun c _ => ?_)
      rw [map_smul, hPg_outer]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨Pi.single c 1, rfl⟩)
  have hr_le3 (g : G_idx) : finrank K (B_g g) ≤ 3 := by
    rw [← hLg_rng g]
    have h := (L_g g).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; omega
  -- Dual direct sum `D_g`, projections `Pd`, and `Z_g`!
  let D_g : G_idx → Submodule K (CR8Mat K) := fun g =>
    { carrier := {M | ∀ h : G_idx, h ≠ g → ∀ b ∈ B_g h, trace (M.transpose * b) = 0}
      zero_mem' := fun _ _ _ _ => by simp
      add_mem' := fun h1 h2 h hne b hb => by
        rw [Matrix.transpose_add, Matrix.add_mul, trace_add, h1 h hne b hb, h2 h hne b hb, add_zero]
      smul_mem' := fun c _ h1 h hne b hb => by
        rw [Matrix.transpose_smul, Matrix.smul_mul, trace_smul, h1 h hne b hb, smul_zero] }
  obtain ⟨Pd, hPd_mem, hPd_sum, hPd_self, hPd_orth, hPd_adj, hDg_dim, hDg_vec⟩ :=
    exists_dual_direct_sum_cr8 B_g P_g hPg_mem hPg_sum hPg_self hPg_orth dirs L_g hPg_outer
  -- Old-output test space `U_g g ≤ Q_rep` via inverse of `qRep : Q_rep ≃ₗ[K] ker B_J`!
  let qEquiv : Q_rep ≃ₗ[K] (sevenPlaneMapB alg J).ker :=
    LinearEquiv.ofBijective
      (qRep.codRestrict (sevenPlaneMapB alg J).ker (fun C => by rw [← hqRep_eq_kerB]; exact ⟨C, rfl⟩))
      ⟨fun C1 C2 h => hqRep_inj (congrArg Subtype.val h),
       fun ⟨q, hq⟩ => by
         rw [← hqRep_eq_kerB] at hq
         obtain ⟨C, hC⟩ := hq
         exact ⟨C, Subtype.ext hC⟩⟩
  let U_g : G_idx → Submodule K (CR8Mat K) := fun g =>
    ((K_g g).map qEquiv.symm.toLinearMap).map Q_rep.subtype
  have hUg_dim (g : G_idx) : finrank K (U_g g) = finrank K (K_g g) := by
    rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
  have hUg_le_Qrep (g : G_idx) : U_g g ≤ Q_rep := Submodule.map_subtype_le _ _
  have hUg_vanish (g : G_idx) (C : CR8Mat K) (hC : C ∈ U_g g) (j : J) (hj : grp j ≠ g) :
      trace (alg.W j.1 * C) = 0 := by
    obtain ⟨C', ⟨q, hqK, rfl⟩, rfl⟩ := hC
    have hq0 : q.1 j = 0 := hqK j hj
    have hq_eq : qRep (qEquiv.symm q) j = q.1 j :=
      congrFun (congrArg Subtype.val (qEquiv.apply_symm_apply q)) j
    rw [hq0] at hq_eq
    exact (mul_eq_zero.mp hq_eq).resolve_left (hγ_nz j.1 j.2)
  -- §2: Every `C ∈ U_g g` maps `{A * C | A}` into `P ⊔ B_g g`, forcing `C.rank ≤ 1` and `d_g g ≤ 1`!
  have hAC_mem_P_Bg (g : G_idx) (C : CR8Mat K) (hC : C ∈ U_g g) (A : CR8Mat K) :
      A * C ∈ P ⊔ B_g g := by
    have hrot := alg.rotate.rotate.exact_formula C A
    change A * C = ∑ i : I, (trace (alg.W i * C) * trace (alg.U i * A)) • alg.V i at hrot
    rw [hrot]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hiG : i ∈ G
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiG, rfl⟩))
    · by_cases hgrp : grp ⟨i, hiG⟩ = g
      · have hm : (⟨i, hiG⟩ : J) ∈ J_g g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgrp⟩
        exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨i, hiG⟩, hm⟩, rfl⟩))
      · rw [hUg_vanish g C hC ⟨i, hiG⟩ hgrp, zero_mul, zero_smul]; exact Submodule.zero_mem _
  -- Helper: no subspace `S ≤ B₀` of dim `≥ 4` (with `S = B₀`, dim 6) can fit in `P ⊔ B_g g`!
  have hB0_not_le_P_Bg (g : G_idx) : ¬ (B₀ ≤ P ⊔ B_g g) := by
    intro hle
    have hq_le : B₀.map P.mkQ ≤ (B_g g).map P.mkQ := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨p, hp, bg, hbg, rfl⟩ := Submodule.mem_sup.mp (hle hb)
      refine ⟨bg, hbg, ?_⟩
      have hp0 : P.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hp
      rw [map_add, hp0, zero_add]
    have hker : (P.mkQ.domRestrict B₀).ker = (P ⊓ B₀).comap B₀.subtype := by
      ext ⟨b, hb⟩; simp [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
    have hdim_lhs : finrank K (B₀.map P.mkQ) + finrank K E = 6 := by
      have hrn := (P.mkQ.domRestrict B₀).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict, hker, hPE_inf] at hrn
      have hk : finrank K (E.comap B₀.subtype) = finrank K E := by
        have hmap : (E.comap B₀.subtype).map B₀.subtype = E :=
          map_comap_subtype_eq_cr8 hE_le_B0
        rw [← Submodule.finrank_map_subtype_eq B₀, hmap]
      rw [hk, hB0_dim] at hrn; exact hrn
    have hdim_rhs : finrank K ((B_g g).map P.mkQ) ≤ 3 :=
      (Submodule.finrank_map_le P.mkQ (B_g g)).trans (hr_le3 g)
    have hm := Submodule.finrank_mono hq_le
    omega
  have hUg_rank_le_one (g : G_idx) (C : CR8Mat K) (hC : C ∈ U_g g) : C.rank ≤ 1 := by
    by_contra hgt
    have hCQ : C ∈ Q_rep := hUg_le_Qrep g hC
    -- `C.vecMulLinear.range ≤ coordinateHyperplane z_s` (dim 2), and `C.rank ≥ 2`, so equality!
    have hrow_le : C.vecMulLinear.range ≤ coordinateHyperplane z_s := by
      rintro _ ⟨u, rfl⟩
      change z_s ⬝ᵥ (u ᵥ* C) = 0
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, hCQ.2, dotProduct_zero]
    have hZ0_dim : finrank K (coordinateHyperplane z_s) = 2 := by
      have hz0 : z_s ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [h] using hsz)
      have hh := finrank_coordinateHyperplane_add_one z_s hz0
      rw [Fintype.card_fin] at hh; omega
    have hrow_dim : finrank K C.vecMulLinear.range = C.rank := by
      rw [← matrix_rank_eq_finrank_rowRange]
    have hrow_eq : C.vecMulLinear.range = coordinateHyperplane z_s :=
      Submodule.eq_of_le_of_finrank_eq hrow_le (by have := Submodule.finrank_mono hrow_le; omega)
    -- Therefore `{A * C | A}` contains ALL of `B₀ = {M | M *ᵥ z_s = 0}`!
    apply hB0_not_le_P_Bg g
    intro M hM0
    have hM_rows (r : Fin 3) : M r ∈ C.vecMulLinear.range := by
      rw [hrow_eq]; change z_s ⬝ᵥ M r = 0
      rw [dotProduct_comm]; exact congrFun hM0 r
    choose u hu using hM_rows
    let A : CR8Mat K := Matrix.of fun r k => u r k
    have hAC : A * C = M := by
      ext r c
      have h := congrFun (hu r) c
      simpa [A, Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using h
    rw [← hAC]
    exact hAC_mem_P_Bg g C hC A
  -- Hence `d_g g ≤ 1` for EVERY `g : G_idx`!
  have hd_le_one (g : G_idx) : finrank K (K_g g) ≤ 1 := by
    by_contra hgt
    have hUg2 : 2 ≤ finrank K (U_g g) := by rw [hUg_dim]; omega
    rcases rank_le_one_space_common_factor (U_g g) (hUg_rank_le_one g) with ⟨x, hx⟩ | ⟨f_g, hf_g⟩
    · -- Case 2a: common left factor `x` (`U_g g = x ⊗ Z₀*`), so `{A * C | A, C ∈ U_g g} ⊇ B₀`!
      have hx0 : x ≠ 0 := by
        intro hz
        have hbot : U_g g = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro C hC
          obtain ⟨y, hy⟩ := hx C hC; rw [← hy, hz]; ext r c; simp [vecMulVec_apply]
        rw [hbot, finrank_bot] at hUg2; omega
      let R_g : Submodule K (CR8Vec K) := {
        carrier := {y | vecMulVec x y ∈ U_g g}
        zero_mem' := by simp [show vecMulVec x (0 : CR8Vec K) = 0 from by ext r c; simp [vecMulVec]]
        add_mem' := fun h1 h2 => by change vecMulVec x (_ + _) ∈ U_g g; rw [vecMulVec_add_cr8]; exact Submodule.add_mem _ h1 h2
        smul_mem' := fun c _ h => by change vecMulVec x (_ • _) ∈ U_g g; rw [vecMulVec_smul_cr8]; exact Submodule.smul_mem _ c h }
      have hRg_dim : finrank K R_g = finrank K (U_g g) := by
        let eR : R_g →ₗ[K] U_g g := {
          toFun := fun y => ⟨vecMulVec x y.1, y.2⟩
          map_add' := fun y1 y2 => Subtype.ext (vecMulVec_add_cr8 x y1.1 y2.1)
          map_smul' := fun c y => Subtype.ext (vecMulVec_smul_cr8 c x y.1) }
        have hbij : Function.Bijective eR :=
          ⟨fun y1 y2 h => Subtype.ext (fixedColumnMap_injective hx0 (congrArg Subtype.val h)),
           fun ⟨C, hC⟩ => by obtain ⟨y, hy⟩ := hx C hC; exact ⟨⟨y, by change vecMulVec x y ∈ U_g g; rwa [hy]⟩, Subtype.ext hy⟩⟩
        exact (LinearEquiv.ofBijective eR hbij).finrank_eq
      have hRg_le : R_g ≤ coordinateHyperplane z_s := by
        intro y hy
        have hCQ := (hUg_le_Qrep g hy).2
        rw [vecMulVec_mulVec_cr8] at hCQ
        change z_s ⬝ᵥ y = 0; rw [dotProduct_comm]
        exact (smul_eq_zero.mp hCQ).resolve_right hx0
      have hZ0_dim : finrank K (coordinateHyperplane z_s) = 2 := by
        have hz0 : z_s ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [h] using hsz)
        have hh := finrank_coordinateHyperplane_add_one z_s hz0; rw [Fintype.card_fin] at hh; omega
      have hRg_eq : R_g = coordinateHyperplane z_s :=
        Submodule.eq_of_le_of_finrank_eq hRg_le (by have hm := Submodule.finrank_mono hRg_le; rw [hRg_dim, hZ0_dim] at hm ⊢; omega)
      apply hB0_not_le_P_Bg g
      intro M hM0
      obtain ⟨p, hp⟩ := exists_dotProduct_eq_one x hx0
      have hM_sum : M = ∑ r : Fin 3, vecMulVec (Pi.single r 1) (M r) := by
        ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
      rw [hM_sum]
      refine Submodule.sum_mem _ (fun r _ => ?_)
      have hMr : M r ∈ R_g := by rw [hRg_eq]; change z_s ⬝ᵥ M r = 0; rw [dotProduct_comm]; exact congrFun hM0 r
      have hAC : vecMulVec (Pi.single r 1) p * vecMulVec x (M r) = vecMulVec (Pi.single r 1) (M r) := by
        rw [vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, hp, one_smul]
      rw [← hAC]
      exact hAC_mem_P_Bg g (vecMulVec x (M r)) hMr (vecMulVec (Pi.single r 1) p)
    · -- Case 2b: common right factor `f_g` (`U_g g = F ⊗ K f_g`) -> `|J \ J_g g| ≥ 8` in a cross, contradicting `≤ 7`!
      have hfg0 : f_g ≠ 0 := by
        intro hz
        have hbot : U_g g = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro C hC
          obtain ⟨x, hx⟩ := hf_g C hC; rw [← hx, hz]; ext r c; simp [vecMulVec_apply]
        rw [hbot, finrank_bot] at hUg2; omega
      let L_g' : Submodule K (CR8Vec K) := {
        carrier := {v | vecMulVec v f_g ∈ U_g g}
        zero_mem' := by simp [show vecMulVec (0 : CR8Vec K) f_g = 0 from by ext r c; simp [vecMulVec]]
        add_mem' := fun h1 h2 => by change vecMulVec (_ + _) f_g ∈ U_g g; rw [add_vecMulVec]; exact Submodule.add_mem _ h1 h2
        smul_mem' := fun c _ h => by change vecMulVec (_ • _) f_g ∈ U_g g; rw [smul_vecMulVec_cr8]; exact Submodule.smul_mem _ c h }
      have hLg'_dim : finrank K L_g' = finrank K (U_g g) := by
        let eL : L_g' →ₗ[K] U_g g := {
          toFun := fun v => ⟨vecMulVec v.1 f_g, v.2⟩
          map_add' := fun v1 v2 => Subtype.ext (add_vecMulVec v1.1 v2.1 f_g)
          map_smul' := fun c v => Subtype.ext (smul_vecMulVec_cr8 c v.1 f_g) }
        have hbij : Function.Bijective eL :=
          ⟨fun v1 v2 h => by
            apply Subtype.ext
            obtain ⟨k, hk⟩ : ∃ k, f_g k ≠ 0 := by simpa [funext_iff] using hfg0
            ext r; exact mul_right_cancel₀ hk (congrFun (congrFun (congrArg Subtype.val h) r) k),
           fun ⟨C, hC⟩ => by obtain ⟨v, hv⟩ := hf_g C hC; exact ⟨⟨v, by change vecMulVec v f_g ∈ U_g g; rwa [hv]⟩, Subtype.ext hv⟩⟩
        exact (LinearEquiv.ofBijective eL hbij).finrank_eq
      have hLg'_le_F : L_g' ≤ F := by
        intro v hv
        have h1 := (hCold_iff (vecMulVec v f_g)).mp (hUg_le_Qrep g hv).1
        obtain ⟨k, hk⟩ : ∃ k, f_g k ≠ 0 := by simpa [funext_iff] using hfg0
        have hm := (mem_matricesInto F _).mp h1 ⟨Pi.single k 1, rfl⟩
        rw [Matrix.vecMulLinear_apply, vecMul_transpose, Matrix.mulVec_single_one] at hm
        have hcol : (vecMulVec v f_g).col k = f_g k • v := by ext r; simp [vecMulVec_apply, mul_comm]
        rw [hcol] at hm
        have := F.smul_mem (f_g k)⁻¹ hm
        rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
      have hLg'_eq_F : L_g' = F :=
        Submodule.eq_of_le_of_finrank_eq hLg'_le_F (by have hm := Submodule.finrank_mono hLg'_le_F; rw [hLg'_dim, hF] at hm ⊢; omega)
      have hfg_zs : f_g ⬝ᵥ z_s = 0 := by
        have hFne : F ≠ ⊥ := fun h => by rw [h, finrank_bot] at hF; omega
        obtain ⟨v, hvF, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
        have hmem : vecMulVec v f_g ∈ U_g g := by change v ∈ L_g'; rwa [hLg'_eq_F]
        have h2 := (hUg_le_Qrep g hmem).2
        rw [vecMulVec_mulVec_cr8] at h2
        exact (smul_eq_zero.mp h2).resolve_right hv0
      have hli_sf : LinearIndependent K ![s, f_g] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        have hdot : (a • s + b • f_g) ⬝ᵥ z_s = 0 := by rw [hab, zero_dotProduct]
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm s z_s, hsz, hfg_zs] at hdot
        have ha : a = 0 := by simpa using hdot
        rw [ha, zero_smul, zero_add] at hab
        exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hfg0⟩
      have horth_sf : finrank K (coordinateOrthogonal (Submodule.span K ({s, f_g} : Set (CR8Vec K)))) = 1 := by
        have hsp2 : finrank K (Submodule.span K ({s, f_g} : Set (CR8Vec K))) = 2 := by
          have hr : Set.range (![s, f_g] : Fin 2 → CR8Vec K) = {s, f_g} := by ext v; simp [eq_comm, or_comm]
          rw [← hr, finrank_span_eq_card hli_sf, Fintype.card_fin]
        rw [finrank_coordinateOrthogonal, Fintype.card_fin, hsp2]
      have horth_sf_ne : coordinateOrthogonal (Submodule.span K ({s, f_g} : Set (CR8Vec K))) ≠ ⊥ :=
        fun h => by rw [h, finrank_bot] at horth_sf; omega
      obtain ⟨z_g, hzg_mem, hzg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_sf_ne
      have hzs_g : s ⬝ᵥ z_g = 0 := hzg_mem s (Submodule.subset_span (by simp))
      have hzf_g : f_g ⬝ᵥ z_g = 0 := hzg_mem f_g (Submodule.subset_span (by simp))
      -- Every `j ∈ J \ J_g g` has `alg.W j ∈ crossSubspace x₀ z_g`!
      let S_out : Set I := {i : I | ∃ hi : i ∈ J, grp ⟨i, hi⟩ ≠ g}
      have hSout_sub : S_out ⊆ {i : I | alg.W i ∈ crossSubspace x₀ z_g} := by
        rintro i ⟨hiJ, hne⟩
        apply mem_crossSubspace_of_two_killed_rows_cr8 F x₀ hx₀_ne hF_eq s f_g hli_sf z_g hzg0 hzs_g hzf_g
        · intro v hvF
          have h0 := (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hvF) i hiJ
          simpa [Coefficients.gamma, traceCoordinates, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
            dotProduct_comm] using h0
        · intro v hvF
          have h0 := hUg_vanish g (vecMulVec v f_g) (by change v ∈ L_g'; rwa [hLg'_eq_F]) ⟨i, hiJ⟩ hne
          simpa [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] using h0
      have hSout_card : S_out.ncard = 13 - (J_g g).card := by
        let fsub : Finset J := Finset.univ.filter (fun j : J => grp j ≠ g)
        have hfcard : fsub.card = 13 - (J_g g).card := by
          have hadd := card_filter_add_card_filter_not_cr8 (fun j : J => grp j = g)
          have hfeq : fsub = Finset.univ.filter (fun a : J => ¬ grp a = g) := by
            ext j; simp [fsub, Ne]
          rw [hJ13, ← hfeq] at hadd; dsimp only [J_g]; omega
        have heq : S_out = Subtype.val '' (fsub : Set J) := by
          ext i; simp [S_out, fsub]
        rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hfcard]
      have hJg_le5 : (J_g g).card ≤ 5 := by
        have h1 := hBg_card_dim g; have h2 := hr_le3 g
        have h3 : finrank K (K_g g) ≤ 2 := by
          rw [← hUg_dim, ← hLg'_dim, hLg'_eq_F, hF]
        omega
      have hle7 := (Set.ncard_le_ncard hSout_sub (Set.toFinite _)).trans
        (alg.cross_subspace_capacity_le_seven hl x₀ z_g hx₀_ne hzg0)
      omega
  -- Now `∀ g, d_g g ≤ 1` and `∑ d_g g = 4`: define `act := {g | finrank K (K_g g) = 1}`, `act.card = 4`!
  let act : Finset G_idx := Finset.univ.filter (fun g => finrank K (K_g g) = 1)
  have hact_card : act.card = 4 := by
    have h1 : (∑ g ∈ act, 1) = 4 := by
      rw [← hKg_sum_dim, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => finrank K (K_g g) = 1)]
      have hz : ∑ g ∈ Finset.univ.filter (fun g => ¬ finrank K (K_g g) = 1), finrank K (K_g g) = 0 :=
        Finset.sum_eq_zero (fun g hg => by
          have hle := hd_le_one g; have hne := (Finset.mem_filter.mp hg).2; omega)
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun g hg => (Finset.mem_filter.mp hg).2.symm
    simpa using h1
  -- Extract rank-1 generator `vecMulVec (x_act g) (f_act g)` for every `g ∈ act`!
  have hex_act (g : G_idx) (hg : g ∈ act) :
      ∃ x f : CR8Vec K, x ∈ F ∧ x ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ z_s = 0 ∧
        vecMulVec x f ∈ U_g g ∧ U_g g = Submodule.span K {vecMulVec x f} := by
    have hdim1 : finrank K (U_g g) = 1 := by rw [hUg_dim]; exact (Finset.mem_filter.mp hg).2
    have hUg_ne : U_g g ≠ ⊥ := fun h => by rw [h, finrank_bot] at hdim1; omega
    obtain ⟨C, hCU, hC0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUg_ne
    obtain ⟨x, f, hxf⟩ := exists_vecMulVec_of_rank_le_one C (hUg_rank_le_one g C hCU)
    have hx0 : x ≠ 0 := fun h => hC0 (by rw [← hxf, h]; ext r c; simp [vecMulVec_apply])
    have hf0 : f ≠ 0 := fun h => hC0 (by rw [← hxf, h]; ext r c; simp [vecMulVec_apply])
    have hCQ : vecMulVec x f ∈ Q_rep := by rw [hxf]; exact hUg_le_Qrep g hCU
    have hxF : x ∈ F := by
      have h1 := (hCold_iff (vecMulVec x f)).mp hCQ.1
      obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by simpa [funext_iff] using hf0
      have hm := (mem_matricesInto F _).mp h1 ⟨Pi.single k 1, rfl⟩
      rw [Matrix.vecMulLinear_apply, vecMul_transpose, Matrix.mulVec_single_one] at hm
      have hcol : (vecMulVec x f).col k = f k • x := by ext r; simp [vecMulVec_apply, mul_comm]
      rw [hcol] at hm
      have := F.smul_mem (f k)⁻¹ hm; rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
    have hfz : f ⬝ᵥ z_s = 0 := by
      have h2 := hCQ.2; rw [vecMulVec_mulVec_cr8] at h2
      exact (smul_eq_zero.mp h2).resolve_right hx0
    exact ⟨x, f, hxF, hx0, hf0, hfz, by rw [hxf]; exact hCU,
      eq_span_singleton_of_mem_of_finrank_eq_one hdim1 (by rw [hxf]; exact hCU) (by rw [hxf]; exact hC0)⟩
  choose x_act f_act hact_spec using fun g : act => hex_act g.1 g.2
  -- Also prove `D_g g ⊓ P^⊥ = ⊥` (`eight_plane_common_row.md` §2 final paragraph)!
  have hDg_orth_P_bot (g : G_idx) (M : CR8Mat K) (hMD : M ∈ D_g g)
      (hMP : ∀ b ∈ P, trace (M.transpose * b) = 0) : M = 0 := by
    by_contra hM0
    obtain ⟨z, rfl⟩ := hDg_vec g M hMD
    have hz0 : z ≠ 0 := fun hz => hM0 (by rw [hz]; ext r c; simp [vecMulVec_apply])
    have hzs0 : s ⬝ᵥ z = 0 := by
      have h1 := hMP (vecMulVec y₀ s) (hBs_le_P ⟨y₀, rfl⟩)
      rw [trace_transpose_mul_vecMulVec_cr8, vecMulVec_mulVec_cr8] at h1
      have hdy : dirs g ⬝ᵥ y₀ = 1 := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp g.2
        dsimp only [dirs]; rw [← hj]; exact hα_y₀ j.1 j.2
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm y₀, hdy, mul_one, dotProduct_comm] at h1
      exact h1
    -- Contracting `B = Mᵀ = vecMulVec z (dirs g)` kills ALL `i ∈ G` and ALL `h ≠ g`,
    -- leaving only `J_g g`, whose `Q_rep`-pairing has rank `≤ d_g g ≤ 1` vs `2`-D `F ⊗ K z`!
    let B : CR8Mat K := (vecMulVec (dirs g) z).transpose
    have hB_eq : B = vecMulVec z (dirs g) := by ext r c; simp [B, vecMulVec_apply, mul_comm]
    have hdy : dirs g ⬝ᵥ y₀ = 1 := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp g.2; dsimp only [dirs]; rw [← hj]; exact hα_y₀ j.1 j.2
    -- for EVERY `C ∈ U_g h` (`h ≠ g`), `trace ((C * B) * A) = 0` for ALL `A`, so `C * B = 0`,
    -- i.e. `C *ᵥ z = 0`!!
    have hCB_zero (h : G_idx) (hne : h ≠ g) (C : CR8Mat K) (hC : C ∈ U_g h) : C *ᵥ z = 0 := by
      have hCB : C * B = 0 := by
        apply Matrix.ext_iff_trace_mul_right.mpr; intro A
        have hf : trace ((C * B) * A) =
            ∑ i : I, trace (alg.U i * A) * trace (alg.V i * B) * trace (alg.W i * C) :=
          alg.trace_identity A B C
        rw [Matrix.zero_mul, trace_zero, hf]
        apply Finset.sum_eq_zero; intro i _
        by_cases hiG : i ∈ G
        · have h0 : trace (alg.V i * B) = 0 := by
            rw [Matrix.trace_mul_comm]; exact hMP (alg.V i) (Submodule.subset_span ⟨i, hiG, rfl⟩)
          simp [h0]
        · by_cases hgr : grp ⟨i, hiG⟩ = g
          · rw [hUg_vanish h C hC ⟨i, hiG⟩ (by rw [hgr]; exact hne.symm), mul_zero]
          · have h0 : trace (alg.V i * B) = 0 := by
              rw [Matrix.trace_mul_comm]
              exact hMD (grp ⟨i, hiG⟩) hgr (alg.V i)
                (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩)
            simp [h0]
      -- Since `B = vecMulVec z (dirs g)` and `dirs g ≠ 0`, `C * B = vecMulVec (C *ᵥ z) (dirs g) = 0 ⇒ C *ᵥ z = 0`!
      have hdg0 : dirs g ≠ 0 := fun hz => (one_ne_zero : (1 : K) ≠ 0) (by simpa [hz] using hdy)
      rw [hB_eq, Matrix.mul_vecMulVec] at hCB
      obtain ⟨k, hk⟩ : ∃ k, dirs g k ≠ 0 := by simpa [funext_iff] using hdg0
      ext r
      have hrk : (C *ᵥ z) r * dirs g k = 0 := by
        simpa [vecMulVec_apply, Matrix.zero_apply] using congrFun (congrFun hCB r) k
      exact (mul_eq_zero.mp hrk).resolve_right hk
    -- Therefore `ev_z : Q_rep →ₗ[K] F` (`C ↦ C *ᵥ z`) vanishes on `⨆ h ≠ g, U_g h` (`dim ≥ 3`),
    -- so `finrank ev_z.range ≤ 4 - 3 = 1`! Yet `ev_z` is SURJECTIVE onto 2D `F`!
    let ev_z : Q_rep →ₗ[K] CR8Vec K := {
      toFun := fun C => C.1 *ᵥ z
      map_add' := fun C1 C2 => Matrix.add_mulVec C1.1 C2.1 z
      map_smul' := fun r C => Matrix.smul_mulVec r C.1 z }
    have hev_surj : F ≤ ev_z.range := by
      intro v hvF
      obtain ⟨f_z, hfz_1, hfz_0⟩ : ∃ f_z : CR8Vec K, f_z ⬝ᵥ z = 1 ∧ f_z ⬝ᵥ z_s = 0 := by
        have hli : LinearIndependent K ![z_s, z] := by
          rw [LinearIndependent.pair_iff]; intro a b hab
          have hdot : s ⬝ᵥ (a • z_s + b • z) = 0 := by rw [hab, dotProduct_zero]
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm s z_s, hsz, hzs0] at hdot
          have ha : a = 0 := by simpa using hdot
          rw [ha, zero_smul, zero_add] at hab
          exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hz0⟩
        obtain ⟨M, hM0, hM1⟩ := exists_unit_cols_from_pair_w62 z_s z hli
        refine ⟨fun k => M.inv 1 k, ?_, ?_⟩
        · have h := congrFun (congrFun M.inv_val 1) 1
          simpa [Matrix.mul_apply, dotProduct, ← hM1] using h
        · have h := congrFun (congrFun M.inv_val 1) 0
          simpa [Matrix.mul_apply, dotProduct, ← hM0] using h
      have hC_Q : vecMulVec v f_z ∈ Q_rep := by
        refine ⟨(hCold_iff _).mpr ?_, ?_⟩
        · apply (mem_matricesInto F _).mpr; rintro _ ⟨u, rfl⟩
          rw [Matrix.vecMulLinear_apply, vecMul_transpose, vecMulVec_mulVec_cr8]
          exact F.smul_mem _ hvF
        · rw [vecMulVec_mulVec_cr8, hfz_0, zero_smul]
      refine ⟨⟨vecMulVec v f_z, hC_Q⟩, ?_⟩
      change vecMulVec v f_z *ᵥ z = v
      rw [vecMulVec_mulVec_cr8, hfz_1, one_smul]
    have hker_ge : 3 ≤ finrank K ev_z.ker := by
      let S_ne : Submodule K Q_rep := ⨆ h : {h : G_idx // h ≠ g}, (K_g h.1).map qEquiv.symm.toLinearMap
      have hSne_le : S_ne ≤ ev_z.ker := by
        apply iSup_le; rintro ⟨h, hne⟩ _ ⟨q, hqK, rfl⟩
        exact hCB_zero h hne (qEquiv.symm q).1 ⟨qEquiv.symm q, ⟨q, hqK, rfl⟩, rfl⟩
      have hSne_dim : finrank K S_ne = 4 - finrank K (K_g g) := by
        -- `S_ne ⊔ (K_g g).map qEquiv.symm = ⊤` and `S_ne ⊓ ... = ⊥`
        have hsup_all : S_ne ⊔ (K_g g).map qEquiv.symm.toLinearMap = ⊤ := by
          rw [eq_top_iff]; intro C _
          have hmem : qEquiv C ∈ (⨆ h : G_idx, K_g h) := by rw [hKg_sup]; exact Submodule.mem_top
          have hback : C ∈ (⨆ h : G_idx, (K_g h).map qEquiv.symm.toLinearMap) := by
            have := Submodule.mem_map_of_mem (f := qEquiv.symm.toLinearMap) hmem
            rw [map_iSup_eq_cr8] at this
            simpa using this
          have hle : (⨆ h : G_idx, (K_g h).map qEquiv.symm.toLinearMap) ≤
              S_ne ⊔ (K_g g).map qEquiv.symm.toLinearMap := by
            apply iSup_le; intro h
            by_cases hh : h = g
            · rw [hh]; exact le_sup_right
            · exact (le_iSup (fun x : {h : G_idx // h ≠ g} => (K_g x.1).map qEquiv.symm.toLinearMap) ⟨h, hh⟩).trans le_sup_left
          exact hle hback
        have hdisj : S_ne ⊓ (K_g g).map qEquiv.symm.toLinearMap = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro C ⟨hC1, hC2⟩
          obtain ⟨q, hqK, hqeq⟩ := hC2
          have hSne_zero : ∀ j : J, grp j = g → (qEquiv C).1 j = 0 := by
            have hle_supp : S_ne ≤ {
              carrier := {D : Q_rep | ∀ j : J, grp j = g → (qEquiv D).1 j = 0}
              zero_mem' := fun j _ => by simp
              add_mem' := fun {a b} h1 h2 j hj => by simp [h1 j hj, h2 j hj]
              smul_mem' := fun c _ h j hj => by simp [h j hj] } := by
              apply iSup_le; rintro ⟨h, hne⟩ _ ⟨q', hq'K, rfl⟩ j hj
              simpa using hq'K j (by rw [hj]; exact hne.symm)
            exact hle_supp hC1
          apply qEquiv.injective; rw [map_zero]; apply Subtype.ext; funext j
          by_cases hj : grp j = g
          · exact hSne_zero j hj
          · rw [← hqeq]; simpa using hqK j hj
        have hs := Submodule.finrank_sup_add_finrank_inf_eq S_ne ((K_g g).map qEquiv.symm.toLinearMap)
        rw [hsup_all, hdisj, finrank_top, finrank_bot, add_zero, hQrep_dim, LinearEquiv.finrank_map_eq] at hs
        omega
      have hle_dim := Submodule.finrank_mono hSne_le
      have hd1 := hd_le_one g
      omega
    have hrn := ev_z.finrank_range_add_finrank_ker
    have hr2 : 2 ≤ finrank K ev_z.range := by
      have hm := Submodule.finrank_mono hev_surj; rwa [hF] at hm
    rw [hQrep_dim] at hrn; omega
  -- §3: `r_g g ≥ 3 - ℓ(f_g)` for `g ∈ act` -> `dim E = 2`, `E = K(y₁ ⊗ f₁) ⊕ K(y₂ ⊗ f₂)`!
  let ell (f : CR8Vec K) : ℕ := finrank K ↥(E ⊓ rowLineCR8 f)
  have hr_ge_sub_ell (g : act) : 3 - ell (f_act g) ≤ finrank K (B_g g.1) := by
    let Rf := rowLineCR8 (f_act g)
    have hRf_le : Rf ≤ P ⊔ B_g g.1 := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨p, hp⟩ := exists_dotProduct_eq_one (x_act g) (hact_spec g).2.1
      have hAC : vecMulVec q p * vecMulVec (x_act g) (f_act g) = vecMulVec q (f_act g) := by
        rw [vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, hp, one_smul]
      change vecMulVec q (f_act g) ∈ P ⊔ B_g g.1
      rw [← hAC]
      exact hAC_mem_P_Bg g.1 _ (hact_spec g).2.2.2.2.1 (vecMulVec q p)
    have hq_le : Rf.map P.mkQ ≤ (B_g g.1).map P.mkQ := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨p, hp, bg, hbg, rfl⟩ := Submodule.mem_sup.mp (hRf_le hb)
      refine ⟨bg, hbg, ?_⟩
      have hp0 : P.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hp
      rw [map_add, hp0, zero_add]
    have hRf_le_B0 : Rf ≤ B₀ := by
      rintro _ ⟨q, rfl⟩; change vecMulVec q (f_act g) *ᵥ z_s = 0
      rw [vecMulVec_mulVec_cr8, (hact_spec g).2.2.2.1, zero_smul]
    have hker : (P.mkQ.domRestrict Rf).ker = (E ⊓ Rf).comap Rf.subtype := by
      ext ⟨b, hb⟩
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
      constructor
      · intro hP; exact ⟨by rw [← hPE_inf]; exact ⟨hP, hRf_le_B0 hb⟩, hb⟩
      · intro ⟨hE, _⟩; rw [hP_eq]; exact Submodule.mem_sup_right hE
    have hrn := (P.mkQ.domRestrict Rf).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, hker, finrank_rowLineCR8 (hact_spec g).2.2.1] at hrn
    have hk : finrank K ((E ⊓ Rf).comap Rf.subtype) = ell (f_act g) := by
      have hm : ((E ⊓ Rf).comap Rf.subtype).map Rf.subtype = E ⊓ Rf :=
        map_comap_subtype_eq_cr8 inf_le_right
      rw [← Submodule.finrank_map_subtype_eq Rf, hm]
    rw [hk] at hrn
    have hle1 := Submodule.finrank_mono hq_le
    have hle2 := Submodule.finrank_map_le P.mkQ (B_g g.1)
    omega
  have hsum_ell : 3 ≤ ∑ g : act, ell (f_act g) := by
    have hsum_r_act : (∑ g : act, finrank K (B_g g.1)) ≤ 9 := by
      rw [← hBg_sum_dim, Finset.sum_coe_sort act (fun g => finrank K (B_g g))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ act)
    have hsum_ge : (∑ g : act, (3 - ell (f_act g))) ≤ ∑ g : act, finrank K (B_g g.1) :=
      Finset.sum_le_sum (fun g _ => hr_ge_sub_ell g)
    have h3 : (∑ g : act, (3 - ell (f_act g))) + (∑ g : act, ell (f_act g)) ≥ 12 := by
      rw [← Finset.sum_add_distrib]
      have hge3 : ∑ _g : act, 3 ≤ ∑ g : act, (3 - ell (f_act g) + ell (f_act g)) :=
        Finset.sum_le_sum (fun g _ => by omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hact_card, smul_eq_mul] at hge3
      omega
    omega
  -- At most `2` active groups can share the same projective line `K f` (since the 4 tests are independent in `F ⊗ Z₀*`)!
  have hat_most_two_same_f (f₀ : CR8Vec K) (hf0 : f₀ ≠ 0) :
      (Finset.univ.filter (fun g : act => f_act g ∈ Submodule.span K {f₀})).card ≤ 2 := by
    let S_f := Finset.univ.filter (fun g : act => f_act g ∈ Submodule.span K {f₀})
    let T_f : Submodule K (CR8Mat K) := {
      carrier := {C | ∃ v ∈ F, C = vecMulVec v f₀}
      zero_mem' := ⟨0, F.zero_mem, by ext r c; simp [vecMulVec_apply]⟩
      add_mem' := by rintro _ _ ⟨v1, hv1, rfl⟩ ⟨v2, hv2, rfl⟩; exact ⟨v1 + v2, F.add_mem hv1 hv2, (add_vecMulVec v1 v2 f₀).symm⟩
      smul_mem' := by rintro c _ ⟨v, hv, rfl⟩; exact ⟨c • v, F.smul_mem c hv, (smul_vecMulVec_cr8 c v f₀).symm⟩ }
    have hTf_dim : finrank K T_f ≤ 2 := by
      let m : F →ₗ[K] T_f := {
        toFun := fun v => ⟨vecMulVec v.1 f₀, v.1, v.2, rfl⟩
        map_add' := fun v1 v2 => Subtype.ext (add_vecMulVec v1.1 v2.1 f₀)
        map_smul' := fun c v => Subtype.ext (smul_vecMulVec_cr8 c v.1 f₀) }
      have hsurj : Function.Surjective m := by rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
      have h := LinearMap.finrank_le_finrank_of_surjective hsurj
      rwa [hF] at h
    -- The `|S_f|` generators `vecMulVec (x_act g) (f_act g)` lie in `T_f` and are linearly independent!
    have hli : LinearIndependent K (fun g : S_f => (⟨vecMulVec (x_act g.1) (f_act g.1), by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp g.2).2
        refine ⟨c • x_act g.1, F.smul_mem c (hact_spec g.1).1, ?_⟩
        rw [← hc, vecMulVec_smul_cr8, smul_vecMulVec_cr8]⟩ : T_f)) := by
      rw [Fintype.linearIndependent_iff]; intro a ha g
      have hsum0 : (∑ h : S_f, a h • vecMulVec (x_act h.1) (f_act h.1)) = 0 := by
        have := congrArg Subtype.val ha; simpa [Submodule.coe_sum] using this
      -- Map through `qRep` and evaluate on `J_g g.1.1`!
      have hU_mem (h : S_f) : vecMulVec (x_act h.1) (f_act h.1) ∈ Q_rep :=
        hUg_le_Qrep h.1.1 (hact_spec h.1).2.2.2.2.1
      have hq_sum : (∑ h : S_f, a h • qRep ⟨vecMulVec (x_act h.1) (f_act h.1), hU_mem h⟩) = 0 := by
        simp_rw [← map_smul]; rw [← map_sum]
        have hz : (∑ h : S_f, a h • (⟨vecMulVec (x_act h.1) (f_act h.1), hU_mem h⟩ : Q_rep)) = 0 :=
          Subtype.ext (by simpa [Submodule.coe_sum] using hsum0)
        rw [hz, map_zero]
      have hne0 : qRep ⟨vecMulVec (x_act g.1) (f_act g.1), hU_mem g⟩ ≠ 0 := by
        intro hz
        have hC0 : (⟨vecMulVec (x_act g.1) (f_act g.1), hU_mem g⟩ : Q_rep) = 0 := hqRep_inj (hz.trans (map_zero qRep).symm)
        have hmat0 : vecMulVec (x_act g.1) (f_act g.1) = 0 := congrArg Subtype.val hC0
        rcases (outerProduct_eq_zero_iff (x_act g.1) (f_act g.1)).mp hmat0 with h | h
        · exact (hact_spec g.1).2.1 h
        · exact (hact_spec g.1).2.2.1 h
      obtain ⟨j, hj⟩ : ∃ j : J, qRep ⟨vecMulVec (x_act g.1) (f_act g.1), hU_mem g⟩ j ≠ 0 := by
        by_contra! hall; exact hne0 (funext hall)
      have hgrj : grp j = g.1.1 := by
        by_contra hne
        exact hj (by simp [qRep, hUg_vanish g.1.1 _ (hact_spec g.1).2.2.2.2.1 j hne])
      have h0 := congrFun hq_sum j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single g (fun h _ hne => by
        have hneq : grp j ≠ h.1.1 := by
          rw [hgrj]; intro heq; exact hne (Subtype.ext (Subtype.ext heq.symm))
        simp [qRep, hUg_vanish h.1.1 _ (hact_spec h.1).2.2.2.2.1 j hneq]) (by simp)] at h0
      exact (mul_eq_zero.mp h0).resolve_right hj
    have hcard_le := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hcard_le
    exact hcard_le.trans hTf_dim
  -- Every `ell (f_act g) > 0` gives a nonzero rank-1 element in `E ⊓ rowLineCR8 (f_act g)`.
  -- If `finrank E ≤ 1`, at most ONE projective direction `K f₀` has `ell > 0`, giving `∑ ell ≤ 2 < 3`!
  have hE_eq2 : finrank K E = 2 := by
    by_contra hne2
    have hE_le1 : finrank K E ≤ 1 := by omega
    by_cases hE0 : finrank K E = 0
    · have hsum0 : ∑ g : act, ell (f_act g) = 0 := Finset.sum_eq_zero fun g _ => by
        have := Submodule.finrank_mono (inf_le_left : E ⊓ rowLineCR8 (f_act g) ≤ E)
        dsimp only [ell]; omega
      omega
    · have hE1 : finrank K E = 1 := by omega
      have hE_ne : E ≠ ⊥ := fun h => by rw [h, finrank_bot] at hE1; omega
      obtain ⟨e₀, he0E, he0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE_ne
      have hEspan : E = Submodule.span K {e₀} := eq_span_singleton_of_mem_of_finrank_eq_one hE1 he0E he0_ne
      -- Pick some `g₀ : act` with `ell (f_act g₀) ≥ 1` (must exist since `∑ ell ≥ 3`)
      obtain ⟨g₀, hg0_pos⟩ : ∃ g₀ : act, 1 ≤ ell (f_act g₀) := by
        by_contra! hall
        have h0 : ∑ g : act, ell (f_act g) = 0 := Finset.sum_eq_zero (fun g _ => by have := hall g; omega)
        omega
      have he0_in_f0 : e₀ ∈ rowLineCR8 (f_act g₀) := by
        have heq : E ⊓ rowLineCR8 (f_act g₀) = E :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left
            (by have := Submodule.finrank_mono (inf_le_left : E ⊓ rowLineCR8 (f_act g₀) ≤ E)
                dsimp only [ell] at hg0_pos; omega)
        exact (by rwa [heq] : e₀ ∈ E ⊓ rowLineCR8 (f_act g₀)).2
      have hle_filter : ∀ g : act, 1 ≤ ell (f_act g) → f_act g ∈ Submodule.span K {f_act g₀} := by
        intro g hg1
        have heq : E ⊓ rowLineCR8 (f_act g) = E :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left
            (by have := Submodule.finrank_mono (inf_le_left : E ⊓ rowLineCR8 (f_act g) ≤ E)
                dsimp only [ell] at hg1; omega)
        obtain ⟨q0, hq0⟩ := he0_in_f0
        obtain ⟨qg, hqg⟩ := (by rwa [heq] : e₀ ∈ E ⊓ rowLineCR8 (f_act g)).2
        have hq0_ne : q0 ≠ 0 := fun h => he0_ne (by rw [← hq0, h]; ext r c; simp [vecMulVec_apply])
        obtain ⟨r, hr⟩ : ∃ r, q0 r ≠ 0 := by simpa [funext_iff] using hq0_ne
        have heq_row : q0 r • f_act g₀ = qg r • f_act g := by
          ext c; exact congrFun (congrFun (hq0.trans hqg.symm) r) c
        have hqg_ne : qg r ≠ 0 := fun h => by
          rw [h, zero_smul] at heq_row
          exact (hact_spec g₀).2.2.1 ((smul_eq_zero.mp heq_row).resolve_left hr)
        refine Submodule.mem_span_singleton.mpr ⟨(qg r)⁻¹ * q0 r, ?_⟩
        rw [mul_smul, heq_row, smul_smul, inv_mul_cancel₀ hqg_ne, one_smul]
      have hsum_le2 : ∑ g : act, ell (f_act g) ≤ 2 := by
        let S_f := Finset.univ.filter (fun g : act => f_act g ∈ Submodule.span K {f_act g₀})
        calc ∑ g : act, ell (f_act g)
            ≤ ∑ g ∈ S_f, ell (f_act g) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : act => f_act g ∈ Submodule.span K {f_act g₀})]
              have hz : ∑ g ∈ Finset.univ.filter (fun g : act => f_act g ∉ Submodule.span K {f_act g₀}), ell (f_act g) = 0 :=
                Finset.sum_eq_zero (fun g hg => by
                  by_contra hne; exact (Finset.mem_filter.mp hg).2 (hle_filter g (by omega)))
              rw [hz, add_zero]
          _ ≤ ∑ _g ∈ S_f, 1 := Finset.sum_le_sum (fun g _ => by
              have := Submodule.finrank_mono (inf_le_left : E ⊓ rowLineCR8 (f_act g) ≤ E)
              dsimp only [ell]; omega)
          _ = S_f.card := by simp
          _ ≤ 2 := hat_most_two_same_f (f_act g₀) (hact_spec g₀).2.2.1
      omega
  -- Prove there exist TWO independent directions `f₁, f₂` with `ell f₁ = 1`, `ell f₂ = 1`,
  -- `E = span {vecMulVec y₁ f₁, vecMulVec y₂ f₂}`, and `LinearIndependent K ![y₁, y₂]`!
  have hE_not_single_f (f₀ : CR8Vec K) (hf0 : f₀ ≠ 0) : ¬ (E ≤ rowLineCR8 f₀) := by
    intro hEle
    -- Only active groups with `f_act g ∈ K f₀` have `ell > 0`; since `∑ ell ≥ 3`, there are TWO such `g₁ ≠ g₂`!
    let S_f := Finset.univ.filter (fun g : act => f_act g ∈ Submodule.span K {f₀})
    have hell_other (g : act) (hg : g ∉ S_f) : ell (f_act g) = 0 := by
      have hnot : f_act g ∉ Submodule.span K {f₀} := fun hm => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hm⟩)
      have hinf_bot : E ⊓ rowLineCR8 (f_act g) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro M ⟨hME, hMg⟩
        obtain ⟨q0, hq0⟩ := hEle hME
        obtain ⟨qg, hqg⟩ := hMg
        by_contra hM0
        have hq0_ne : q0 ≠ 0 := fun h => hM0 (by rw [← hq0, h]; ext r c; simp [vecMulVec_apply])
        obtain ⟨r, hr⟩ : ∃ r, q0 r ≠ 0 := by simpa [funext_iff] using hq0_ne
        have heq_row : q0 r • f₀ = qg r • f_act g := by
          ext c; exact congrFun (congrFun (hq0.trans hqg.symm) r) c
        have hqg_ne : qg r ≠ 0 := fun h => by
          rw [h, zero_smul] at heq_row; exact hf0 ((smul_eq_zero.mp heq_row).resolve_left hr)
        apply hnot
        refine Submodule.mem_span_singleton.mpr ⟨(qg r)⁻¹ * q0 r, ?_⟩
        rw [mul_smul, heq_row, smul_smul, inv_mul_cancel₀ hqg_ne, one_smul]
      change finrank K ↥(E ⊓ rowLineCR8 (f_act g)) = 0; rw [hinf_bot, finrank_bot]
    have hSf_card2 : S_f.card = 2 := by
      have hle2 : S_f.card ≤ 2 := hat_most_two_same_f f₀ hf0
      have hsum_le : ∑ g : act, ell (f_act g) ≤ 2 * S_f.card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : act => f_act g ∈ Submodule.span K {f₀})]
        have hz : ∑ g ∈ Finset.univ.filter (fun g : act => f_act g ∉ Submodule.span K {f₀}), ell (f_act g) = 0 :=
          Finset.sum_eq_zero (fun g hg => hell_other g (fun hm => (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hm).2))
        rw [hz, add_zero]
        have h2 : ∑ g ∈ S_f, ell (f_act g) ≤ ∑ _g ∈ S_f, 2 :=
          Finset.sum_le_sum (fun g _ => by
            have := Submodule.finrank_mono (inf_le_left : E ⊓ rowLineCR8 (f_act g) ≤ E)
            dsimp only [ell]; omega)
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2; exact h2
      omega
    obtain ⟨g1, g2, hg12, hSf_eq⟩ := Finset.card_eq_two.mp hSf_card2
    -- `U_{g1} ⊔ U_{g2} = F ⊗ K f₀`, so all `13 - |J_{g1}| - |J_{g2}|` labels in `J \ (J_{g1} ∪ J_{g2})`
    -- lie in `crossSubspace x₀ z_{f0}` (`≤ 7`), forcing `r_{g1} + r_{g2} ≥ 4`!
    -- Meanwhile the other two active groups have `ell = 0 ⇒ r ≥ 3`, giving `∑ r ≥ 4 + 3 + 3 = 10 > 9`!
    have hg1_in : g1 ∈ S_f := by rw [hSf_eq]; simp
    have hg2_in : g2 ∈ S_f := by rw [hSf_eq]; simp
    have hfz0 : f₀ ⬝ᵥ z_s = 0 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hg1_in).2
      have hc0 : c ≠ 0 := fun h => (hact_spec g1).2.2.1 (by rw [← hc, h, zero_smul])
      have h0 := (hact_spec g1).2.2.2.1; rw [← hc, smul_dotProduct, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc0
    have hli_sf0 : LinearIndependent K ![s, f₀] := by
      rw [LinearIndependent.pair_iff]; intro a b hab
      have hdot : (a • s + b • f₀) ⬝ᵥ z_s = 0 := by rw [hab, zero_dotProduct]
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm s z_s, hsz, hfz0] at hdot
      have ha : a = 0 := by simpa using hdot
      rw [ha, zero_smul, zero_add] at hab
      exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hf0⟩
    have horth_sf0 : finrank K (coordinateOrthogonal (Submodule.span K ({s, f₀} : Set (CR8Vec K)))) = 1 := by
      have hsp2 : finrank K (Submodule.span K ({s, f₀} : Set (CR8Vec K))) = 2 := by
        have hr : Set.range (![s, f₀] : Fin 2 → CR8Vec K) = {s, f₀} := by ext v; simp [eq_comm, or_comm]
        rw [← hr, finrank_span_eq_card hli_sf0, Fintype.card_fin]
      rw [finrank_coordinateOrthogonal, Fintype.card_fin, hsp2]
    have horth_sf0_ne : coordinateOrthogonal (Submodule.span K ({s, f₀} : Set (CR8Vec K))) ≠ ⊥ :=
      fun h => by rw [h, finrank_bot] at horth_sf0; omega
    obtain ⟨z_f0, hzf0_mem, hzf0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_sf0_ne
    have hzs_0 : s ⬝ᵥ z_f0 = 0 := hzf0_mem s (Submodule.subset_span (by simp))
    have hzf_0 : f₀ ⬝ᵥ z_f0 = 0 := hzf0_mem f₀ (Submodule.subset_span (by simp))
    -- `x_act g1, x_act g2` span all of `F`!
    have hspan_F : Submodule.span K ({x_act g1, x_act g2} : Set (CR8Vec K)) = F := by
      have hle : Submodule.span K ({x_act g1, x_act g2} : Set (CR8Vec K)) ≤ F := by
        rw [Submodule.span_le]; rintro v (rfl | rfl); exact (hact_spec g1).1; exact (hact_spec g2).1
      have hli_x : LinearIndependent K ![x_act g1, x_act g2] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hg1_in).2
        obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hg2_in).2
        have hc1_ne : c1 ≠ 0 := fun h => (hact_spec g1).2.2.1 (by rw [← hc1, h, zero_smul])
        have hc2_ne : c2 ≠ 0 := fun h => (hact_spec g2).2.2.1 (by rw [← hc2, h, zero_smul])
        have hcomb0 : (a * c1⁻¹) • vecMulVec (x_act g1) (f_act g1) +
            (b * c2⁻¹) • vecMulVec (x_act g2) (f_act g2) = 0 := by
          rw [← hc1, ← hc2, vecMulVec_smul_cr8, vecMulVec_smul_cr8, smul_smul, smul_smul,
            mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one, mul_assoc, inv_mul_cancel₀ hc2_ne, mul_one,
            ← smul_vecMulVec_cr8, ← smul_vecMulVec_cr8, ← add_vecMulVec, hab]
          ext r c; simp [vecMulVec_apply]
        have hU1 := hUg_le_Qrep g1.1 (hact_spec g1).2.2.2.2.1
        have hU2 := hUg_le_Qrep g2.1 (hact_spec g2).2.2.2.2.1
        have hq0 : (a * c1⁻¹) • qRep ⟨_, hU1⟩ + (b * c2⁻¹) • qRep ⟨_, hU2⟩ = 0 := by
          rw [← map_smul, ← map_smul, ← map_add]
          have : (a * c1⁻¹) • (⟨_, hU1⟩ : Q_rep) + (b * c2⁻¹) • (⟨_, hU2⟩ : Q_rep) = 0 := Subtype.ext hcomb0
          rw [this, map_zero]
        have hq1_ne : qRep ⟨_, hU1⟩ ≠ 0 := fun hz => by
          have h0 : vecMulVec (x_act g1) (f_act g1) = 0 := congrArg Subtype.val (hqRep_inj (hz.trans (map_zero qRep).symm))
          rcases (outerProduct_eq_zero_iff _ _).mp h0 with h | h
          · exact (hact_spec g1).2.1 h
          · exact (hact_spec g1).2.2.1 h
        obtain ⟨j1, hj1⟩ : ∃ j1 : J, qRep ⟨_, hU1⟩ j1 ≠ 0 := by by_contra! h; exact hq1_ne (funext h)
        have hgr1 : grp j1 = g1.1 := by
          by_contra hne; exact hj1 (by simp [qRep, hUg_vanish g1.1 _ (hact_spec g1).2.2.2.2.1 j1 hne])
        have h1 := congrFun hq0 j1
        have hg2_zero : qRep ⟨_, hU2⟩ j1 = 0 := by
          simp [qRep, hUg_vanish g2.1 _ (hact_spec g2).2.2.2.2.1 j1 (by rw [hgr1]; exact fun heq => hg12 (Subtype.ext heq))]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgr1, hg2_zero, mul_zero, add_zero, Pi.zero_apply] at h1
        have ha : a = 0 := by
          have h := (mul_eq_zero.mp h1).resolve_right hj1
          exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero hc1_ne)
        rw [ha, zero_smul, zero_add] at hab
        exact ⟨ha, (smul_eq_zero.mp hab).resolve_right (hact_spec g2).2.1⟩
      apply Submodule.eq_of_le_of_finrank_eq hle
      have hr : Set.range (![x_act g1, x_act g2] : Fin 2 → CR8Vec K) = {x_act g1, x_act g2} := by
        ext v; simp [eq_comm, or_comm]
      rw [← hr, finrank_span_eq_card hli_x, Fintype.card_fin, hF]
    -- Every `j ∈ J` with `grp j ≠ g1.1` and `grp j ≠ g2.1` lies in `crossSubspace x₀ z_f0`!
    let S_out : Set I := {i : I | ∃ hi : i ∈ J, grp ⟨i, hi⟩ ≠ g1.1 ∧ grp ⟨i, hi⟩ ≠ g2.1}
    have hSout_sub : S_out ⊆ {i : I | alg.W i ∈ crossSubspace x₀ z_f0} := by
      rintro i ⟨hiJ, hne1, hne2⟩
      apply mem_crossSubspace_of_two_killed_rows_cr8 F x₀ hx₀_ne hF_eq s f₀ hli_sf0 z_f0 hzf0_ne hzs_0 hzf_0
      · intro v hvF
        have h0 := (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hvF) i hiJ
        simpa [Coefficients.gamma, traceCoordinates, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] using h0
      · intro v hvF
        rw [← hspan_F, Submodule.span_insert] at hvF
        obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.mem_sup.mp hvF
        obtain ⟨a1, rfl⟩ := Submodule.mem_span_singleton.mp hv1
        obtain ⟨a2, rfl⟩ := Submodule.mem_span_singleton.mp hv2
        obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hg1_in).2
        obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hg2_in).2
        have hc1_ne : c1 ≠ 0 := fun h => (hact_spec g1).2.2.1 (by rw [← hc1, h, zero_smul])
        have hc2_ne : c2 ≠ 0 := fun h => (hact_spec g2).2.2.1 (by rw [← hc2, h, zero_smul])
        have hkill1 : f₀ ⬝ᵥ (alg.W i *ᵥ x_act g1) = 0 := by
          have h0 := hUg_vanish g1.1 _ (hact_spec g1).2.2.2.2.1 ⟨i, hiJ⟩ hne1
          rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, ← hc1, smul_dotProduct, smul_eq_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left hc1_ne
        have hkill2 : f₀ ⬝ᵥ (alg.W i *ᵥ x_act g2) = 0 := by
          have h0 := hUg_vanish g2.1 _ (hact_spec g2).2.2.2.2.1 ⟨i, hiJ⟩ hne2
          rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, ← hc2, smul_dotProduct, smul_eq_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left hc2_ne
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, hkill1, hkill2, smul_zero, smul_zero, add_zero]
    have hSout_card : S_out.ncard = 13 - (J_g g1.1).card - (J_g g2.1).card := by
      let fsub : Finset J := Finset.univ.filter (fun j : J => grp j ≠ g1.1 ∧ grp j ≠ g2.1)
      have hdisj12 : Disjoint (J_g g1.1) (J_g g2.1) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        exact hg12 (Subtype.ext ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2))
      have hunion : (J_g g1.1 ∪ J_g g2.1) ∪ fsub = Finset.univ := by
        ext j; simp only [Finset.mem_union, J_g, fsub, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        tauto
      have hdisj_f : Disjoint (J_g g1.1 ∪ J_g g2.1) fsub := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        have hf := (Finset.mem_filter.mp hj2).2
        rcases Finset.mem_union.mp hj1 with h1 | h2
        · exact hf.1 (Finset.mem_filter.mp h1).2
        · exact hf.2 (Finset.mem_filter.mp h2).2
      have hcard_f : fsub.card + (J_g g1.1).card + (J_g g2.1).card = 13 := by
        have h1 := Finset.card_union_of_disjoint hdisj_f
        rw [hunion, Finset.card_univ, hJ13, Finset.card_union_of_disjoint hdisj12] at h1
        omega
      have heq : S_out = Subtype.val '' (fsub : Set J) := by ext i; simp [S_out, fsub]
      rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      omega
    have hle7 := (Set.ncard_le_ncard hSout_sub (Set.toFinite _)).trans
      (alg.cross_subspace_capacity_le_seven hl x₀ z_f0 hx₀_ne hzf0_ne)
    -- So `r_{g1} + r_{g2} = |J_{g1}| + |J_{g2}| - 2 ≥ 6 - 2 = 4`, while the other 2 active groups have `r ≥ 3`!
    have hr12 : 4 ≤ finrank K (B_g g1.1) + finrank K (B_g g2.1) := by
      have hc1 := hBg_card_dim g1.1; have hc2 := hBg_card_dim g2.1
      have hd1 : finrank K (K_g g1.1) = 1 := (Finset.mem_filter.mp g1.2).2
      have hd2 : finrank K (K_g g2.1) = 1 := (Finset.mem_filter.mp g2.2).2
      omega
    have hother_sum : 6 ≤ ∑ g ∈ Finset.univ \ S_f, finrank K (B_g g.1) := by
      have hcard_o : (Finset.univ \ S_f).card = 2 := by
        have hsub : S_f ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_coe, hact_card, hSf_card2]
      have hge3 : ∑ _g ∈ Finset.univ \ S_f, 3 ≤ ∑ g ∈ Finset.univ \ S_f, finrank K (B_g g.1) :=
        Finset.sum_le_sum (fun g hg => by
          have hnot : g ∉ S_f := (Finset.mem_sdiff.mp hg).2
          have h0 := hell_other g hnot
          have h := hr_ge_sub_ell g; omega)
      rw [Finset.sum_const, hcard_o, smul_eq_mul] at hge3; omega
    have htot_ge10 : 10 ≤ ∑ g : act, finrank K (B_g g.1) := by
      have hsplit := Finset.sum_sdiff (s₁ := S_f) (s₂ := Finset.univ) (f := fun g : act => finrank K (B_g g.1))
        (Finset.subset_univ _)
      have hpair : ∑ g ∈ S_f, finrank K (B_g g.1) = finrank K (B_g g1.1) + finrank K (B_g g2.1) := by
        rw [hSf_eq, Finset.sum_pair hg12]
      rw [hpair] at hsplit
      omega
    have htot_le9 : (∑ g : act, finrank K (B_g g.1)) ≤ 9 := by
      rw [← hBg_sum_dim, Finset.sum_coe_sort act (fun g => finrank K (B_g g))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ act)
    omega
  -- Now extract two independent axes `(y₁, f₁), (y₂, f₂)` with `E = span {vecMulVec y₁ f₁, vecMulVec y₂ f₂}`!
  -- Every `g : act` with `ell (f_act g) ≥ 1` has `ell (f_act g) = 1` (since `¬ E ≤ rowLineCR8 (f_act g)`).
  have hell_le1 (g : act) : ell (f_act g) ≤ 1 := by
    by_contra hgt
    have heq : E ⊓ rowLineCR8 (f_act g) = E :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left
        (by have := Submodule.finrank_mono (inf_le_left : E ⊓ rowLineCR8 (f_act g) ≤ E)
            dsimp only [ell] at hgt; omega)
    exact hE_not_single_f (f_act g) (hact_spec g).2.2.1 (by rw [← heq]; exact inf_le_right)
  -- Since `∑_{g : act} ell (f_act g) ≥ 3` and each `≤ 1`, at least 3 active groups have `ell = 1`.
  -- By `hat_most_two_same_f`, those ≥ 3 active groups span TWO independent directions `f₁, f₂`!
  let act_ax : Finset act := Finset.univ.filter (fun g : act => ell (f_act g) = 1)
  have hact_ax_ge3 : 3 ≤ act_ax.card := by
    have hsum_eq : (∑ g : act, ell (f_act g)) = act_ax.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : act => ell (f_act g) = 1)]
      have hz : ∑ g ∈ Finset.univ.filter (fun g : act => ¬ ell (f_act g) = 1), ell (f_act g) = 0 :=
        Finset.sum_eq_zero (fun g hg => by have := hell_le1 g; have := (Finset.mem_filter.mp hg).2; omega)
      rw [hz, add_zero]
      have h1 : ∑ g ∈ act_ax, ell (f_act g) = ∑ _g ∈ act_ax, 1 :=
        Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2)
      rw [Finset.sum_const, smul_eq_mul, mul_one] at h1; exact h1
    omega
  obtain ⟨ga, hga⟩ := Finset.card_pos.mp (by omega : 0 < act_ax.card)
  let f₁ := f_act ga
  have hf1_ne : f₁ ≠ 0 := (hact_spec ga).2.2.1
  have hf1_zs : f₁ ⬝ᵥ z_s = 0 := (hact_spec ga).2.2.2.1
  obtain ⟨gb, hgb, hfb_not⟩ : ∃ gb ∈ act_ax, f_act gb ∉ Submodule.span K {f₁} := by
    by_contra! hall
    have hsub : act_ax ⊆ Finset.univ.filter (fun g : act => f_act g ∈ Submodule.span K {f₁}) :=
      fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ g, hall g hg⟩
    have hle := (Finset.card_le_card hsub).trans (hat_most_two_same_f f₁ hf1_ne)
    omega
  let f₂ := f_act gb
  have hf2_ne : f₂ ≠ 0 := (hact_spec gb).2.2.1
  have hf2_zs : f₂ ⬝ᵥ z_s = 0 := (hact_spec gb).2.2.2.1
  have hli_f12 : LinearIndependent K ![f₁, f₂] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    by_cases hb : b = 0
    · rw [hb, zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hf1_ne, hb⟩
    · exfalso; apply hfb_not
      refine Submodule.mem_span_singleton.mpr ⟨-(b⁻¹ * a), ?_⟩
      have h1 : b • f₂ = (-a) • f₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
      calc -(b⁻¹ * a) • f₁ = b⁻¹ • ((-a) • f₁) := by rw [smul_smul]; ring_nf
        _ = b⁻¹ • (b • f₂) := by rw [h1]
        _ = f₂ := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
  -- Extract nonzero `e₁ = vecMulVec y₁ f₁ ∈ E`, `e₂ = vecMulVec y₂ f₂ ∈ E`, and prove `y₁ ∦ y₂`!
  have he1_dim : finrank K ↥(E ⊓ rowLineCR8 f₁) = 1 := (Finset.mem_filter.mp hga).2
  have he2_dim : finrank K ↥(E ⊓ rowLineCR8 f₂) = 1 := (Finset.mem_filter.mp hgb).2
  have he1_ne_bot : E ⊓ rowLineCR8 f₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at he1_dim; omega
  have he2_ne_bot : E ⊓ rowLineCR8 f₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at he2_dim; omega
  obtain ⟨e₁, ⟨he1E, y₁, hy1_eq'⟩, he1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he1_ne_bot
  obtain ⟨e₂, ⟨he2E, y₂, hy2_eq'⟩, he2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he2_ne_bot
  have hy1_eq : vecMulVec y₁ f₁ = e₁ := hy1_eq'
  have hy2_eq : vecMulVec y₂ f₂ = e₂ := hy2_eq'
  have hy1_ne : y₁ ≠ 0 := fun h => he1_ne (by rw [← hy1_eq, h]; ext r c; simp [vecMulVec_apply])
  have hy2_ne : y₂ ≠ 0 := fun h => he2_ne (by rw [← hy2_eq, h]; ext r c; simp [vecMulVec_apply])
  have hli_e12 : LinearIndependent K ![e₁, e₂] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    by_cases hb : b = 0
    · rw [hb, zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.mp hab).resolve_right he1_ne, hb⟩
    · exfalso
      have heq : a • vecMulVec y₁ f₁ + b • vecMulVec y₂ f₂ = 0 := by rwa [hy1_eq, hy2_eq]
      obtain ⟨r, hr⟩ : ∃ r, y₂ r ≠ 0 := by simpa [funext_iff] using hy2_ne
      have hrow : (a * y₁ r) • f₁ + (b * y₂ r) • f₂ = 0 := by
        ext c; have := congrFun (congrFun heq r) c
        simpa [vecMulVec_apply, mul_assoc] using this
      exact mul_ne_zero hb hr (LinearIndependent.pair_iff.mp hli_f12 _ _ hrow).2
  have hE_eq_e12 : E = Submodule.span K ({e₁, e₂} : Set (CR8Mat K)) := by
    have hle : Submodule.span K ({e₁, e₂} : Set (CR8Mat K)) ≤ E := by
      rw [Submodule.span_le]; rintro M (rfl | rfl); exact he1E; exact he2E
    apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hr : Set.range (![e₁, e₂] : Fin 2 → CR8Mat K) = {e₁, e₂} := by ext v; simp [eq_comm, or_comm]
    rw [← hr, finrank_span_eq_card hli_e12, Fintype.card_fin, hE_eq2]
  have hli_y12 : LinearIndependent K ![y₁, y₂] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    by_contra hne
    -- If `y₁, y₂` are dependent, then ALL 8 `alg.V i` (`i ∈ G`) lie in `crossSubspace s y₁` (or `y₂`), contradicting `≤ 7`!
    have hdep : ∃ y₀' : CR8Vec K, y₀' ≠ 0 ∧ y₁ ∈ Submodule.span K {y₀'} ∧ y₂ ∈ Submodule.span K {y₀'} := by
      by_cases hb : b = 0
      · have ha : a ≠ 0 := fun ha' => hne ⟨ha', hb⟩
        rw [hb, zero_smul, add_zero] at hab
        exact False.elim (hy1_ne ((smul_eq_zero.mp hab).resolve_left ha))
      · refine ⟨y₁, hy1_ne, Submodule.subset_span rfl, Submodule.mem_span_singleton.mpr ⟨-(b⁻¹ * a), ?_⟩⟩
        have h1 : b • y₂ = (-a) • y₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
        calc -(b⁻¹ * a) • y₁ = b⁻¹ • ((-a) • y₁) := by rw [smul_smul]; ring_nf
          _ = b⁻¹ • (b • y₂) := by rw [h1]
          _ = y₂ := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
    obtain ⟨y₀', hy0'_ne, hy1_sp, hy2_sp⟩ := hdep
    obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp hy1_sp
    obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp hy2_sp
    have hG_cross : G ⊆ {i : I | alg.V i ∈ crossSubspace s y₀'} := by
      intro i hiG
      have hViP : alg.V i ∈ B_s ⊔ E := by rw [← hP_eq]; exact Submodule.subset_span ⟨i, hiG, rfl⟩
      obtain ⟨b, ⟨q, rfl⟩, e, heE, hVi_eq⟩ := Submodule.mem_sup.mp hViP
      rw [hE_eq_e12, Submodule.span_insert] at heE
      obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp heE
      obtain ⟨t1, rfl⟩ := Submodule.mem_span_singleton.mp hu1
      obtain ⟨t2, rfl⟩ := Submodule.mem_span_singleton.mp hu2
      refine ⟨(t1 * c1) • f₁ + (t2 * c2) • f₂, q, ?_⟩
      rw [← hVi_eq, ← hy1_eq, ← hy2_eq, ← hc1, ← hc2]
      ext r c; simp [vecMulVec_apply]; ring
    have hle7 := (Set.ncard_le_ncard hG_cross (Set.toFinite _)).trans
      (cross_subspace_V_card_le_seven_cr8 alg hl s y₀' hs hy0'_ne)
    dsimp only [G] at hle7
    omega
  -- Consequently `ell f' = 1` iff `f' ∈ K f₁ ∪ K f₂` (`ell f' = 0` otherwise)!
  have hell_axis_only (f' : CR8Vec K) (hf'1 : f' ∉ Submodule.span K {f₁})
      (hf'2 : f' ∉ Submodule.span K {f₂}) : ell f' = 0 := by
    have hinf_bot : E ⊓ rowLineCR8 f' = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro M ⟨hME, q, hq⟩
      rw [hE_eq_e12, Submodule.span_insert] at hME
      obtain ⟨u1, hu1, u2, hu2, hM_eq⟩ := Submodule.mem_sup.mp hME
      obtain ⟨t1, rfl⟩ := Submodule.mem_span_singleton.mp hu1
      obtain ⟨t2, rfl⟩ := Submodule.mem_span_singleton.mp hu2
      have heq : t1 • vecMulVec y₁ f₁ + t2 • vecMulVec y₂ f₂ = vecMulVec q f' := by
        rw [hy1_eq, hy2_eq]
        exact hM_eq.trans hq.symm
      -- If `t1 ≠ 0` and `t2 ≠ 0`, `M` has rank 2 (contradicting `M = vecMulVec q f'`, rank ≤ 1)!
      by_cases ht1 : t1 = 0
      · by_cases ht2 : t2 = 0
        · rw [← hM_eq, ht1, ht2, zero_smul, zero_smul, add_zero]
        · exfalso
          rw [ht1, zero_smul, zero_add] at heq
          obtain ⟨r, hr⟩ : ∃ r, y₂ r ≠ 0 := by simpa [funext_iff] using hy2_ne
          have hrow : (t2 * y₂ r) • f₂ = q r • f' := by
            ext c; have := congrFun (congrFun heq r) c; simpa [vecMulVec_apply, mul_assoc] using this
          have hqr : q r ≠ 0 := fun h => by
            rw [h, zero_smul] at hrow
            exact hf2_ne ((smul_eq_zero.mp hrow).resolve_left (mul_ne_zero ht2 hr))
          apply hf'2; refine Submodule.mem_span_singleton.mpr ⟨(q r)⁻¹ * (t2 * y₂ r), ?_⟩
          rw [mul_smul, hrow, smul_smul, inv_mul_cancel₀ hqr, one_smul]
      · by_cases ht2 : t2 = 0
        · exfalso
          rw [ht2, zero_smul, add_zero] at heq
          obtain ⟨r, hr⟩ : ∃ r, y₁ r ≠ 0 := by simpa [funext_iff] using hy1_ne
          have hrow : (t1 * y₁ r) • f₁ = q r • f' := by
            ext c; have := congrFun (congrFun heq r) c; simpa [vecMulVec_apply, mul_assoc] using this
          have hqr : q r ≠ 0 := fun h => by
            rw [h, zero_smul] at hrow
            exact hf1_ne ((smul_eq_zero.mp hrow).resolve_left (mul_ne_zero ht1 hr))
          apply hf'1; refine Submodule.mem_span_singleton.mpr ⟨(q r)⁻¹ * (t1 * y₁ r), ?_⟩
          rw [mul_smul, hrow, smul_smul, inv_mul_cancel₀ hqr, one_smul]
        · exfalso
          -- Both `t1 ≠ 0` and `t2 ≠ 0`, so `t1 • (y₁ ⊗ f₁) + t2 • (y₂ ⊗ f₂) = q ⊗ f'` has rank 2 = rank 1!
          have hr1 : (vecMulVec (t1 • y₁) f₁ + vecMulVec (t2 • y₂) f₂).rank ≤ 1 := by
            rw [smul_vecMulVec_cr8, smul_vecMulVec_cr8, heq]
            have hle : (vecMulVec q f').mulVecLin.range ≤ Submodule.span K {q} := by
              rintro _ ⟨v, rfl⟩; rw [Matrix.mulVecLin_apply, vecMulVec_mulVec_cr8]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            rw [← Matrix.finrank_range_mulVecLin]
            have hm := Submodule.finrank_mono hle
            by_cases hq0 : q = 0
            · subst hq0
              have hsp0 : Submodule.span K ({(0 : CR8Vec K)} : Set (CR8Vec K)) = ⊥ := by simp
              rw [hsp0, finrank_bot] at hm; omega
            · rwa [finrank_span_singleton hq0] at hm
          rcases outer_sum_rank_le_one_factors (t1 • y₁) f₁ (smul_ne_zero ht1 hy1_ne) hf1_ne
              (t2 • y₂) f₂ hr1 with ⟨a, ha⟩ | ⟨b, hb⟩
          · have hrel : (-(a * t1)) • y₁ + t2 • y₂ = 0 := by
              rw [neg_smul, mul_smul, ← ha]; abel
            exact ht2 (LinearIndependent.pair_iff.mp hli_y12 _ _ hrel).2
          · exact hfb_not (Submodule.mem_span_singleton.mpr ⟨b, hb.symm⟩)
    change finrank K ↥(E ⊓ rowLineCR8 f') = 0; rw [hinf_bot, finrank_bot]
  -- Dual basis `(z_s, z₁, z₂)` of `(s, f₁, f₂)`!
  have hli_sf12 : LinearIndependent K ![s, f₁, f₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hdot : c 0 = 0 := by
      have h := congrArg (· ⬝ᵥ z_s) hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
      rw [dotProduct_comm s z_s, hsz, hf1_zs, hf2_zs, mul_one, mul_zero, mul_zero,
        add_zero, add_zero] at h
      exact h
    have h12 : c 1 • f₁ + c 2 • f₂ = 0 := by
      simpa [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, hdot] using hc
    have hpair := LinearIndependent.pair_iff.mp hli_f12 (c 1) (c 2) h12
    intro k; fin_cases k <;> [exact hdot; exact hpair.1; exact hpair.2]
  let M_sf : CR8Mat K := Matrix.of fun r c => ![s, f₁, f₂] r c
  have hMsf_inj : Function.Injective M_sf.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv' : ∑ r : Fin 3, v r • ![s, f₁, f₂] r = 0 := by
      ext c; have := congrFun (LinearMap.mem_ker.mp hv) c
      simpa [M_sf, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    ext r; exact Fintype.linearIndependent_iff.mp hli_sf12 v hv' r
  let eSf := LinearEquiv.ofBijective M_sf.vecMulLinear
    ⟨hMsf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hMsf_inj⟩
  -- `M_sf.vecMulLinear` is bijective, so `det M_sf ≠ 0`, hence `M_sf.mulVecLin` is bijective:
  have hMsf_mulVec_inj : Function.Injective M_sf.mulVecLin := by
    have hdet : M_sf.det ≠ 0 := by
      have hsurj := eSf.surjective
      let R : CR8Mat K := Matrix.of fun r c => eSf.symm (Pi.single (M := fun _ : Fin 3 => K) r (1 : K)) c
      have hRM : R * M_sf = 1 := by
        ext r c
        rw [Matrix.mul_apply, Matrix.one_apply]
        change (∑ x : Fin 3, eSf.symm (Pi.single (M := fun _ : Fin 3 => K) r (1 : K)) x * M_sf x c) =
          if r = c then 1 else 0
        have h1 : (M_sf.vecMulLinear (eSf.symm (Pi.single (M := fun _ : Fin 3 => K) r (1 : K)))) c =
            Pi.single (M := fun _ : Fin 3 => K) r (1 : K) c :=
          congrFun (eSf.apply_symm_apply (Pi.single (M := fun _ : Fin 3 => K) r (1 : K))) c
        change (∑ x : Fin 3, eSf.symm (Pi.single (M := fun _ : Fin 3 => K) r (1 : K)) x * M_sf x c) =
            Pi.single (M := fun _ : Fin 3 => K) r (1 : K) c at h1
        rw [h1]; simp [Pi.single_apply, eq_comm]
      intro hd0
      have h1 := congrArg Matrix.det hRM
      rw [Matrix.det_mul, Matrix.det_one, hd0, mul_zero] at h1
      exact one_ne_zero h1.symm
    have hu := (Matrix.isUnit_iff_isUnit_det M_sf).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinv : hu.unit.inv * M_sf = 1 := by simpa [hu.unit_spec] using hu.unit.inv_val
    intro v1 v2 h
    change M_sf *ᵥ v1 = M_sf *ᵥ v2 at h
    calc v1 = hu.unit.inv *ᵥ (M_sf *ᵥ v1) := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      _ = hu.unit.inv *ᵥ (M_sf *ᵥ v2) := by rw [h]
      _ = v2 := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  let eSfM := LinearEquiv.ofBijective M_sf.mulVecLin
    ⟨hMsf_mulVec_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hMsf_mulVec_inj⟩
  let z₁ : CR8Vec K := eSfM.symm ![0, 1, 0]
  let z₂ : CR8Vec K := eSfM.symm ![0, 0, 1]
  have hz1_pair : s ⬝ᵥ z₁ = 0 ∧ f₁ ⬝ᵥ z₁ = 1 ∧ f₂ ⬝ᵥ z₁ = 0 := by
    have h : M_sf *ᵥ z₁ = ![0, 1, 0] := eSfM.apply_symm_apply ![0, 1, 0]
    exact ⟨by simpa [M_sf, Matrix.mulVec, dotProduct, Matrix.cons_val_zero, Fin.isValue] using congrFun h 0,
           by simpa [M_sf, Matrix.mulVec, dotProduct, Matrix.cons_val_one, Fin.isValue] using congrFun h 1,
           by simpa [M_sf, Matrix.mulVec, dotProduct, Matrix.cons_val_two, Fin.isValue] using congrFun h 2⟩
  have hz2_pair : s ⬝ᵥ z₂ = 0 ∧ f₁ ⬝ᵥ z₂ = 0 ∧ f₂ ⬝ᵥ z₂ = 1 := by
    have h : M_sf *ᵥ z₂ = ![0, 0, 1] := eSfM.apply_symm_apply ![0, 0, 1]
    exact ⟨by simpa [M_sf, Matrix.mulVec, dotProduct, Matrix.cons_val_zero, Fin.isValue] using congrFun h 0,
           by simpa [M_sf, Matrix.mulVec, dotProduct, Matrix.cons_val_one, Fin.isValue] using congrFun h 1,
           by simpa [M_sf, Matrix.mulVec, dotProduct, Matrix.cons_val_two, Fin.isValue] using congrFun h 2⟩
  -- §4: Exclude ANY `3`-D group `h` outside a 2-test axis (`eight_plane_common_row.md` §4)!
  -- Because `dim E = 2 = (|I_pos| - 6) + (8 - |I_pos|)`, equality holds in Step 0b!
  -- First prove the clean §4 obstruction: if `g1 ≠ g2 ∈ act` share axis `f_t` (`t ∈ {1, 2}`)
  -- AND some `h : G_idx` has `h ≠ g1.1 ∧ h ≠ g2.1 ∧ finrank K (B_g h) = 3`, then `False`!
  have hno_dim3_outside_two_axis :
      ∀ (f_t f_o y_t y_o z_t z_o : CR8Vec K) (g1 g2 : act) (h : G_idx),
        f_t ≠ 0 → f_o ≠ 0 → y_t ≠ 0 → y_o ≠ 0 →
        f_t ⬝ᵥ z_s = 0 → f_o ⬝ᵥ z_s = 0 →
        s ⬝ᵥ z_t = 0 → f_t ⬝ᵥ z_t = 1 → f_o ⬝ᵥ z_t = 0 →
        s ⬝ᵥ z_o = 0 → f_t ⬝ᵥ z_o = 0 → f_o ⬝ᵥ z_o = 1 →
        E = Submodule.span K ({vecMulVec y_t f_t, vecMulVec y_o f_o} : Set (CR8Mat K)) →
        LinearIndependent K ![vecMulVec y_t f_t, vecMulVec y_o f_o] →
        g1 ≠ g2 →
        f_act g1 ∈ Submodule.span K {f_t} →
        f_act g2 ∈ Submodule.span K {f_t} →
        h ≠ g1.1 → h ≠ g2.1 → finrank K (B_g h) = 3 → False := by
    intro f_t f_o y_t y_o z_t z_o g1 g2 h hft hfo hyt hyo hft_zs hfo_zs
      hzt_s hzt_t hzt_o hzo_s hzo_t hzo_o hE_span hli_et h12 hg1f hg2f hne1 hne2 hrh3
    -- Since `finrank (D_g h) = 3` and every `M ∈ D_g h` has form `vecMulVec (dirs h) z`,
    -- BOTH `M_t := vecMulVec (dirs h) z_t` and `M_o := vecMulVec (dirs h) z_o` lie in `D_g h`!
    have hdh_ne : dirs h ≠ 0 := by
      intro hz
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h.2
      dsimp only [dirs] at hz
      have h1 := hα_y₀ j.1 j.2; rw [hj, hz, zero_dotProduct] at h1; exact one_ne_zero h1.symm
    have hDh_all (z : CR8Vec K) : vecMulVec (dirs h) z ∈ D_g h := by
      have hle : D_g h ≤ fixedColumnSpace (dirs h) := fun M hM => by
        obtain ⟨w, rfl⟩ := hDg_vec h M hM; exact ⟨w, rfl⟩
      have heq : D_g h = fixedColumnSpace (dirs h) :=
        Submodule.eq_of_le_of_finrank_eq hle (by rw [hDg_dim h, hrh3, finrank_fixedColumnSpace hdh_ne, Fintype.card_fin])
      rw [heq]; exact ⟨z, rfl⟩
    -- By `hDg_orth_P_bot`, `dirs h ⬝ᵥ y_t ≠ 0` and `dirs h ⬝ᵥ y_o ≠ 0`!
    have hdh_yt : dirs h ⬝ᵥ y_t ≠ 0 := by
      intro h0
      have hM0 := hDg_orth_P_bot h (vecMulVec (dirs h) z_t) (hDh_all z_t) (by
        intro b hb; rw [hP_eq] at hb
        obtain ⟨bs, ⟨q, hq_eq⟩, e, heE, rfl⟩ := Submodule.mem_sup.mp hb
        have hbs : bs = vecMulVec q s := hq_eq.symm
        have ht1 : trace ((vecMulVec (dirs h) z_t).transpose * vecMulVec q s) = 0 :=
          (trace_transpose_mul_vecMulVec_cr8 (vecMulVec (dirs h) z_t) q s).trans (by
            rw [vecMulVec_mulVec_cr8, dotProduct_comm z_t, hzt_s, zero_smul, dotProduct_zero])
        rw [hbs, Matrix.mul_add, trace_add, ht1, zero_add]
        rw [hE_span, Submodule.span_insert] at heE
        obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp heE
        obtain ⟨a1, rfl⟩ := Submodule.mem_span_singleton.mp hu1
        obtain ⟨a2, rfl⟩ := Submodule.mem_span_singleton.mp hu2
        rw [Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
          trace_transpose_mul_vecMulVec_cr8, trace_transpose_mul_vecMulVec_cr8,
          vecMulVec_mulVec_cr8, vecMulVec_mulVec_cr8, dotProduct_comm z_t, hzt_t, one_smul,
          dotProduct_comm y_t, h0, smul_zero, dotProduct_comm z_t, hzt_o, zero_smul,
          dotProduct_zero, smul_zero, add_zero])
      rcases (outerProduct_eq_zero_iff (dirs h) z_t).mp hM0 with h1 | h2
      · exact hdh_ne h1
      · exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [h2] using hzt_t)
    -- Also `x_act g1, x_act g2` span `F`, so `∀ v ∈ F, vecMulVec v f_t ∈ U_g g1.1 ⊔ U_g g2.1`!
    have hvt_in_U12 (v : CR8Vec K) (hvF : v ∈ F) : vecMulVec v f_t ∈ U_g g1.1 ⊔ U_g g2.1 := by
      have hli_x : LinearIndependent K ![x_act g1, x_act g2] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp hg1f
        obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp hg2f
        have hc1_ne : c1 ≠ 0 := fun h0 => (hact_spec g1).2.2.1 (by rw [← hc1, h0, zero_smul])
        have hc2_ne : c2 ≠ 0 := fun h0 => (hact_spec g2).2.2.1 (by rw [← hc2, h0, zero_smul])
        have hcomb0 : (a * c1⁻¹) • vecMulVec (x_act g1) (f_act g1) +
            (b * c2⁻¹) • vecMulVec (x_act g2) (f_act g2) = 0 := by
          rw [← hc1, ← hc2, vecMulVec_smul_cr8, vecMulVec_smul_cr8, smul_smul, smul_smul,
            mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one, mul_assoc, inv_mul_cancel₀ hc2_ne, mul_one,
            ← smul_vecMulVec_cr8, ← smul_vecMulVec_cr8, ← add_vecMulVec, hab]
          ext r c; simp [vecMulVec_apply]
        have hU1 := hUg_le_Qrep g1.1 (hact_spec g1).2.2.2.2.1
        have hU2 := hUg_le_Qrep g2.1 (hact_spec g2).2.2.2.2.1
        have hq0 : (a * c1⁻¹) • qRep ⟨_, hU1⟩ + (b * c2⁻¹) • qRep ⟨_, hU2⟩ = 0 := by
          rw [← map_smul, ← map_smul, ← map_add]
          have : (a * c1⁻¹) • (⟨_, hU1⟩ : Q_rep) + (b * c2⁻¹) • (⟨_, hU2⟩ : Q_rep) = 0 := Subtype.ext hcomb0
          rw [this, map_zero]
        have hq1_ne : qRep ⟨_, hU1⟩ ≠ 0 := fun hz => by
          have h0 : vecMulVec (x_act g1) (f_act g1) = 0 := congrArg Subtype.val (hqRep_inj (hz.trans (map_zero qRep).symm))
          rcases (outerProduct_eq_zero_iff _ _).mp h0 with h' | h'
          · exact (hact_spec g1).2.1 h'
          · exact (hact_spec g1).2.2.1 h'
        obtain ⟨j1, hj1⟩ : ∃ j1 : J, qRep ⟨_, hU1⟩ j1 ≠ 0 := by by_contra! hm; exact hq1_ne (funext hm)
        have hgr1 : grp j1 = g1.1 := by
          by_contra hne; exact hj1 (by simp [qRep, hUg_vanish g1.1 _ (hact_spec g1).2.2.2.2.1 j1 hne])
        have h1 := congrFun hq0 j1
        have hg2_zero : qRep ⟨_, hU2⟩ j1 = 0 := by
          simp [qRep, hUg_vanish g2.1 _ (hact_spec g2).2.2.2.2.1 j1 (by rw [hgr1]; exact fun heq => h12 (Subtype.ext heq))]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg2_zero, mul_zero, add_zero, Pi.zero_apply] at h1
        have ha : a = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hj1)).resolve_right (inv_ne_zero hc1_ne)
        rw [ha, zero_smul, zero_add] at hab
        exact ⟨ha, (smul_eq_zero.mp hab).resolve_right (hact_spec g2).2.1⟩
      have hsp_eq : Submodule.span K ({x_act g1, x_act g2} : Set (CR8Vec K)) = F := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]; rintro w (rfl | rfl); exact (hact_spec g1).1; exact (hact_spec g2).1
        · have hr : Set.range (![x_act g1, x_act g2] : Fin 2 → CR8Vec K) = {x_act g1, x_act g2} := by ext w; simp [eq_comm, or_comm]
          rw [← hr, finrank_span_eq_card hli_x, Fintype.card_fin, hF]
      rw [← hsp_eq, Submodule.span_insert] at hvF
      obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.mem_sup.mp hvF
      obtain ⟨a1, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      obtain ⟨a2, rfl⟩ := Submodule.mem_span_singleton.mp hv2
      obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp hg1f
      obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp hg2f
      have hc1_ne : c1 ≠ 0 := fun h0 => (hact_spec g1).2.2.1 (by rw [← hc1, h0, zero_smul])
      have hc2_ne : c2 ≠ 0 := fun h0 => (hact_spec g2).2.2.1 (by rw [← hc2, h0, zero_smul])
      have heq : vecMulVec (a1 • x_act g1 + a2 • x_act g2) f_t =
          (a1 * c1⁻¹) • vecMulVec (x_act g1) (f_act g1) + (a2 * c2⁻¹) • vecMulVec (x_act g2) (f_act g2) := by
        rw [← hc1, ← hc2, add_vecMulVec, smul_vecMulVec_cr8, smul_vecMulVec_cr8, vecMulVec_smul_cr8, vecMulVec_smul_cr8,
          smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one,
          mul_assoc, inv_mul_cancel₀ hc2_ne, mul_one]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (hact_spec g1).2.2.2.2.1))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (hact_spec g2).2.2.2.2.1))
    -- Decompose each `e_vec i = c_t i • (y_t ⊗ f_t) + c_o i • (y_o ⊗ f_o)` for `i ∈ G`!
    have hcoeff_G (i : I) (hiG : i ∈ G) :
        ∃ ct co : K, e_vec i = ct • vecMulVec y_t f_t + co • vecMulVec y_o f_o := by
      have hm : e_vec i ∈ E := Submodule.subset_span ⟨i, hiG, rfl⟩
      rw [hE_span, Submodule.span_insert] at hm
      obtain ⟨u1, hu1, u2, hu2, heq⟩ := Submodule.mem_sup.mp hm
      obtain ⟨ct, rfl⟩ := Submodule.mem_span_singleton.mp hu1
      obtain ⟨co, rfl⟩ := Submodule.mem_span_singleton.mp hu2
      exact ⟨ct, co, heq.symm⟩
    choose ct_G co_G hctco_G using fun i : G => hcoeff_G i.1 i.2
    -- Contracting `C = vecMulVec v f_t` with `B_t = (dirs h ⊗ z_t)ᵀ` and `B_o = (dirs h ⊗ z_o)ᵀ`
    -- yields eq. (8): `∑_{i ∈ G} ct_G i * γ(v ⊗ f_t) i • U_i = (dirs h ⬝ᵥ y_t)⁻¹ • (v ⊗ dirs h)`
    -- and `∑_{i ∈ G} co_G i * γ(v ⊗ f_t) i • U_i = 0`!
    have hEq8_t (v : CR8Vec K) (hvF : v ∈ F) :
        (∑ i : G, (ct_G i * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1) =
          (dirs h ⬝ᵥ y_t)⁻¹ • vecMulVec v (dirs h) := by
      let B_t : CR8Mat K := (vecMulVec (dirs h) z_t).transpose
      have hrot := alg.rotate.exact_formula B_t (vecMulVec v f_t)
      change vecMulVec v f_t * B_t =
        ∑ i : I, (trace (alg.V i * B_t) * trace (alg.W i * vecMulVec v f_t)) • alg.U i at hrot
      have hlhs : vecMulVec v f_t * B_t = vecMulVec v (dirs h) := by
        have hBt : B_t = vecMulVec z_t (dirs h) := by ext r c; simp [B_t, vecMulVec_apply, mul_comm]
        rw [hBt, vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, hzt_t, one_smul]
      rw [hlhs] at hrot
      have hsumG : (∑ i : I, (trace (alg.V i * B_t) * trace (alg.W i * vecMulVec v f_t)) • alg.U i) =
          ∑ i : G, (trace (alg.V i.1 * B_t) * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1 := by
        apply Finset.sum_congr_set G _ _ (fun _ _ => rfl)
        intro i hiG
        by_cases hgr : grp ⟨i, hiG⟩ = h
        · obtain ⟨C1, hC1, C2, hC2, hCeq⟩ := Submodule.mem_sup.mp (hvt_in_U12 v hvF)
          have h0 : trace (alg.W i * vecMulVec v f_t) = 0 := by
            rw [← hCeq, Matrix.mul_add, trace_add,
              hUg_vanish g1.1 C1 hC1 ⟨i, hiG⟩ (by rw [hgr]; exact hne1),
              hUg_vanish g2.1 C2 hC2 ⟨i, hiG⟩ (by rw [hgr]; exact hne2), add_zero]
          simp [h0]
        · have h0 : trace (alg.V i * B_t) = 0 := by
            rw [Matrix.trace_mul_comm]
            exact hDh_all z_t (grp ⟨i, hiG⟩) hgr (alg.V i)
              (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩)
          simp [h0]
      rw [hsumG] at hrot
      have htr_i (i : G) : trace (alg.V i.1 * B_t) = (dirs h ⬝ᵥ y_t) * ct_G i := by
        rw [Matrix.trace_mul_comm]
        have hVi : alg.V i.1 = vecMulVec (alg.V i.1 *ᵥ z_s) s + e_vec i.1 := by simp [e_vec, pr₀]
        rw [hVi, hctco_G i, Matrix.mul_add, trace_add, Matrix.mul_add, trace_add,
          Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
          trace_transpose_mul_vecMulVec_cr8, trace_transpose_mul_vecMulVec_cr8,
          trace_transpose_mul_vecMulVec_cr8, vecMulVec_mulVec_cr8, vecMulVec_mulVec_cr8, vecMulVec_mulVec_cr8,
          dotProduct_comm z_t, hzt_s, zero_smul, dotProduct_zero, zero_add,
          dotProduct_comm z_t, hzt_t, one_smul, dotProduct_comm z_t, hzt_o, zero_smul,
          dotProduct_zero, smul_zero, add_zero, dotProduct_comm y_t, smul_eq_mul, mul_comm]
      simp_rw [htr_i] at hrot
      have hfac : (dirs h ⬝ᵥ y_t) • (∑ i : G, (ct_G i * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1) =
          vecMulVec v (dirs h) := by
        rw [Finset.smul_sum, hrot]
        refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring
      calc _ = (dirs h ⬝ᵥ y_t)⁻¹ • ((dirs h ⬝ᵥ y_t) • _) := by rw [smul_smul, inv_mul_cancel₀ hdh_yt, one_smul]
        _ = (dirs h ⬝ᵥ y_t)⁻¹ • vecMulVec v (dirs h) := by rw [hfac]
    have hdh_yo : dirs h ⬝ᵥ y_o ≠ 0 := by
      intro h0
      have hM0 := hDg_orth_P_bot h (vecMulVec (dirs h) z_o) (hDh_all z_o) (by
        intro b hb; rw [hP_eq] at hb
        obtain ⟨bs, ⟨q, hq_eq⟩, e, heE, rfl⟩ := Submodule.mem_sup.mp hb
        have hbs : bs = vecMulVec q s := hq_eq.symm
        have ht1 : trace ((vecMulVec (dirs h) z_o).transpose * vecMulVec q s) = 0 :=
          (trace_transpose_mul_vecMulVec_cr8 (vecMulVec (dirs h) z_o) q s).trans (by
            rw [vecMulVec_mulVec_cr8, dotProduct_comm z_o, hzo_s, zero_smul, dotProduct_zero])
        rw [hbs, Matrix.mul_add, trace_add, ht1, zero_add]
        rw [hE_span, Submodule.span_insert] at heE
        obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp heE
        obtain ⟨a1, rfl⟩ := Submodule.mem_span_singleton.mp hu1
        obtain ⟨a2, rfl⟩ := Submodule.mem_span_singleton.mp hu2
        rw [Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
          trace_transpose_mul_vecMulVec_cr8, trace_transpose_mul_vecMulVec_cr8,
          vecMulVec_mulVec_cr8, vecMulVec_mulVec_cr8, dotProduct_comm z_o, hzo_t, zero_smul, dotProduct_zero,
          smul_zero, zero_add, dotProduct_comm z_o, hzo_o, one_smul, dotProduct_comm y_o, h0, smul_zero])
      rcases (outerProduct_eq_zero_iff (dirs h) z_o).mp hM0 with h1 | h2
      · exact hdh_ne h1
      · exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [h2] using hzo_o)
    have hEq8_o (v : CR8Vec K) (hvF : v ∈ F) :
        (∑ i : G, (co_G i * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1) = 0 := by
      let B_o : CR8Mat K := (vecMulVec (dirs h) z_o).transpose
      have hrot := alg.rotate.exact_formula B_o (vecMulVec v f_t)
      change vecMulVec v f_t * B_o =
        ∑ i : I, (trace (alg.V i * B_o) * trace (alg.W i * vecMulVec v f_t)) • alg.U i at hrot
      have hlhs : vecMulVec v f_t * B_o = 0 := by
        have hBo : B_o = vecMulVec z_o (dirs h) := by ext r c; simp [B_o, vecMulVec_apply, mul_comm]
        rw [hBo, vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, hzo_t, zero_smul]
        ext r c; simp [vecMulVec_apply]
      rw [hlhs] at hrot
      have hsumG : (∑ i : I, (trace (alg.V i * B_o) * trace (alg.W i * vecMulVec v f_t)) • alg.U i) =
          ∑ i : G, (trace (alg.V i.1 * B_o) * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1 := by
        apply Finset.sum_congr_set G _ _ (fun _ _ => rfl)
        intro i hiG
        by_cases hgr : grp ⟨i, hiG⟩ = h
        · obtain ⟨C1, hC1, C2, hC2, hCeq⟩ := Submodule.mem_sup.mp (hvt_in_U12 v hvF)
          have h0 : trace (alg.W i * vecMulVec v f_t) = 0 := by
            rw [← hCeq, Matrix.mul_add, trace_add,
              hUg_vanish g1.1 C1 hC1 ⟨i, hiG⟩ (by rw [hgr]; exact hne1),
              hUg_vanish g2.1 C2 hC2 ⟨i, hiG⟩ (by rw [hgr]; exact hne2), add_zero]
          simp [h0]
        · have h0 : trace (alg.V i * B_o) = 0 := by
            rw [Matrix.trace_mul_comm]
            exact hDh_all z_o (grp ⟨i, hiG⟩) hgr (alg.V i)
              (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩)
          simp [h0]
      rw [hsumG] at hrot
      have htr_i (i : G) : trace (alg.V i.1 * B_o) = (dirs h ⬝ᵥ y_o) * co_G i := by
        rw [Matrix.trace_mul_comm]
        have hVi : alg.V i.1 = vecMulVec (alg.V i.1 *ᵥ z_s) s + e_vec i.1 := by simp [e_vec, pr₀]
        rw [hVi, hctco_G i, Matrix.mul_add, trace_add, Matrix.mul_add, trace_add,
          Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
          trace_transpose_mul_vecMulVec_cr8, trace_transpose_mul_vecMulVec_cr8,
          trace_transpose_mul_vecMulVec_cr8, vecMulVec_mulVec_cr8, vecMulVec_mulVec_cr8, vecMulVec_mulVec_cr8,
          dotProduct_comm z_o, hzo_s, zero_smul, dotProduct_zero, zero_add,
          dotProduct_comm z_o, hzo_t, zero_smul, dotProduct_zero, smul_zero, zero_add,
          dotProduct_comm z_o, hzo_o, one_smul, dotProduct_comm y_o, smul_eq_mul, mul_comm]
      simp_rw [htr_i] at hrot
      have hfac : (dirs h ⬝ᵥ y_o) • (∑ i : G, (co_G i * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1) = 0 := by
        rw [Finset.smul_sum]
        calc (∑ i : G, (dirs h ⬝ᵥ y_o) • (co_G i * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1)
          _ = ∑ i : G, ((dirs h ⬝ᵥ y_o) * co_G i * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1 :=
              Finset.sum_congr rfl (fun i _ => by rw [smul_smul, mul_assoc])
          _ = 0 := hrot.symm
      exact (smul_eq_zero.mp hfac).resolve_left hdh_yo
    -- Now use equality `finrank E = 2 = finrank E_pos + (8 - I_pos.ncard)` to split `I_pos` by normalized `γ`!
    -- Specifically, `A_pos.ker` (`dim = |I_pos| - 6`) equals the coordinate image of `E_pos^*`
    -- and is invariant under `diag(γ(v ⊗ s) / γ(v₀ ⊗ s))` for all `v ∈ F`!
    let I_zero : Set I := G \ I_pos
    have hcard_diff : I_zero.ncard = 8 - I_pos.ncard := by
      have h' := ncard_diff_of_subset_cr8 hIpos_sub; rw [hG8] at h'; dsimp only [I_zero]; omega
    have hIpos_ge6 : 6 ≤ I_pos.ncard := by
      have hle : finrank K (Submodule.span K (alg.U '' I_pos)) ≤ I_pos.ncard := by
        have h1 : Submodule.span K (alg.U '' I_pos) = Submodule.span K (Set.range fun i : I_pos => alg.U i.1) := by
          congr 1; ext M; exact ⟨fun ⟨i, hi, hm⟩ => ⟨⟨i, hi⟩, hm⟩, fun ⟨⟨i, hi⟩, hm⟩ => ⟨i, hi, hm⟩⟩
        rw [h1, ← Set.fintypeCard_eq_ncard I_pos]; exact finrank_range_le_card (R := K) _
      omega
    have hIpos_le8 : I_pos.ncard ≤ 8 := (Set.ncard_le_ncard hIpos_sub (Set.toFinite G)).trans (le_of_eq hG8)
    have hE_split : E = E_pos ⊔ Submodule.span K (e_vec '' I_zero) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr; rintro _ ⟨i, hiG, rfl⟩
        by_cases hi : i ∈ I_pos
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩)
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, ⟨hiG, hi⟩, rfl⟩)
      · exact sup_le (Submodule.span_mono (Set.image_mono hIpos_sub))
          (Submodule.span_mono (Set.image_mono Set.diff_subset))
    have hIz_dim_le : finrank K (Submodule.span K (e_vec '' I_zero)) ≤ I_zero.ncard := by
      have h1 : Submodule.span K (e_vec '' I_zero) = Submodule.span K (Set.range fun i : I_zero => e_vec i.1) := by
        congr 1; ext M; exact ⟨fun ⟨i, hi, hm⟩ => ⟨⟨i, hi⟩, hm⟩, fun ⟨⟨i, hi⟩, hm⟩ => ⟨i, hi, hm⟩⟩
      rw [h1, ← Set.fintypeCard_eq_ncard I_zero]; exact finrank_range_le_card (R := K) _
    have hsupE := Submodule.finrank_sup_add_finrank_inf_eq E_pos (Submodule.span K (e_vec '' I_zero))
    rw [← hE_split, hE_eq2] at hsupE
    have hEpos_eq : finrank K E_pos = I_pos.ncard - 6 := by omega
    have hIz_eq : finrank K (Submodule.span K (e_vec '' I_zero)) = I_zero.ncard := by omega
    have hE_inf_bot : E_pos ⊓ Submodule.span K (e_vec '' I_zero) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    -- Normalized ratio `ρ : I_pos → CR8Vec K` defined by `ρ i := (γ(v₀ ⊗ s) i)⁻¹ • (s ᵥ* alg.W i)`!
    -- Wait: on `v ∈ F`, `γ(v ⊗ s) i = (s ᵥ* alg.W i) ⬝ᵥ v`, so `ρ i ⬝ᵥ v = γ(v ⊗ s) i / γ(v₀ ⊗ s) i`!
    let ρ : I_pos → CR8Vec K := fun i =>
      (alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1)⁻¹ • (s ᵥ* alg.W i.1)
    have hρ_dot (i : I_pos) (v : F) :
        ρ i ⬝ᵥ v.1 = (alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1)⁻¹ *
          alg.toCoefficients.gamma (vecMulVec v.1 s) i.1 := by
      have hgam (w : CR8Vec K) :
          alg.toCoefficients.gamma (vecMulVec w s) i.1 = (s ᵥ* alg.W i.1) ⬝ᵥ w := by
        change trace (alg.W i.1 * vecMulVec w s) = _
        rw [trace_mul_vecMulVec_cr8, Matrix.dotProduct_mulVec]
      dsimp only [ρ]
      rw [smul_dotProduct, smul_eq_mul, hgam v.1]
    have hApos_inv (v : F) (c : I_pos → K) (hc : c ∈ A_pos.ker) :
        sevenPlaneDiagOp ρ v.1 c ∈ A_pos.ker := by
      -- Since `finrank E_pos = finrank A_pos.ker`, `c` comes from some `φ : CR8Mat K →ₗ[K] K` killing `B_s`!
      let Wc := Classical.choose (Submodule.exists_isCompl E_pos)
      let hWc := Classical.choose_spec (Submodule.exists_isCompl E_pos)
      let projE : CR8Mat K →ₗ[K] E_pos := Submodule.projectionOnto E_pos Wc hWc
      let evE' : (E_pos →ₗ[K] K) →ₗ[K] A_pos.ker := {
        toFun := fun ψ =>
          let ψ_ext : CR8Mat K →ₗ[K] K := (ψ.comp projE).comp pr₀
          ⟨fun i => ψ_ext (e_vec i.1), by
            change (∑ i : I_pos, (ψ_ext (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1) = 0
            exact hE_orth_Apos ψ_ext (fun b hb => by simp [ψ_ext, hpr₀_Bs b hb]) v₀⟩
        map_add' := fun ψ1 ψ2 => by ext i; simp [LinearMap.comp_apply]
        map_smul' := fun r ψ => by ext i; simp [LinearMap.comp_apply] }
      have hinj' : Function.Injective evE' := by
        intro ψ1 ψ2 h'; ext ⟨M, hM⟩
        induction hM using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨i, hi, rfl⟩ := hy
            have hi' := congrFun (congrArg Subtype.val h') ⟨i, hi⟩
            dsimp only [evE', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at hi'
            have hproj : projE (e_vec i) = ⟨e_vec i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ :=
              Submodule.projectionOnto_apply_left hWc ⟨e_vec i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
            change ψ1 (projE (pr₀ (e_vec i))) = ψ2 (projE (pr₀ (e_vec i))) at hi'
            rw [hpr₀_id _ (hpr₀_B0 _), hproj] at hi'
            exact hi'
        | zero => change ψ1 0 = ψ2 0; simp only [map_zero]
        | add x y hx hy ihx ihy =>
            have h1 : (⟨x + y, E_pos.add_mem hx hy⟩ : E_pos) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
            rw [h1, map_add, map_add, ihx, ihy]
        | smul r x hx ihx =>
            have h1 : (⟨r • x, E_pos.smul_mem r hx⟩ : E_pos) = r • ⟨x, hx⟩ := rfl
            rw [h1, map_smul, map_smul, ihx]
      have hsurj' : Function.Surjective evE' :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          rw [Module.finrank_linearMap, finrank_self, mul_one, hEpos_eq]; omega)).mp hinj'
      obtain ⟨ψ, hψ⟩ := hsurj' ⟨c, hc⟩
      let ψ_ext : CR8Mat K →ₗ[K] K := (ψ.comp projE).comp pr₀
      have hc_eq (i : I_pos) : c i = ψ_ext (e_vec i.1) := (congrFun (congrArg Subtype.val hψ) i).symm
      change (∑ i : I_pos, ((ρ i ⬝ᵥ v.1) * c i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1) = 0
      have hsimp : (∑ i : I_pos, ((ρ i ⬝ᵥ v.1) * c i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1) =
          ∑ i : I_pos, (ψ_ext (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hρ_dot i v, hc_eq i]
        have hnz : alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1 ≠ 0 := hv0_nz i
        congr 1
        calc (alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1)⁻¹ *
              alg.toCoefficients.gamma (vecMulVec v.1 s) i.1 *
              ψ_ext (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1
            = ((alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1)⁻¹ *
                alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) *
              (ψ_ext (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hnz, one_mul]
      rw [hsimp]
      exact hE_orth_Apos ψ_ext (fun b hb => by simp [ψ_ext, hpr₀_Bs b hb]) v
    -- Spectral split of `A_pos.ker` along `ρ_F : I_pos → CR8Vec K` (projected onto `F` via `v ↦ v - (x₀ · v) x_star`)!
    -- Even cleaner: pick `v₁ ∈ F` linearly independent from `v₀` so `v₀, v₁` is a basis of `F`!
    have hsp_v0_ne : Submodule.span K {v₀} ≠ (⊤ : Submodule K F) := by
      intro htop
      have hv0_ne : v₀ ≠ 0 := by
        intro h0
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I_pos, True := by
          have : 0 < I_pos.ncard := by omega
          obtain ⟨i, hi⟩ := exists_mem_of_ncard_ne_zero_cr8 (A := I_pos) (by omega)
          exact ⟨⟨i, hi⟩, trivial⟩
        exact hv0_nz i₀ (by rw [h0]; simp [formI, show vecMulVec (0 : CR8Vec K) s = 0 from by ext r c; simp [vecMulVec]])
      have h1 : finrank K (Submodule.span K ({v₀} : Set F)) = 1 :=
        finrank_span_singleton hv0_ne
      rw [htop, finrank_top, hF] at h1; omega
    obtain ⟨v₁, _, hv1_out⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hsp_v0_ne)
    -- Group `I_pos` by the single scalar `μ i := ρ i ⬝ᵥ v₁.1` (`I_pos` has constant `ρ i ⬝ᵥ v₀.1 = 1`)!
    let μ : I_pos → K := fun i => ρ i ⬝ᵥ v₁.1
    let ρ2 : I_pos → CR8Vec K := fun i => ![1, μ i, 0]
    have hApos_inv2 (y : CR8Vec K) (c : I_pos → K) (hc : c ∈ A_pos.ker) :
        sevenPlaneDiagOp ρ2 y c ∈ A_pos.ker := by
      have h1 : sevenPlaneDiagOp ρ2 y c = y 0 • c + y 1 • sevenPlaneDiagOp ρ v₁.1 c := by
        ext i; simp [sevenPlaneDiagOp, ρ2, μ, dotProduct, Fin.sum_univ_three]; ring
      rw [h1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ (hApos_inv v₁ c hc))
    -- Now split `I_pos` by `μ`: `M_vals := Finset.univ.image μ`!
    let M_vals : Finset K := Finset.univ.image μ
    let A_grp : M_vals → Submodule K (CR8Mat K) := fun m =>
      Submodule.span K (Set.range fun i : {i : I_pos // μ i = m.1} => alg.U i.1.1)
    let E_grp : M_vals → Submodule K (CR8Mat K) := fun m =>
      Submodule.span K (Set.range fun i : {i : I_pos // μ i = m.1} => e_vec i.1.1)
    -- Every `A_grp m` has `P_m^A (vecMulVec v η) = γ_m(v) • L_m^A(η)` -> CANNOT contain `F ⊗ K(dirs h)`!
    -- Using `seven_plane_diag_invariance_spectral_split ρ2 A_pos.ker hApos_inv2`, `A_pos.ker` splits by `m : M_vals`!
    obtain ⟨M', _, dM', KM', pM', hdM'_inj, hKM'_supp, hpM'_sum, _, _⟩ :=
      seven_plane_diag_invariance_spectral_split ρ2 A_pos.ker hApos_inv2
    let KA_m : M_vals → Submodule K A_pos.ker := fun m => {
      carrier := {c | ∀ i : I_pos, μ i ≠ m.1 → c.1 i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun h1 h2 i hi => by simp [h1 i hi, h2 i hi]
      smul_mem' := fun r _ h1 i hi => by simp [h1 i hi] }
    have hKAm_sup : (⨆ m : M_vals, KA_m m) = ⊤ := by
      rw [eq_top_iff]; intro c _
      rw [← hpM'_sum c]
      refine Submodule.sum_mem _ (fun m' _ => ?_)
      by_cases h0 : (pM' m' c : A_pos.ker) = 0
      · rw [h0]; exact Submodule.zero_mem _
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I_pos, (pM' m' c : A_pos.ker).1 i₀ ≠ 0 := by
          by_contra! hall; apply h0; apply Subtype.ext; ext i; exact hall i
        have hdm : ρ2 i₀ = dM' m' := by
          by_contra hne; exact hi₀ (hKM'_supp m' (pM' m' c) i₀ hne)
        let m : M_vals := ⟨μ i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩
        refine Submodule.mem_iSup_of_mem m (fun i hi => ?_)
        have hne : ρ2 i ≠ dM' m' := fun heq => hi (by
          have := congrFun (heq.trans hdm.symm) 1; simpa [ρ2] using this)
        exact hKM'_supp m' (pM' m' c) i hne
    have hKAm_sum : (∑ m : M_vals, finrank K (KA_m m)) = finrank K A_pos.ker := by
      let σM : (∀ m : M_vals, KA_m m) →ₗ[K] A_pos.ker := {
        toFun := fun x => ∑ m : M_vals, (x m : A_pos.ker)
        map_add' := fun x y => by simp [Finset.sum_add_distrib]
        map_smul' := fun r x => by simp [Finset.smul_sum] }
      have hinj : Function.Injective σM := by
        refine cr8_injective K (∀ m : M_vals, KA_m m) A_pos.ker σM ?_
        intro x hx
        funext m; apply Subtype.ext; apply Subtype.ext; funext i
        by_cases hi : μ i = m.1
        · have h0 : (∑ k : M_vals, (x k).1.1 i) = 0 := by
            have hx' := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) i
            change (∑ k : M_vals, (x k : A_pos.ker)).1 i = (0 : A_pos.ker).1 i at hx'
            rw [Submodule.coe_sum, Finset.sum_apply] at hx'
            exact hx'
          rw [Finset.sum_eq_single m (fun k _ hk => (x k).2 i (by rw [hi]; exact fun heq => hk (Subtype.ext heq.symm))) (by simp)] at h0
          exact h0
        · exact (x m).2 i hi
      have hsurj : Function.Surjective σM := by
        rw [← LinearMap.range_eq_top, ← hKAm_sup]
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ (fun m _ => Submodule.mem_iSup_of_mem m (x m).2)
        · apply iSup_le; intro m v hv
          refine ⟨fun k => if hk : k = m then hk ▸ ⟨v, hv⟩ else 0, ?_⟩
          change ∑ k : M_vals, _ = v
          rw [Finset.sum_eq_single m (fun k _ hk => by simp [hk]) (by simp)]; simp
      have heq := (LinearEquiv.ofBijective σM ⟨hinj, hsurj⟩).finrank_eq
      exact (cr8_dimension K M_vals (fun m => KA_m m)).symm.trans heq
    -- Consequently `U_F = ⊕_{m : M_vals} A_grp m` (direct sum inside 6D `U_F`)!
    let U_F : Submodule K (CR8Mat K) := Submodule.span K (alg.U '' I_pos)
    have hAg_le_UF (m : M_vals) : A_grp m ≤ U_F := by
      apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.1.1, i.1.2, rfl⟩
    have hAg_card_dim (m : M_vals) :
        (Finset.univ.filter (fun i : I_pos => μ i = m.1)).card =
          finrank K (A_grp m) + finrank K (KA_m m) := by
      let Im := Finset.univ.filter (fun i : I_pos => μ i = m.1)
      let evA : (Im → K) →ₗ[K] CR8Mat K := {
        toFun := fun c => ∑ i : Im, (c i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1) • alg.U i.1.1
        map_add' := fun c1 c2 => by simp [add_mul, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          simp [Finset.smul_sum, smul_smul]; apply Finset.sum_congr rfl; intro i _; ring_nf }
      have hrng : evA.range = A_grp m := by
        apply le_antisymm
        · rintro _ ⟨c, rfl⟩
          exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨i.1, (Finset.mem_filter.mp i.2).2⟩, rfl⟩))
        · apply Submodule.span_le.mpr; rintro _ ⟨⟨i, hi⟩, rfl⟩
          have hm : i ∈ Im := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          let g0 := alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1
          have hg0 : g0 ≠ 0 := hv0_nz i
          refine ⟨Pi.single (M := fun _ : Im => K) ⟨i, hm⟩ (g0⁻¹ : K), ?_⟩
          change ∑ j : Im, (Pi.single (M := fun _ : Im => K) ⟨i, hm⟩ (g0⁻¹ : K) j *
            alg.toCoefficients.gamma (vecMulVec v₀.1 s) j.1.1) • alg.U j.1.1 = alg.U i.1
          rw [Finset.sum_eq_single ⟨i, hm⟩ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
          simp [g0, inv_mul_cancel₀ hg0]
      let extA : evA.ker →ₗ[K] KA_m m := {
        toFun := fun c => ⟨⟨fun i => if hi : i ∈ Im then c.1 ⟨i, hi⟩ else 0, by
          rw [LinearMap.mem_ker]; dsimp only [A_pos, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : I_pos => i ∈ Im)]
          have h2 : ∑ i ∈ Finset.univ.filter (fun i : I_pos => i ∉ Im),
              ((if hi : i ∈ Im then c.1 ⟨i, hi⟩ else 0) *
                alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1 = 0 :=
            Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          rw [h2, add_zero]
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : I_pos => i ∈ Im),
              ((if hi : i ∈ Im then c.1 ⟨i, hi⟩ else 0) *
                alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1 =
              ∑ i : Im, (c.1 i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1) • alg.U i.1.1 := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.sum_coe_sort Im (fun i => ((if hi : i ∈ Im then c.1 ⟨i, hi⟩ else 0) *
                alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1)]
            exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
          have hker : ∑ i : Im, (c.1 i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1) • alg.U i.1.1 = 0 := by
            have hc2 := LinearMap.mem_ker.mp c.2
            dsimp only [evA, LinearMap.coe_mk, AddHom.coe_mk] at hc2
            exact hc2
          rw [h1]; exact hker⟩,
          fun i hi => by
            have hnot : i ∉ Im := fun hm => hi (Finset.mem_filter.mp hm).2
            simp [hnot]⟩
        map_add' := fun c1 c2 => by
          apply Subtype.ext; apply Subtype.ext; funext i
          change (if hi : i ∈ Im then (c1 + c2).1 ⟨i, hi⟩ else 0) =
            (if hi : i ∈ Im then c1.1 ⟨i, hi⟩ else 0) + (if hi : i ∈ Im then c2.1 ⟨i, hi⟩ else 0)
          by_cases hi : i ∈ Im
          · rw [dif_pos hi, dif_pos hi, dif_pos hi]
            exact congrFun (Submodule.coe_add c1 c2) ⟨i, hi⟩
          · rw [dif_neg hi, dif_neg hi, dif_neg hi, add_zero]
        map_smul' := fun r c => by
          apply Subtype.ext; apply Subtype.ext; funext i
          change (if hi : i ∈ Im then (r • c).1 ⟨i, hi⟩ else 0) =
            r • (if hi : i ∈ Im then c.1 ⟨i, hi⟩ else 0)
          by_cases hi : i ∈ Im
          · rw [dif_pos hi, dif_pos hi]
            exact congrFun (Submodule.coe_smul r c) ⟨i, hi⟩
          · rw [dif_neg hi, dif_neg hi, smul_zero] }
      have hbij : Function.Bijective extA :=
        ⟨fun c1 c2 h' => by
          apply Subtype.ext; funext ⟨i, hi⟩
          have h1 := congrFun (congrArg (fun x : KA_m m => x.1.1) h') i; simpa [extA, hi] using h1,
         fun c => ⟨⟨fun i => c.1.1 i.1, by
           rw [LinearMap.mem_ker]; dsimp only [evA, LinearMap.coe_mk, AddHom.coe_mk]
           have h0 : ∑ i : I_pos, (c.1.1 i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1 = 0 := by
             have hc12 := LinearMap.mem_ker.mp c.1.2
             dsimp only [A_pos, LinearMap.coe_mk, AddHom.coe_mk] at hc12
             exact hc12
           rw [← h0]; symm
           rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : I_pos => μ i = m.1)]
           have h2 : ∑ i ∈ Finset.univ.filter (fun i : I_pos => ¬ μ i = m.1),
               (c.1.1 i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1 = 0 :=
             Finset.sum_eq_zero (fun i hi => by rw [c.2 i (Finset.mem_filter.mp hi).2, zero_mul, zero_smul])
           rw [h2, add_zero]
           have hfilt : Finset.univ.filter (fun i : I_pos => μ i = m.1) = Im := rfl
           rw [hfilt]
           exact (Finset.sum_coe_sort Im (fun i => (c.1.1 i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1)).symm⟩,
          by apply Subtype.ext; apply Subtype.ext; funext i
             dsimp only [extA, LinearMap.coe_mk, AddHom.coe_mk]
             by_cases hi : i ∈ Im
             · rw [dif_pos hi]
             · have hne : μ i ≠ m.1 := fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
               rw [dif_neg hi, c.2 i hne]⟩⟩
      have hker_eq := (LinearEquiv.ofBijective extA hbij).finrank_eq
      have hrn := evA.finrank_range_add_finrank_ker
      rw [hrng, hker_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
      exact hrn.symm
    have hAg_sum6 : (∑ m : M_vals, finrank K (A_grp m)) = 6 := by
      have hsum_card : (∑ m : M_vals, (Finset.univ.filter (fun i : I_pos => μ i = m.1)).card) = I_pos.ncard := by
        have h' := sum_card_fiber_eq_card_cr8
          (fun i : I_pos => (⟨μ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : M_vals))
        rw [Set.fintypeCard_eq_ncard] at h'
        rw [← h']
        refine Finset.sum_congr rfl fun m _ => congrArg Finset.card ?_
        ext i; simp [Subtype.ext_iff]
      have hadd : (∑ m : M_vals, (Finset.univ.filter (fun i : I_pos => μ i = m.1)).card) =
          (∑ m : M_vals, finrank K (A_grp m)) + (∑ m : M_vals, finrank K (KA_m m)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => hAg_card_dim m
      rw [hsum_card, hKAm_sum] at hadd; omega
    -- Build projections `PA m : U_F →ₗ[K] U_F` onto `A_grp m.comap U_F.subtype`!
    let A_sub : M_vals → Submodule K U_F := fun m => (A_grp m).comap U_F.subtype
    have hAsub_dim (m : M_vals) : finrank K (A_sub m) = finrank K (A_grp m) := by
      have hm : (A_sub m).map U_F.subtype = A_grp m := map_comap_subtype_eq_cr8 (hAg_le_UF m)
      rw [← Submodule.finrank_map_subtype_eq U_F, hm]
    have hAsub_sup : (⨆ m : M_vals, A_sub m) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨M, hM⟩ _
      have h1 : M ∈ ⨆ m : M_vals, A_grp m := by
        induction hM using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨i, hi, rfl⟩ := hy
            let m : M_vals := ⟨μ ⟨i, hi⟩, Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩⟩
            exact Submodule.mem_iSup_of_mem m (Submodule.subset_span ⟨⟨⟨i, hi⟩, rfl⟩, rfl⟩)
        | zero => exact Submodule.zero_mem _
        | add x y _ _ ihx ihy => exact (⨆ m : M_vals, A_grp m).add_mem (ihx Submodule.mem_top) (ihy Submodule.mem_top)
        | smul r x _ ihx => exact (⨆ m : M_vals, A_grp m).smul_mem r (ihx Submodule.mem_top)
      have hmap : (⨆ m : M_vals, A_sub m).map U_F.subtype = ⨆ m : M_vals, A_grp m := by
        rw [map_iSup_eq_cr8]
        exact iSup_congr fun m => map_comap_subtype_eq_cr8 (hAg_le_UF m)
      rw [← hmap] at h1
      obtain ⟨⟨M', hM'⟩, hmem, hEq⟩ := h1
      have : (⟨M, hM⟩ : U_F) = ⟨M', hM'⟩ := Subtype.ext hEq.symm
      rwa [this]
    obtain ⟨PA, hPA_mem, hPA_sum, hPA_self, hPA_orth⟩ :=
      exists_direct_sum_projections_cr8 A_sub hAsub_sup
        (by simp_rw [hAsub_dim]; rw [hAg_sum6, hU_Ipos_span])
    -- Key eq. (7): NO `A_grp m` contains `F ⊗ K(dirs h)` (since `PA m (v ⊗ dirs h)` is proportional to `γ_m(v) • L_m(dirs h)`)!
    have hAg_no_full (m : M_vals) : ¬ (∀ v ∈ F, vecMulVec v (dirs h) ∈ A_grp m) := by
      intro hall
      -- For every `v ∈ F`, `vecMulVec v (dirs h) = (vecMulVec v s) * (vecMulVec z_s (dirs h))`!
      have hPA_formula (v : F) :
          ∃ c_v : K, vecMulVec v.1 (dirs h) = c_v •
              (∑ i : {i : I_pos // μ i = m.1},
                (trace (alg.V i.1.1 * vecMulVec z_s (dirs h)) *
                  alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1) • alg.U i.1.1) := by
        -- Expand `v = a0 • v₀ + a1 • v₁`!
        have hv0_ne : v₀ ≠ 0 := by
          intro h0
          obtain ⟨i, hi⟩ := exists_mem_of_ncard_ne_zero_cr8 (A := I_pos) (by omega : I_pos.ncard ≠ 0)
          exact hv0_nz ⟨i, hi⟩ (by rw [h0]; simp [formI, show vecMulVec (0 : CR8Vec K) s = 0 from by ext r c; simp [vecMulVec]])
        have hli_v01 : LinearIndependent K ![v₀, v₁] := by
          rw [LinearIndependent.pair_iff]; intro a b hab
          by_cases hb : b = 0
          · rw [hb, zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.mp hab).resolve_right hv0_ne, hb⟩
          · exfalso; apply hv1_out
            have h1 : b • v₁ = (-a) • v₀ := (eq_neg_of_add_eq_zero_right hab).trans (neg_smul a v₀).symm
            refine Submodule.mem_span_singleton.mpr ⟨-(b⁻¹ * a), ?_⟩
            calc -(b⁻¹ * a) • v₀ = b⁻¹ • ((-a) • v₀) := by rw [smul_smul]; ring_nf
              _ = b⁻¹ • (b • v₁) := by rw [h1]
              _ = v₁ := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        have hsp_v01 : Submodule.span K ({v₀, v₁} : Set F) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hr : Set.range (![v₀, v₁] : Fin 2 → F) = {v₀, v₁} := by ext w; simp [eq_comm, or_comm]
          rw [← hr, finrank_span_eq_card hli_v01, Fintype.card_fin, hF]
        have hv_mem : v ∈ Submodule.span K ({v₀, v₁} : Set F) := by rw [hsp_v01]; exact Submodule.mem_top
        rw [Submodule.span_insert] at hv_mem
        obtain ⟨w0, hw0, w1, hw1, hveq⟩ := Submodule.mem_sup.mp hv_mem
        obtain ⟨a0, rfl⟩ := Submodule.mem_span_singleton.mp hw0
        obtain ⟨a1, rfl⟩ := Submodule.mem_span_singleton.mp hw1
        refine ⟨a0 + a1 * m.1, ?_⟩
        -- Apply `PA m` to `vecMulVec v.1 (dirs h) = (vecMulVec v.1 s) * (vecMulVec z_s (dirs h))`!
        have hrot := alg.rotate.exact_formula (vecMulVec z_s (dirs h)) (vecMulVec v.1 s)
        change vecMulVec v.1 s * vecMulVec z_s (dirs h) =
          ∑ i : I, (trace (alg.V i * vecMulVec z_s (dirs h)) *
            alg.toCoefficients.gamma (vecMulVec v.1 s) i) • alg.U i at hrot
        have hlhs : vecMulVec v.1 s * vecMulVec z_s (dirs h) = vecMulVec v.1 (dirs h) := by
          rw [vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, dotProduct_comm, hsz, one_smul]
        rw [hlhs] at hrot
        have hsum_pos : vecMulVec v.1 (dirs h) =
            ∑ i : I_pos, (trace (alg.V i.1 * vecMulVec z_s (dirs h)) *
              alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1 := by
          rw [hrot, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_pos)]
          have hz : ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ I_pos),
              (trace (alg.V i * vecMulVec z_s (dirs h)) * alg.toCoefficients.gamma (vecMulVec v.1 s) i) • alg.U i = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            by_cases hiG : i ∈ G
            · have hg0 : alg.toCoefficients.gamma (vecMulVec v.1 s) i = 0 := by
                by_contra hne; exact hi' ⟨hiG, v.1, v.2, hne⟩
              simp [hg0]
            · simp [(Coefficients.mem_supportedTests _ _ _).mp (hT_cr v.1 v.2) i hiG]
          rw [hz, add_zero]
          symm
          refine Finset.sum_bij (fun (i : I_pos) _ => i.1)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hUF_eq : (⟨vecMulVec v.1 (dirs h), hAg_le_UF m (hall v.1 v.2)⟩ : U_F) =
            ∑ i : I_pos, (trace (alg.V i.1 * vecMulVec z_s (dirs h)) *
              alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) •
              (⟨alg.U i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : U_F) := by
          apply Subtype.ext; simpa [Submodule.coe_sum] using hsum_pos
        have h1 := congrArg (fun x : U_F => (PA m x : CR8Mat K)) hUF_eq
        rw [hPA_self m _ (hall v.1 v.2)] at h1
        simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
        rw [h1]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I_pos => μ i = m.1)]
        have hother : ∑ i ∈ Finset.univ.filter (fun i : I_pos => ¬ μ i = m.1),
            (trace (alg.V i.1 * vecMulVec z_s (dirs h)) *
              alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) •
              (PA m ⟨alg.U i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : CR8Mat K) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have hne : μ i ≠ m.1 := (Finset.mem_filter.mp hi).2
          let mi : M_vals := ⟨μ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          have hmem : (⟨alg.U i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : U_F) ∈ A_sub mi :=
            Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩
          have hmne : m ≠ mi := fun heq => hne (congrArg Subtype.val heq).symm
          rw [hPA_orth m mi hmne _ hmem]; simp
        rw [hother, add_zero, Finset.smul_sum]
        have hattach : (∑ i ∈ Finset.univ.filter (fun i : I_pos => μ i = m.1),
            (trace (alg.V i.1 * vecMulVec z_s (dirs h)) *
              alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) •
              (PA m ⟨alg.U i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : CR8Mat K)) =
            ∑ i : {i : I_pos // μ i = m.1},
              (trace (alg.V i.1.1 * vecMulVec z_s (dirs h)) *
                alg.toCoefficients.gamma (vecMulVec v.1 s) i.1.1) • alg.U i.1.1 := by
          symm
          refine Finset.sum_bij (fun (i : {i : I_pos // μ i = m.1}) _ => i.1)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by
              have hmem : (⟨alg.U i.1.1, Submodule.subset_span ⟨i.1.1, i.1.2, rfl⟩⟩ : U_F) ∈ A_sub m :=
                Submodule.subset_span ⟨i, rfl⟩
              rw [hPA_self m _ hmem])
        rw [hattach]
        refine Finset.sum_congr rfl fun i _ => ?_
        -- Compute `γ(v ⊗ s) i = (a0 + a1 * m.1) * γ(v₀ ⊗ s) i`!
        have hgam_eq : alg.toCoefficients.gamma (vecMulVec v.1 s) i.1.1 =
            (a0 + a1 * m.1) * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1 := by
          have hv_val : v.1 = a0 • v₀.1 + a1 • v₁.1 := by
            have := congrArg Subtype.val hveq.symm; simpa using this
          rw [hv_val, add_vecMulVec, smul_vecMulVec_cr8, smul_vecMulVec_cr8, map_add, map_smul, map_smul,
            Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          have hμi : alg.toCoefficients.gamma (vecMulVec v₁.1 s) i.1.1 =
              m.1 * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1 := by
            have hm1 : μ i.1 = m.1 := i.2
            have hdot := hρ_dot i.1 v₁
            change μ i.1 = _ at hdot
            rw [hm1] at hdot
            have hnz : alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1 ≠ 0 := hv0_nz i.1
            calc alg.toCoefficients.gamma (vecMulVec v₁.1 s) i.1.1
                = ((alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1)⁻¹ *
                    alg.toCoefficients.gamma (vecMulVec v₁.1 s) i.1.1) *
                    alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1 := by
                  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
              _ = m.1 * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1 := by rw [← hdot]
          rw [hμi]; ring
        rw [hgam_eq, smul_smul]; congr 1; ring
      -- Thus `{vecMulVec v (dirs h) | v ∈ F}` (dim 2!) lies inside a 1D span, contradiction!
      let L0 : CR8Mat K := ∑ i : {i : I_pos // μ i = m.1},
        (trace (alg.V i.1.1 * vecMulVec z_s (dirs h)) *
          alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1.1) • alg.U i.1.1
      let φF : F →ₗ[K] CR8Mat K := {
        toFun := fun v => vecMulVec v.1 (dirs h)
        map_add' := fun u w => add_vecMulVec u.1 w.1 (dirs h)
        map_smul' := fun c u => smul_vecMulVec_cr8 c u.1 (dirs h) }
      have hφ_inj : Function.Injective φF := by
        intro u w h'; apply Subtype.ext
        obtain ⟨k, hk⟩ : ∃ k, dirs h k ≠ 0 := by simpa [funext_iff] using hdh_ne
        ext r; exact mul_right_cancel₀ hk (congrFun (congrFun h' r) k)
      have hle1 : φF.range ≤ Submodule.span K {L0} := by
        rintro _ ⟨v, rfl⟩
        obtain ⟨c_v, hc_v⟩ := hPA_formula v
        exact Submodule.mem_span_singleton.mpr ⟨c_v, hc_v.symm⟩
      have hdim2 : finrank K φF.range = 2 := by rw [LinearMap.finrank_range_of_inj hφ_inj, hF]
      have hdim1 : finrank K (Submodule.span K {L0}) ≤ 1 := by
        by_cases hL0 : L0 = 0
        · rw [hL0]
          have hsp0 : Submodule.span K ({(0 : CR8Mat K)} : Set (CR8Mat K)) = ⊥ := by simp
          rw [hsp0, finrank_bot]; omega
        · rw [finrank_span_singleton hL0]
      have := Submodule.finrank_mono hle1; omega
    -- Now combine `hEq8_t`, `hEq8_o`, `E = (⊕_m E_grp m) ⊕ (⊕_{i ∈ I_zero} K e_vec i)`, and `hAg_no_full`!
    -- Specifically, write EVERY `e_vec i` (`i ∈ I_pos`) in its `E_grp m` and EVERY `e_vec i` (`i ∈ I_zero`) in `K e_vec i`:
    -- We have `E = (⨆ m : M_vals, E_grp m) ⊔ (⨆ i : I_zero, span {e_vec i})` with `∑ finrank = 2`!
    -- Check `E_grp m` dimension: `finrank (E_grp m) ≤ finrank (KA_m m)`!
    have hEgrp_le_KA (m : M_vals) : finrank K (E_grp m) ≤ finrank K (KA_m m) := by
      -- Duality via `evE0 : (E_pos →ₗ[K] K) ≃ₗ[K] A_pos.ker`:
      -- Actually restrict to `E` using direct sum `E = E_pos ⊔ E_zero`? Simpler:
      -- for each `ψ : E_grp m →ₗ[K] K`, extend `ψ` to `CR8Mat K` vanishing on `B_s` and on `E_grp k (k ≠ m)`?
      -- Even simpler: `ev_m : (E_pos →ₗ[K] K) →ₗ[K] A_pos.ker` is an ISOMORPHISM, and `E_grp m` maps to `KA_m m`
      -- ONLY via the dual! Wait: `q ∈ KA_m m` means `q i = 0` for `μ i ≠ m.1`, which means the corresponding
      -- functional `ψ ∈ E_pos^*` vanishes on `E_grp k` for all `k ≠ m`!
      -- Therefore `(⨆ k ≠ m, E_grp k)ᗮ = (E_pos / ⨆ k ≠ m, E_grp k)^* ≅ KA_m m`, giving directly:
      -- `E_pos = ⊕_m E_grp m` with `finrank (E_grp m) = finrank (KA_m m)`!!
      -- Let's prove `finrank (E_pos) - finrank (⨆ k ≠ m, E_grp k) = finrank (KA_m m)` directly!
      let S_notm : Submodule K E_pos :=
        Submodule.span K (Set.range fun i : {i : I_pos // μ i ≠ m.1} =>
          (⟨e_vec i.1.1, Submodule.subset_span ⟨i.1.1, i.1.2, rfl⟩⟩ : E_pos))
      -- `ψ : E_pos →ₗ[K] K` vanishes on `S_notm` iff `evE' ψ ∈ KA_m m`!
      let Wc0 := Classical.choose (Submodule.exists_isCompl E_pos)
      let hWc0 := Classical.choose_spec (Submodule.exists_isCompl E_pos)
      let projE0 : CR8Mat K →ₗ[K] E_pos := Submodule.projectionOnto E_pos Wc0 hWc0
      let evE0 : (E_pos →ₗ[K] K) →ₗ[K] A_pos.ker := {
        toFun := fun ψ =>
          let ψ_ext : CR8Mat K →ₗ[K] K := (ψ.comp projE0).comp pr₀
          ⟨fun i => ψ_ext (e_vec i.1), by
            change (∑ i : I_pos, (ψ_ext (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1) = 0
            exact hE_orth_Apos ψ_ext (fun b hb => by simp [ψ_ext, hpr₀_Bs b hb]) v₀⟩
        map_add' := fun ψ1 ψ2 => by ext i; simp [LinearMap.comp_apply]
        map_smul' := fun r ψ => by ext i; simp [LinearMap.comp_apply] }
      have hevE0_apply (ψ : E_pos →ₗ[K] K) (i : I_pos) :
          (evE0 ψ).1 i = ψ ⟨e_vec i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ := by
        dsimp only [evE0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
        have hproj : projE0 (e_vec i.1) = ⟨e_vec i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ :=
          Submodule.projectionOnto_apply_left hWc0 ⟨e_vec i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
        change ψ (projE0 (pr₀ (e_vec i.1))) = _
        rw [hpr₀_id _ (hpr₀_B0 _), hproj]
      have hinj0 : Function.Injective evE0 := by
        intro ψ1 ψ2 h'; ext ⟨M, hM⟩
        induction hM using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨i, hi, rfl⟩ := hy
            have := congrFun (congrArg Subtype.val h') ⟨i, hi⟩
            rwa [hevE0_apply, hevE0_apply] at this
        | zero => change ψ1 0 = ψ2 0; simp only [map_zero]
        | add x y hx hy ihx ihy =>
            have h1 : (⟨x + y, E_pos.add_mem hx hy⟩ : E_pos) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
            rw [h1, map_add, map_add, ihx, ihy]
        | smul r x hx ihx =>
            have h1 : (⟨r • x, E_pos.smul_mem r hx⟩ : E_pos) = r • ⟨x, hx⟩ := rfl
            rw [h1, map_smul, map_smul, ihx]
      -- The image of `S_notm`-annihilators under `evE0` lies in `KA_m m`, and `E_grp m` embeds into `E_pos ⧸ S_notm`!
      -- Wait: to bound `finrank (E_grp m) ≤ finrank (KA_m m)` we actually want `E_pos = ⊕_m E_grp m`!
      -- Look how easy that is: `evE0` is BIJECTIVE (`finrank E_pos = finrank A_pos.ker`)!
      have hsurj0 : Function.Surjective evE0 :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          rw [Module.finrank_linearMap, finrank_self, mul_one, hEpos_eq]; omega)).mp hinj0
      -- For any `ψ : (E_pos →ₗ[K] K)` with `ψ|_{E_grp m} = 0`, `evE0 ψ` vanishes on `{μ i = m.1}`!
      -- So `dim (E_grp m) = dim (E_pos)^* - dim (E_grp m)^⊥ ≤ dim (A_pos.ker) - dim (⨆ k ≠ m, KA_m k) = dim (KA_m m)`!
      let rest_m : (E_pos →ₗ[K] K) →ₗ[K] (E_grp m →ₗ[K] K) := {
        toFun := fun ψ => {
          toFun := fun x => ψ ⟨x.1, (Submodule.span_mono (by
            rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2, rfl⟩)) x.2⟩
          map_add' := fun x y => by exact map_add ψ ⟨x.1, _⟩ ⟨y.1, _⟩
          map_smul' := fun r x => by exact map_smul ψ r ⟨x.1, _⟩ }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      have hrest_ker : ∀ k : M_vals, k ≠ m → (KA_m k).map (LinearEquiv.ofBijective evE0 ⟨hinj0, hsurj0⟩).symm.toLinearMap ≤ rest_m.ker := by
        rintro k hkm _ ⟨q, hqK, rfl⟩
        rw [LinearMap.mem_ker]; ext ⟨x, hx⟩
        let e0 := LinearEquiv.ofBijective evE0 ⟨hinj0, hsurj0⟩
        have hmono : E_grp m ≤ E_pos := Submodule.span_mono (by
          rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2, rfl⟩)
        have hgen (y : CR8Mat K) (hy : y ∈ E_grp m) : e0.symm q ⟨y, hmono hy⟩ = 0 := by
          induction hy using Submodule.span_induction with
          | mem w hw =>
              obtain ⟨⟨i, hi⟩, rfl⟩ := hw
              have hval := hevE0_apply (e0.symm q) i
              have happ : evE0 (e0.symm q) = q := e0.apply_symm_apply q
              rw [happ] at hval
              rw [← hval]
              exact hqK i (by rw [hi]; exact fun heq => hkm (Subtype.ext heq.symm))
          | zero => change e0.symm q 0 = 0; simp only [map_zero]
          | add a b ha hb iha ihb =>
              change e0.symm q (⟨a, hmono ha⟩ + ⟨b, hmono hb⟩) = 0
              rw [map_add, iha, ihb, add_zero]
          | smul c a ha iha =>
              change e0.symm q (c • ⟨a, hmono ha⟩) = 0
              rw [map_smul, iha, smul_zero]
        exact hgen x hx
      -- Hence `finrank (rest_m.ker) ≥ ∑_{k ≠ m} finrank (KA_m k) = finrank A_pos.ker - finrank (KA_m m)`!
      let e0 := LinearEquiv.ofBijective evE0 ⟨hinj0, hsurj0⟩
      let S_ka_ne : Submodule K A_pos.ker := ⨆ k : {k : M_vals // k ≠ m}, KA_m k.1
      have hSka_le : S_ka_ne.map e0.symm.toLinearMap ≤ rest_m.ker := by
        rw [map_iSup_eq_cr8]; apply iSup_le; rintro ⟨k, hkm⟩; exact hrest_ker k hkm
      have hSka_dim : finrank K S_ka_ne = finrank K A_pos.ker - finrank K (KA_m m) := by
        have hsup_all : S_ka_ne ⊔ KA_m m = ⊤ := by
          rw [← hKAm_sup]; apply le_antisymm (le_top.trans (by rw [hKAm_sup]))
          apply iSup_le; intro k
          by_cases hk : k = m
          · rw [hk]; exact le_sup_right
          · exact (le_iSup (fun x : {k : M_vals // k ≠ m} => KA_m x.1) ⟨k, hk⟩).trans le_sup_left
        have hdisj : S_ka_ne ⊓ KA_m m = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro q ⟨hq1, hq2⟩
          have h1 : ∀ i : I_pos, μ i = m.1 → q.1 i = 0 := by
            have hle : S_ka_ne ≤ {
              carrier := {r : A_pos.ker | ∀ i : I_pos, μ i = m.1 → r.1 i = 0}
              zero_mem' := fun _ _ => rfl
              add_mem' := fun {a b} h1 h2 i hi => by simp [h1 i hi, h2 i hi]
              smul_mem' := fun c _ h1 i hi => by simp [h1 i hi] } := by
              apply iSup_le; rintro ⟨k, hkm⟩ r hr i hi
              exact hr i (by rw [hi]; exact fun heq => hkm (Subtype.ext heq.symm))
            exact hle hq1
          apply Subtype.ext; ext i
          by_cases hi : μ i = m.1
          · exact h1 i hi
          · exact hq2 i hi
        have hs := Submodule.finrank_sup_add_finrank_inf_eq S_ka_ne (KA_m m)
        rw [hsup_all, hdisj, finrank_top, finrank_bot, add_zero] at hs; omega
      -- And `rest_m` is surjective (every functional on `E_grp m` extends to `E_pos`)!
      have hrest_surj : Function.Surjective rest_m := by
        intro φ
        have hEm_le : E_grp m ≤ E_pos := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2, rfl⟩)
        let Em_sub : Submodule K E_pos := (E_grp m).comap E_pos.subtype
        obtain ⟨W', hW'⟩ := Submodule.exists_isCompl Em_sub
        let prEm : E_pos →ₗ[K] Em_sub := Submodule.projectionOnto Em_sub W' hW'
        let φ' : Em_sub →ₗ[K] K := {
          toFun := fun x => φ ⟨x.1.1, x.2⟩
          map_add' := fun x y => map_add φ ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
          map_smul' := fun r x => map_smul φ r ⟨x.1.1, x.2⟩ }
        refine ⟨φ'.comp prEm, ?_⟩
        ext ⟨x, hx⟩
        change φ' (prEm ⟨x, hEm_le hx⟩) = φ ⟨x, hx⟩
        have hmem : (⟨x, hEm_le hx⟩ : E_pos) ∈ Em_sub := hx
        have hproj : prEm ⟨x, hEm_le hx⟩ = ⟨⟨x, hEm_le hx⟩, hmem⟩ :=
          Submodule.projectionOnto_apply_left hW' ⟨⟨x, hEm_le hx⟩, hmem⟩
        rw [hproj]; rfl
      have hrn := rest_m.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hrest_surj, finrank_top, Module.finrank_linearMap,
        Module.finrank_linearMap, finrank_self, mul_one, mul_one] at hrn
      have hker_ge : finrank K S_ka_ne ≤ finrank K rest_m.ker := by
        have := Submodule.finrank_mono hSka_le
        rwa [LinearEquiv.finrank_map_eq] at this
      omega
    -- NOW FINISH §4 IN ONE SINGLE STROKE:
    -- Let `S_src` be the finite union of active sources in `E`: each `m : M_vals` with `E_grp m ≠ ⊥`
    -- (gives `W_m = A_grp m`), and each `i : I_zero` (gives `W_i = span {alg.U i.1}`)!
    -- Notice: EVERY `v ∈ F` gives `∑_{i ∈ G} (ct_G i * γ(v ⊗ f_t) i) • U_i = c • (v ⊗ dirs h)` (`hEq8_t`)
    -- AND `∑_{i ∈ G} (co_G i * γ(v ⊗ f_t) i) • U_i = 0` (`hEq8_o`)!
    -- Group `G` into the sources `m : M_vals` and `i : I_zero`!
    -- Case 4a: Some single `m : M_vals` has `finrank (E_grp m) = 2`!
    by_cases h1src : ∃ m : M_vals, finrank K (E_grp m) = 2
    · obtain ⟨m₀, hm0_dim⟩ := h1src
      -- Then `E_grp m₀ = E`, so `I_zero = ∅` AND `E_grp k = ⊥` for all `k ≠ m₀`!
      have hEm0_eq : E_grp m₀ = E := Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2.1, rfl⟩))
        (by rw [hm0_dim, hE_eq2])
      have hEpos_dim2 : finrank K E_pos = 2 := by
        have hle := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hIpos_sub) : E_pos ≤ E)
        have hge := Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2, rfl⟩) : E_grp m₀ ≤ E_pos)
        exact le_antisymm (by rwa [hE_eq2] at hle) (by rwa [hm0_dim] at hge)
      have hIz_empty : I_zero = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
      have hEm_bot (k : M_vals) (hk : k ≠ m₀) : E_grp k = ⊥ := by
        have hka_ge : 2 ≤ finrank K (KA_m m₀) := by rw [← hm0_dim]; exact hEgrp_le_KA m₀
        have hka_sum : finrank K (KA_m m₀) + finrank K (KA_m k) ≤ 2 := by
          have hpair : finrank K (KA_m m₀) + finrank K (KA_m k) =
              ∑ x ∈ ({m₀, k} : Finset M_vals), finrank K (KA_m x) := by
            rw [Finset.sum_pair hk.symm]
          have hle := Finset.sum_le_sum_of_subset (f := fun x : M_vals => finrank K (KA_m x))
            (Finset.subset_univ ({m₀, k} : Finset M_vals))
          rw [← hpair, hKAm_sum] at hle; omega
        have hlek := hEgrp_le_KA k
        exact Submodule.finrank_eq_zero.mp (by omega)
      -- Therefore EVERY `i ∈ G` with `ct_G i ≠ 0` has `i ∈ I_pos` and `μ i = m₀.1`, so `alg.U i ∈ A_grp m₀`!
      apply hAg_no_full m₀
      intro v hvF
      have hmem : (dirs h ⬝ᵥ y_t)⁻¹ • vecMulVec v (dirs h) ∈ A_grp m₀ := by
        rw [← hEq8_t v hvF]
        refine Submodule.sum_mem _ (fun i _ => ?_)
        have hi_pos : i.1 ∈ I_pos := by
          by_contra hnot
          have : i.1 ∈ I_zero := ⟨i.2, hnot⟩
          rw [hIz_empty] at this; exact this
        by_cases hμ : μ ⟨i.1, hi_pos⟩ = m₀.1
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨i.1, hi_pos⟩, hμ⟩, rfl⟩)
        · -- `e_vec i.1 ∈ E_grp k = ⊥`, so `e_vec i.1 = 0`, hence `ct_G i = 0`!
          let k : M_vals := ⟨μ ⟨i.1, hi_pos⟩, Finset.mem_image.mpr ⟨⟨i.1, hi_pos⟩, Finset.mem_univ _, rfl⟩⟩
          have hk_ne : k ≠ m₀ := fun heq => hμ (congrArg Subtype.val heq)
          have he0 : e_vec i.1 = 0 := by
            have hm : e_vec i.1 ∈ E_grp k := Submodule.subset_span ⟨⟨⟨i.1, hi_pos⟩, rfl⟩, rfl⟩
            rw [hEm_bot k hk_ne, Submodule.mem_bot] at hm; exact hm
          have hct0 : ct_G i = 0 := by
            have hrel := hctco_G i; rw [he0] at hrel
            exact (LinearIndependent.pair_iff.mp hli_et (ct_G i) (co_G i) hrel.symm).1
          simp [hct0]
      have := (A_grp m₀).smul_mem (dirs h ⬝ᵥ y_t) hmem
      rwa [smul_smul, mul_inv_cancel₀ hdh_yt, one_smul] at this
    · -- Case 4b: Every `m : M_vals` has `finrank (E_grp m) ≤ 1`!
      -- Then `E` is the direct sum of TWO 1D sources `(v₁, W₁)` and `(v₂, W₂)` where each `W_k` is either
      -- an `A_grp m` (cannot contain `F ⊗ K(dirs h)`) or a 1D line `span {alg.U i}` (dim ≤ 1, cannot contain 2D `F ⊗ K(dirs h)`)!
      -- Wait: every `i ∈ G` belongs to a unique source `b(i)`:
      --   if `i ∈ I_pos` and `E_grp (m i) ≠ ⊥`: `e_vec i = α_i • v_{source}`;
      --   if `i ∈ I_zero`: `e_vec i = 1 • e_vec i`.
      -- Since `∑ finrank (E_grp m) + I_zero.ncard = 2` and every summand is `≤ 1`, there are EXACTLY TWO
      -- 1D sources `S1, S2` (`e_vec i = 0` outside `S1 ∪ S2`), with `E = K u₁ ⊕ K u₂`,
      -- `u₁ = λ₁ • (y_t ⊗ f_t) + ν₁ • (y_o ⊗ f_o)`, `u₂ = λ₂ • (y_t ⊗ f_t) + ν₂ • (y_o ⊗ f_o)`!
      -- For `i ∈ S1`: `ct_G i = α_i * λ₁, co_G i = α_i * ν₁`; for `i ∈ S2`: `ct_G i = β_i * λ₂, co_G i = β_i * ν₂`!
      -- Let `M₁(v) := ∑_{i ∈ S1} (α_i * γ(v ⊗ f_t) i) • U_i ∈ W₁`, `M₂(v) := ∑_{i ∈ S2} (β_i * γ(v ⊗ f_t) i) • U_i ∈ W₂`!
      -- Notice `hEq8_t` gives `λ₁ • M₁(v) + λ₂ • M₂(v) = (dirs h ⬝ᵥ y_t)⁻¹ • (v ⊗ dirs h)`,
      -- and `hEq8_o` gives `ν₁ • M₁(v) + ν₂ • M₂(v) = 0`!
      -- Multiply the first by `ν₂` and subtract `λ₂` times the second:
      -- `(λ₁ * ν₂ - λ₂ * ν₁) • M₁(v) = ν₂ * (dirs h ⬝ᵥ y_t)⁻¹ • (v ⊗ dirs h)`!!
      -- Since `u₁, u₂` are linearly independent, `Δ := λ₁ * ν₂ - λ₂ * ν₁ ≠ 0`!
      -- So if `ν₂ ≠ 0`, `v ⊗ dirs h ∈ W₁` for ALL `v ∈ F` (IMPOSSIBLE!);
      -- and if `ν₁ ≠ 0`, similarly `v ⊗ dirs h ∈ W₂` for ALL `v ∈ F` (IMPOSSIBLE!);
      -- hence `ν₁ = 0` AND `ν₂ = 0`, contradicting `Δ = λ₁ * ν₂ - λ₂ * ν₁ ≠ 0`!!
      -- OMG!! THAT DOESN'T EVEN NEED `W₁ ⊓ W₂ = ⊥`!! IT'S A 5-LINE CRAMER ELIMINATION!!
      -- Let's verify: we ONLY need `∃ (S1 S2 : Set G) (u1 u2 : CR8Mat K) (W1 W2 : Submodule K (CR8Mat K))`
      -- such that:
      --   1. `LinearIndependent K ![u1, u2]` with `u1, u2 ∈ E`,
      --   2. `∀ i : G, (e_vec i.1 = 0) ∨ (i ∈ S1 ∧ e_vec i.1 ∈ span {u1} ∧ alg.U i.1 ∈ W1) ∨ (i ∈ S2 ∧ e_vec i.1 ∈ span {u2} ∧ alg.U i.1 ∈ W2)`,
      --   3. `¬ (∀ v ∈ F, vecMulVec v (dirs h) ∈ W1)` and `¬ (∀ v ∈ F, vecMulVec v (dirs h) ∈ W2)`!
      have hex_two_sources :
          ∃ (u1 u2 : CR8Mat K) (W1 W2 : Submodule K (CR8Mat K)),
            u1 ∈ E ∧ u2 ∈ E ∧ LinearIndependent K ![u1, u2] ∧
            (¬ ∀ v ∈ F, vecMulVec v (dirs h) ∈ W1) ∧
            (¬ ∀ v ∈ F, vecMulVec v (dirs h) ∈ W2) ∧
            (∀ i : G, ∃ (a1 a2 : K), e_vec i.1 = a1 • u1 + a2 • u2 ∧
              (a1 ≠ 0 → alg.U i.1 ∈ W1) ∧ (a2 ≠ 0 → alg.U i.1 ∈ W2)) := by
        -- Case split on `I_zero.ncard ∈ {0, 1, 2}`!
        have hIz_le2 : I_zero.ncard ≤ 2 := by omega
        have hW_line_no_full (M0 : CR8Mat K) : ¬ ∀ v ∈ F, vecMulVec v (dirs h) ∈ Submodule.span K {M0} := by
          intro hall
          let φF : F →ₗ[K] CR8Mat K := {
            toFun := fun v => vecMulVec v.1 (dirs h)
            map_add' := fun u w => add_vecMulVec u.1 w.1 (dirs h)
            map_smul' := fun c u => smul_vecMulVec_cr8 c u.1 (dirs h) }
          have hφ_inj : Function.Injective φF := by
            intro u w h'; apply Subtype.ext
            obtain ⟨k, hk⟩ : ∃ k, dirs h k ≠ 0 := by simpa [funext_iff] using hdh_ne
            ext r; exact mul_right_cancel₀ hk (congrFun (congrFun h' r) k)
          have hle : φF.range ≤ Submodule.span K {M0} := by rintro _ ⟨v, rfl⟩; exact hall v.1 v.2
          have hm := Submodule.finrank_mono hle
          rw [LinearMap.finrank_range_of_inj hφ_inj, hF] at hm
          by_cases hM0 : M0 = 0
          · subst hM0
            have hsp0 : Submodule.span K ({(0 : CR8Mat K)} : Set (CR8Mat K)) = ⊥ := by simp
            rw [hsp0, finrank_bot] at hm; omega
          · rw [finrank_span_singleton hM0] at hm; omega
        have hEm_le1 (m : M_vals) : finrank K (E_grp m) ≤ 1 := by
          have hle : finrank K (E_grp m) ≤ 2 :=
            (Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2.1, rfl⟩) : E_grp m ≤ E)).trans (le_of_eq hE_eq2)
          have hne2 : finrank K (E_grp m) ≠ 2 := fun h2 => h1src ⟨m, h2⟩
          omega
        by_cases hIz2 : I_zero.ncard = 2
        · -- `E_pos = ⊥`, `I_zero = {i1, i2}`!
          obtain ⟨i1, i2, hi12, hIz_eq2⟩ := ncard_eq_two_cr8 hIz2
          have hi1G : i1 ∈ G := (by rw [hIz_eq2]; simp : i1 ∈ I_zero).1
          have hi2G : i2 ∈ G := (by rw [hIz_eq2]; simp : i2 ∈ I_zero).1
          have hEpos0 : E_pos = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          have hli_u12 : LinearIndependent K ![e_vec i1, e_vec i2] := by
            have hsp : Submodule.span K (Set.range ![e_vec i1, e_vec i2]) = E := by
              rw [hE_split, hEpos0, bot_sup_eq, hIz_eq2]
              congr 1; ext M; simp [Set.image_pair, eq_comm, or_comm]
            have hr : (Fintype.linearCombination K ![e_vec i1, e_vec i2]).range = E := by
              rw [Fintype.range_linearCombination, hsp]
            have hrn := (Fintype.linearCombination K ![e_vec i1, e_vec i2]).finrank_range_add_finrank_ker
            rw [hr, hE_eq2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
            have hker : (Fintype.linearCombination K ![e_vec i1, e_vec i2]).ker = ⊥ :=
              Submodule.finrank_eq_zero.mp (by omega)
            rw [Fintype.linearIndependent_iff]; intro f hf k
            have hm : f ∈ (Fintype.linearCombination K ![e_vec i1, e_vec i2]).ker := hf
            rw [hker] at hm; exact congrFun hm k
          refine ⟨e_vec i1, e_vec i2, Submodule.span K {alg.U i1}, Submodule.span K {alg.U i2},
            Submodule.subset_span ⟨i1, hi1G, rfl⟩, Submodule.subset_span ⟨i2, hi2G, rfl⟩,
            hli_u12, hW_line_no_full _, hW_line_no_full _, fun i => ?_⟩
          by_cases hip : i.1 ∈ I_pos
          · have hm_bot : e_vec i.1 ∈ (⊥ : Submodule K (CR8Mat K)) := by
              rw [← hEpos0]; exact Submodule.subset_span ⟨i.1, hip, rfl⟩
            have he0 : e_vec i.1 = 0 := (Submodule.mem_bot K).mp hm_bot
            exact ⟨0, 0, by simp [he0], fun h0 => False.elim (h0 rfl), fun h0 => False.elim (h0 rfl)⟩
          · have hiz : i.1 ∈ I_zero := ⟨i.2, hip⟩
            rw [hIz_eq2] at hiz
            rcases hiz with rfl | rfl
            · exact ⟨1, 0, by simp, fun _ => Submodule.subset_span rfl, fun h0 => False.elim (h0 rfl)⟩
            · exact ⟨0, 1, by simp, fun h0 => False.elim (h0 rfl), fun _ => Submodule.subset_span rfl⟩
        · by_cases hIz1 : I_zero.ncard = 1
          · -- `finrank E_pos = 1`, `I_zero = {i2}`, and a unique `m1 : M_vals` has `finrank (KA_m m1) = 1`!
            obtain ⟨i2, hIz_eq1⟩ := Set.ncard_eq_one.mp hIz1
            have hi2G : i2 ∈ G := (by rw [hIz_eq1]; simp : i2 ∈ I_zero).1
            have hKA_sum1 : (∑ m : M_vals, finrank K (KA_m m)) = 1 := by omega
            obtain ⟨m1, hm1_pos⟩ : ∃ m1 : M_vals, 1 ≤ finrank K (KA_m m1) := by
              by_contra! hall
              have h0 : ∑ m : M_vals, finrank K (KA_m m) = 0 := Finset.sum_eq_zero (fun m _ => by have := hall m; omega)
              omega
            have hm1_eq1 : finrank K (KA_m m1) = 1 := by
              have hle := Finset.single_le_sum (f := fun m : M_vals => finrank K (KA_m m)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m1)
              omega
            have hmk_zero (k : M_vals) (hk : k ≠ m1) : finrank K (E_grp k) = 0 := by
              have hpair : finrank K (KA_m m1) + finrank K (KA_m k) ≤ 1 := by
                have h := Finset.sum_le_sum_of_subset (f := fun x : M_vals => finrank K (KA_m x)) (Finset.subset_univ ({m1, k} : Finset M_vals))
                rw [Finset.sum_pair hk.symm] at h; omega
              have := hEgrp_le_KA k; omega
            have hEm1_eq : E_grp m1 = E_pos := by
              apply le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2, rfl⟩))
              apply Submodule.span_le.mpr; rintro _ ⟨i, hi, rfl⟩
              by_cases hμ : μ ⟨i, hi⟩ = m1.1
              · exact Submodule.subset_span ⟨⟨⟨i, hi⟩, hμ⟩, rfl⟩
              · let k : M_vals := ⟨μ ⟨i, hi⟩, Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩⟩
                have hk : k ≠ m1 := fun heq => hμ (congrArg Subtype.val heq)
                have hbot : E_grp k = ⊥ := Submodule.finrank_eq_zero.mp (hmk_zero k hk)
                have hm_bot : e_vec i ∈ (⊥ : Submodule K (CR8Mat K)) := by
                  rw [← hbot]; exact Submodule.subset_span ⟨⟨⟨i, hi⟩, rfl⟩, rfl⟩
                have he0 : e_vec i = 0 := (Submodule.mem_bot K).mp hm_bot
                rw [he0]; exact Submodule.zero_mem _
            have hEpos_ne : E_pos ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hEpos_eq; omega
            obtain ⟨u1, hu1E, hu1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEpos_ne
            have hEpos_sp : E_pos = Submodule.span K {u1} := eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hu1E hu1_ne
            have he2_ne : e_vec i2 ≠ 0 := by
              intro h0
              have hsp0 : Submodule.span K (e_vec '' I_zero) = ⊥ := by rw [hIz_eq1, Set.image_singleton, h0]; simp
              rw [hsp0, finrank_bot] at hIz_eq; omega
            have hli_u12 : LinearIndependent K ![u1, e_vec i2] := by
              rw [LinearIndependent.pair_iff]; intro a b hab
              have hmem : a • u1 ∈ E_pos ⊓ Submodule.span K (e_vec '' I_zero) := by
                refine ⟨E_pos.smul_mem a hu1E, ?_⟩
                have h1 : a • u1 = (-b) • e_vec i2 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hab
                rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i2, by rw [hIz_eq1]; simp, rfl⟩)
              rw [hE_inf_bot, Submodule.mem_bot] at hmem
              have ha : a = 0 := (smul_eq_zero.mp hmem).resolve_right hu1_ne
              rw [ha, zero_smul, zero_add] at hab
              exact ⟨ha, (smul_eq_zero.mp hab).resolve_right he2_ne⟩
            refine ⟨u1, e_vec i2, A_grp m1, Submodule.span K {alg.U i2},
              Submodule.span_mono (Set.image_mono hIpos_sub) hu1E,
              Submodule.subset_span ⟨i2, hi2G, rfl⟩, hli_u12, hAg_no_full m1, hW_line_no_full _, fun i => ?_⟩
            by_cases hip : i.1 ∈ I_pos
            · by_cases hμ : μ ⟨i.1, hip⟩ = m1.1
              · obtain ⟨a1, ha1⟩ := Submodule.mem_span_singleton.mp
                  (by rw [← hEpos_sp]; exact Submodule.subset_span ⟨i.1, hip, rfl⟩)
                exact ⟨a1, 0, by simp [ha1], fun _ => Submodule.subset_span ⟨⟨⟨i.1, hip⟩, hμ⟩, rfl⟩, fun h0 => False.elim (h0 rfl)⟩
              · let k : M_vals := ⟨μ ⟨i.1, hip⟩, Finset.mem_image.mpr ⟨⟨i.1, hip⟩, Finset.mem_univ _, rfl⟩⟩
                have hbot : E_grp k = ⊥ := Submodule.finrank_eq_zero.mp (hmk_zero k (fun heq => hμ (congrArg Subtype.val heq)))
                have hm_bot : e_vec i.1 ∈ (⊥ : Submodule K (CR8Mat K)) := by
                  rw [← hbot]; exact Submodule.subset_span ⟨⟨⟨i.1, hip⟩, rfl⟩, rfl⟩
                have he0 : e_vec i.1 = 0 := (Submodule.mem_bot K).mp hm_bot
                exact ⟨0, 0, by simp [he0], fun h0 => False.elim (h0 rfl), fun h0 => False.elim (h0 rfl)⟩
            · have hiz : i.1 ∈ I_zero := ⟨i.2, hip⟩; rw [hIz_eq1] at hiz
              have hi_eq : i.1 = i2 := hiz
              exact ⟨0, 1, by simp [hi_eq], fun h0 => False.elim (h0 rfl), fun _ => by rw [hi_eq]; exact Submodule.subset_span rfl⟩
          · -- `I_zero.ncard = 0` (`I_pos = G`), `finrank E_pos = 2`, and `E_grp m` has dim `≤ 1` for every `m`!
            -- So there exist `m1 ≠ m2 : M_vals` with `finrank (E_grp m1) = 1`, `finrank (E_grp m2) = 1`,
            -- and `E_grp k = ⊥` for all `k ∉ {m1, m2}`!
            have hIz0 : I_zero = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
            have hEpos2 : finrank K E_pos = 2 := by omega
            have hKA_sum2 : (∑ m : M_vals, finrank K (KA_m m)) = 2 := by omega
            have hEm_sum_ge : 2 ≤ ∑ m : M_vals, finrank K (E_grp m) := by
              have hsup_Em : (⨆ m : M_vals, E_grp m) = E_pos := by
                apply le_antisymm (iSup_le (fun m => Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2, rfl⟩)))
                apply Submodule.span_le.mpr; rintro _ ⟨i, hi, rfl⟩
                let m : M_vals := ⟨μ ⟨i, hi⟩, Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩⟩
                exact Submodule.mem_iSup_of_mem m (Submodule.subset_span ⟨⟨⟨i, hi⟩, rfl⟩, rfl⟩)
              let σE : (∀ m : M_vals, E_grp m) →ₗ[K] E_pos := {
                toFun := fun x => ∑ m : M_vals, ⟨(x m).1, (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2, rfl⟩)) (x m).2⟩
                map_add' := fun x y => by apply Subtype.ext; simp [Finset.sum_add_distrib]
                map_smul' := fun r x => by apply Subtype.ext; simp [Finset.smul_sum] }
              have hsurjE : Function.Surjective σE := by
                rintro ⟨M, hM⟩
                have hle' : (⨆ m : M_vals, E_grp m) ≤ σE.range.map E_pos.subtype := by
                  apply iSup_le; intro m y hy
                  refine ⟨⟨y, by rw [← hsup_Em]; exact Submodule.mem_iSup_of_mem m hy⟩,
                    ⟨fun k => if hk : k = m then hk ▸ ⟨y, hy⟩ else 0, ?_⟩, rfl⟩
                  apply Subtype.ext
                  simp only [σE, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum]
                  rw [Finset.sum_eq_single m (fun k _ hk => by simp [hk]) (by simp)]; simp
                have hle : E_pos ≤ σE.range.map E_pos.subtype := fun x hx =>
                  hle' (hsup_Em.symm ▸ hx)
                obtain ⟨⟨M', hM'⟩, hmem', hEq⟩ := hle hM
                have hsubeq : (⟨M, hM⟩ : E_pos) = ⟨M', hM'⟩ := Subtype.ext hEq.symm
                rwa [hsubeq]
              have hge := LinearMap.finrank_le_finrank_of_surjective hsurjE
              rwa [Module.finrank_pi_fintype, hEpos2] at hge
            -- Every `m` has `finrank (E_grp m) ≤ finrank (KA_m m)` and `∑ finrank (KA_m m) = 2`,
            -- so `finrank (E_grp m) = finrank (KA_m m)` for ALL `m`, and `finrank (E_grp m) ≤ 1` forces EXACTLY TWO `m1 ≠ m2` with dim 1!
            let S_em := Finset.univ.filter (fun m : M_vals => finrank K (E_grp m) = 1)
            have hSem_card2 : S_em.card = 2 := by
              have hsum_le2 : (∑ m : M_vals, finrank K (E_grp m)) ≤ 2 :=
                (Finset.sum_le_sum (fun m _ => hEgrp_le_KA m)).trans (le_of_eq hKA_sum2)
              have hsum_eq : (∑ m : M_vals, finrank K (E_grp m)) = S_em.card := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : M_vals => finrank K (E_grp m) = 1)]
                have hz : ∑ m ∈ Finset.univ.filter (fun m : M_vals => ¬ finrank K (E_grp m) = 1), finrank K (E_grp m) = 0 :=
                  Finset.sum_eq_zero (fun m hm => by have := hEm_le1 m; have := (Finset.mem_filter.mp hm).2; omega)
                rw [hz, add_zero]
                have h1 : ∑ m ∈ S_em, finrank K (E_grp m) = ∑ _m ∈ S_em, 1 :=
                  Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)
                rw [Finset.sum_const, smul_eq_mul, mul_one] at h1; exact h1
              omega
            obtain ⟨m1, m2, hm12, hSem_eq⟩ := Finset.card_eq_two.mp hSem_card2
            have hm1_dim : finrank K (E_grp m1) = 1 := (Finset.mem_filter.mp (by rw [hSem_eq]; simp : m1 ∈ S_em)).2
            have hm2_dim : finrank K (E_grp m2) = 1 := (Finset.mem_filter.mp (by rw [hSem_eq]; simp : m2 ∈ S_em)).2
            have hmk_bot (k : M_vals) (hk1 : k ≠ m1) (hk2 : k ≠ m2) : E_grp k = ⊥ := by
              have hnot : k ∉ S_em := by rw [hSem_eq]; simp [hk1, hk2]
              have hne1 : finrank K (E_grp k) ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)
              have hle1 := hEm_le1 k
              exact Submodule.finrank_eq_zero.mp (by omega)
            have hm1_ne : E_grp m1 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hm1_dim; omega
            have hm2_ne : E_grp m2 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hm2_dim; omega
            obtain ⟨u1, hu1, hu1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm1_ne
            obtain ⟨u2, hu2, hu2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm2_ne
            have hEm1_sp : E_grp m1 = Submodule.span K {u1} := eq_span_singleton_of_mem_of_finrank_eq_one hm1_dim hu1 hu1_ne
            have hEm2_sp : E_grp m2 = Submodule.span K {u2} := eq_span_singleton_of_mem_of_finrank_eq_one hm2_dim hu2 hu2_ne
            have hE_eq_12 : E_grp m1 ⊔ E_grp m2 = E := by
              apply le_antisymm (sup_le (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2.1, rfl⟩))
                (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1.1, i.1.2.1, rfl⟩)))
              apply Submodule.span_le.mpr; rintro _ ⟨i, hiG, rfl⟩
              have hip : i ∈ I_pos := by by_contra hnot; have : i ∈ I_zero := ⟨hiG, hnot⟩; rw [hIz0] at this; exact this
              by_cases h1 : μ ⟨i, hip⟩ = m1.1
              · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨⟨i, hip⟩, h1⟩, rfl⟩)
              · by_cases h2 : μ ⟨i, hip⟩ = m2.1
                · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨⟨i, hip⟩, h2⟩, rfl⟩)
                · let k : M_vals := ⟨μ ⟨i, hip⟩, Finset.mem_image.mpr ⟨⟨i, hip⟩, Finset.mem_univ _, rfl⟩⟩
                  have hbot := hmk_bot k (fun heq => h1 (congrArg Subtype.val heq)) (fun heq => h2 (congrArg Subtype.val heq))
                  have hm_bot : e_vec i ∈ (⊥ : Submodule K (CR8Mat K)) := by
                    rw [← hbot]; exact Submodule.subset_span ⟨⟨⟨i, hip⟩, rfl⟩, rfl⟩
                  have he0 : e_vec i = 0 := (Submodule.mem_bot K).mp hm_bot
                  rw [he0]; exact Submodule.zero_mem _
            have hinf12 : E_grp m1 ⊓ E_grp m2 = ⊥ := by
              have hs := Submodule.finrank_sup_add_finrank_inf_eq (E_grp m1) (E_grp m2)
              rw [hE_eq_12, hE_eq2, hm1_dim, hm2_dim] at hs
              exact Submodule.finrank_eq_zero.mp (by omega)
            have hli_u12 : LinearIndependent K ![u1, u2] := by
              rw [LinearIndependent.pair_iff]; intro a b hab
              have hm : a • u1 ∈ E_grp m1 ⊓ E_grp m2 := by
                refine ⟨(E_grp m1).smul_mem a hu1, ?_⟩
                have h1 : a • u1 = (-b) • u2 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hab
                rw [h1]; exact (E_grp m2).smul_mem _ hu2
              rw [hinf12, Submodule.mem_bot] at hm
              have ha : a = 0 := (smul_eq_zero.mp hm).resolve_right hu1_ne
              rw [ha, zero_smul, zero_add] at hab
              exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hu2_ne⟩
            refine ⟨u1, u2, A_grp m1, A_grp m2,
              by rw [← hE_eq_12]; exact Submodule.mem_sup_left hu1,
              by rw [← hE_eq_12]; exact Submodule.mem_sup_right hu2,
              hli_u12, hAg_no_full m1, hAg_no_full m2, fun i => ?_⟩
            have hip : i.1 ∈ I_pos := by by_contra hnot; have : i.1 ∈ I_zero := ⟨i.2, hnot⟩; rw [hIz0] at this; exact this
            by_cases h1 : μ ⟨i.1, hip⟩ = m1.1
            · obtain ⟨a1, ha1⟩ := Submodule.mem_span_singleton.mp
                (by rw [← hEm1_sp]; exact Submodule.subset_span ⟨⟨⟨i.1, hip⟩, h1⟩, rfl⟩)
              exact ⟨a1, 0, by simp [ha1], fun _ => Submodule.subset_span ⟨⟨⟨i.1, hip⟩, h1⟩, rfl⟩, fun h0 => False.elim (h0 rfl)⟩
            · by_cases h2 : μ ⟨i.1, hip⟩ = m2.1
              · obtain ⟨a2, ha2⟩ := Submodule.mem_span_singleton.mp
                  (by rw [← hEm2_sp]; exact Submodule.subset_span ⟨⟨⟨i.1, hip⟩, h2⟩, rfl⟩)
                exact ⟨0, a2, by simp [ha2], fun h0 => False.elim (h0 rfl), fun _ => Submodule.subset_span ⟨⟨⟨i.1, hip⟩, h2⟩, rfl⟩⟩
              · let k : M_vals := ⟨μ ⟨i.1, hip⟩, Finset.mem_image.mpr ⟨⟨i.1, hip⟩, Finset.mem_univ _, rfl⟩⟩
                have hbot := hmk_bot k (fun heq => h1 (congrArg Subtype.val heq)) (fun heq => h2 (congrArg Subtype.val heq))
                have hm_bot : e_vec i.1 ∈ (⊥ : Submodule K (CR8Mat K)) := by
                  rw [← hbot]; exact Submodule.subset_span ⟨⟨⟨i.1, hip⟩, rfl⟩, rfl⟩
                have he0 : e_vec i.1 = 0 := (Submodule.mem_bot K).mp hm_bot
                exact ⟨0, 0, by simp [he0], fun h0 => False.elim (h0 rfl), fun h0 => False.elim (h0 rfl)⟩
      -- Apply the 5-line Cramer elimination to `hex_two_sources`!
      obtain ⟨u1, u2, W1, W2, hu1E, hu2E, hli_u12, hW1_no, hW2_no, hsrc_i⟩ := hex_two_sources
      choose a1_G a2_G ha_spec using hsrc_i
      -- Express `u1, u2` in basis `![y_t ⊗ f_t, y_o ⊗ f_o]`:
      rw [hE_span, Submodule.span_insert] at hu1E hu2E
      obtain ⟨p1, hp1, q1, hq1, hu1_eq⟩ := Submodule.mem_sup.mp hu1E
      obtain ⟨lam1, rfl⟩ := Submodule.mem_span_singleton.mp hp1
      obtain ⟨nu1, rfl⟩ := Submodule.mem_span_singleton.mp hq1
      obtain ⟨p2, hp2, q2, hq2, hu2_eq⟩ := Submodule.mem_sup.mp hu2E
      obtain ⟨lam2, rfl⟩ := Submodule.mem_span_singleton.mp hp2
      obtain ⟨nu2, rfl⟩ := Submodule.mem_span_singleton.mp hq2
      have hdet_ne : lam1 * nu2 - lam2 * nu1 ≠ 0 := by
        intro h0
        by_cases hnu1 : nu1 = 0
        · by_cases hlam1 : lam1 = 0
          · exact hli_u12.ne_zero 0 (by simpa [← hu1_eq, hlam1, hnu1])
          · have hnu2 : nu2 = 0 := by
              rw [hnu1, mul_zero, sub_zero] at h0; exact (mul_eq_zero.mp h0).resolve_left hlam1
            have hrel : lam2 • u1 + (-lam1) • u2 = 0 := by
              rw [← hu1_eq, ← hu2_eq, hnu1, hnu2]; simp [smul_smul]; ring_nf; abel
            exact hlam1 (neg_eq_zero.mp (LinearIndependent.pair_iff.mp hli_u12 lam2 (-lam1) hrel).2)
        · have hrel : nu2 • u1 + (-nu1) • u2 = 0 := by
            rw [← hu1_eq, ← hu2_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            have h1 : (nu2 * lam1 + (-nu1) * lam2) = 0 := by linear_combination h0
            have h2 : (nu2 * nu1 + (-nu1) * nu2) = 0 := by ring
            calc (nu2 * lam1) • vecMulVec y_t f_t + (nu2 * nu1) • vecMulVec y_o f_o +
                  (((-nu1) * lam2) • vecMulVec y_t f_t + ((-nu1) * nu2) • vecMulVec y_o f_o)
                = (nu2 * lam1 + (-nu1) * lam2) • vecMulVec y_t f_t +
                  (nu2 * nu1 + (-nu1) * nu2) • vecMulVec y_o f_o := by rw [add_smul, add_smul]; abel
              _ = 0 := by rw [h1, h2, zero_smul, zero_smul, add_zero]
          exact hnu1 (neg_eq_zero.mp (LinearIndependent.pair_iff.mp hli_u12 nu2 (-nu1) hrel).2)
      -- Compare `ct_G i, co_G i` with `a1_G i * lam1 + a2_G i * lam2`, `a1_G i * nu1 + a2_G i * nu2`!
      have hctco_eq (i : G) : ct_G i = a1_G i * lam1 + a2_G i * lam2 ∧ co_G i = a1_G i * nu1 + a2_G i * nu2 := by
        have h1 : ct_G i • vecMulVec y_t f_t + co_G i • vecMulVec y_o f_o =
            (a1_G i * lam1 + a2_G i * lam2) • vecMulVec y_t f_t +
            (a1_G i * nu1 + a2_G i * nu2) • vecMulVec y_o f_o := by
          rw [← hctco_G i, (ha_spec i).1, ← hu1_eq, ← hu2_eq, smul_add, smul_add,
            smul_smul, smul_smul, smul_smul, smul_smul, add_smul, add_smul]
          abel
        have hdiff : (ct_G i - (a1_G i * lam1 + a2_G i * lam2)) • vecMulVec y_t f_t +
            (co_G i - (a1_G i * nu1 + a2_G i * nu2)) • vecMulVec y_o f_o = 0 := by
          have hsub : (ct_G i • vecMulVec y_t f_t + co_G i • vecMulVec y_o f_o) -
              ((a1_G i * lam1 + a2_G i * lam2) • vecMulVec y_t f_t +
               (a1_G i * nu1 + a2_G i * nu2) • vecMulVec y_o f_o) = 0 := sub_eq_zero.mpr h1
          rw [sub_smul, sub_smul, ← hsub]; abel
        have hp := LinearIndependent.pair_iff.mp hli_et _ _ hdiff
        exact ⟨sub_eq_zero.mp hp.1, sub_eq_zero.mp hp.2⟩
      let M1 (v : CR8Vec K) : CR8Mat K := ∑ i : G, (a1_G i * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1
      let M2 (v : CR8Vec K) : CR8Mat K := ∑ i : G, (a2_G i * trace (alg.W i.1 * vecMulVec v f_t)) • alg.U i.1
      have hM1_W1 (v : CR8Vec K) : M1 v ∈ W1 := Submodule.sum_mem _ (fun i _ => by
        by_cases ha : a1_G i = 0
        · simp [ha]
        · exact W1.smul_mem _ ((ha_spec i).2.1 ha))
      have hM2_W2 (v : CR8Vec K) : M2 v ∈ W2 := Submodule.sum_mem _ (fun i _ => by
        by_cases ha : a2_G i = 0
        · simp [ha]
        · exact W2.smul_mem _ ((ha_spec i).2.2 ha))
      have hsys1 (v : CR8Vec K) (hvF : v ∈ F) :
          lam1 • M1 v + lam2 • M2 v = (dirs h ⬝ᵥ y_t)⁻¹ • vecMulVec v (dirs h) := by
        rw [← hEq8_t v hvF]; dsimp only [M1, M2]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hctco_eq i).1, smul_smul, smul_smul, ← add_smul]; congr 1; ring
      have hsys2 (v : CR8Vec K) (hvF : v ∈ F) : nu1 • M1 v + nu2 • M2 v = 0 := by
        rw [← hEq8_o v hvF]; dsimp only [M1, M2]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hctco_eq i).2, smul_smul, smul_smul, ← add_smul]; congr 1; ring
      by_cases hnu2 : nu2 = 0
      · have hnu1_ne : nu1 ≠ 0 := fun h1 => hdet_ne (by simp [h1, hnu2])
        apply hW2_no; intro v hvF
        have hM10 : M1 v = 0 := by
          have h2 := hsys2 v hvF; simp only [hnu2, zero_smul, add_zero] at h2
          exact (smul_eq_zero.mp h2).resolve_left hnu1_ne
        have h1 := hsys1 v hvF; rw [hM10, smul_zero, zero_add] at h1
        have hlam2_ne : lam2 ≠ 0 := fun h2 => hdet_ne (by simp [h2, hnu2])
        have hmem := W2.smul_mem ((dirs h ⬝ᵥ y_t) * lam2) (hM2_W2 v)
        rw [mul_smul, h1, smul_smul, mul_inv_cancel₀ hdh_yt, one_smul] at hmem
        exact hmem
      · apply hW1_no; intro v hvF
        have h1 := hsys1 v hvF
        have h2 : nu1 • M1 v + nu2 • M2 v = 0 := hsys2 v hvF
        have hcomb : (lam1 * nu2 - lam2 * nu1) • M1 v =
            (nu2 * (dirs h ⬝ᵥ y_t)⁻¹) • vecMulVec v (dirs h) := by
          have hA : nu2 • (lam1 • M1 v + lam2 • M2 v) - lam2 • (nu1 • M1 v + nu2 • M2 v) =
              nu2 • ((dirs h ⬝ᵥ y_t)⁻¹ • vecMulVec v (dirs h)) - lam2 • 0 := by rw [h1, h2]
          simp only [smul_add, smul_smul, smul_zero, sub_zero] at hA
          rw [← hA, sub_smul]
          have heq1 : (nu2 * lam1) • M1 v = (lam1 * nu2) • M1 v := by rw [mul_comm]
          have heq2 : (nu2 * lam2) • M2 v = (lam2 * nu2) • M2 v := by rw [mul_comm]
          rw [heq1, heq2]; abel
        have hmem := W1.smul_mem (((dirs h ⬝ᵥ y_t) * nu2⁻¹) * (lam1 * nu2 - lam2 * nu1)) (hM1_W1 v)
        rw [mul_smul, hcomb, smul_smul] at hmem
        have hunit : (dirs h ⬝ᵥ y_t) * nu2⁻¹ * (nu2 * (dirs h ⬝ᵥ y_t)⁻¹) = 1 := by
          field_simp [hdh_yt, hnu2]
        rwa [hunit, one_smul] at hmem
  -- Now apply `hno_dim3_outside_two_axis` to force ALL 4 active groups onto `{f₁, f₂}` (2 each) with `r_g = 2`!
  let S_f1 : Finset act := Finset.univ.filter (fun g : act => f_act g ∈ Submodule.span K {f₁})
  let S_f2 : Finset act := Finset.univ.filter (fun g : act => f_act g ∈ Submodule.span K {f₂})
  have hS12_disj : Disjoint S_f1 S_f2 := by
    rw [Finset.disjoint_left]; intro g hg1 hg2
    obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hg1).2
    obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hg2).2
    have hrel : c1 • f₁ + (-c2) • f₂ = 0 := by rw [neg_smul, hc1, hc2]; abel
    have hp := LinearIndependent.pair_iff.mp hli_f12 c1 (-c2) hrel
    exact (hact_spec g).2.2.1 (by rw [← hc1, hp.1, zero_smul])
  have hSf1_le2 : S_f1.card ≤ 2 := hat_most_two_same_f f₁ hf1_ne
  have hSf2_le2 : S_f2.card ≤ 2 := hat_most_two_same_f f₂ hf2_ne
  have hax_sub : act_ax ⊆ S_f1 ∪ S_f2 := by
    intro g hg
    rw [Finset.mem_union]
    by_cases h1 : f_act g ∈ Submodule.span K {f₁}
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h1⟩)
    · by_cases h2 : f_act g ∈ Submodule.span K {f₂}
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h2⟩)
      · have h0 := hell_axis_only (f_act g) h1 h2
        have h1' := (Finset.mem_filter.mp hg).2; omega
  have hS12_ge3 : 3 ≤ S_f1.card + S_f2.card := by
    have h := Finset.card_le_card hax_sub
    rw [Finset.card_union_of_disjoint hS12_disj] at h; omega
  have hSf1_eq2_and_Sf2_eq2 : S_f1.card = 2 ∧ S_f2.card = 2 := by
    by_contra hnot
    -- Otherwise one of `S_f1, S_f2` has card 2, the other has card 1, and there is a 4th active group `h_off ∉ S_f1 ∪ S_f2`
    -- with `ell (f_act h_off) = 0 ⇒ r (h_off) = 3`, contradicting `hno_dim3_outside_two_axis`!
    have hsum3 : S_f1.card + S_f2.card = 3 := by omega
    have hoff_card : (Finset.univ \ (S_f1 ∪ S_f2)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe, hact_card,
        Finset.card_union_of_disjoint hS12_disj, hsum3]
    obtain ⟨g_off, hg_off_eq⟩ := Finset.card_eq_one.mp hoff_card
    have hg_off_mem : g_off ∈ Finset.univ \ (S_f1 ∪ S_f2) := by rw [hg_off_eq]; simp
    have hg_off_not1 : g_off ∉ S_f1 := fun h1 => (Finset.mem_sdiff.mp hg_off_mem).2 (Finset.mem_union_left _ h1)
    have hg_off_not2 : g_off ∉ S_f2 := fun h2 => (Finset.mem_sdiff.mp hg_off_mem).2 (Finset.mem_union_right _ h2)
    have hg_off_ell0 : ell (f_act g_off) = 0 :=
      hell_axis_only (f_act g_off) (fun h1 => hg_off_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        (fun h2 => hg_off_not2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    have hroff3 : finrank K (B_g g_off.1) = 3 := by
      have hge := hr_ge_sub_ell g_off; have hle := hr_le3 g_off.1; omega
    by_cases h1eq2 : S_f1.card = 2
    · obtain ⟨g1, g2, hg12, hS1_eq⟩ := Finset.card_eq_two.mp h1eq2
      have hg1_in : g1 ∈ S_f1 := by rw [hS1_eq]; simp
      have hg2_in : g2 ∈ S_f1 := by rw [hS1_eq]; simp
      exact hno_dim3_outside_two_axis f₁ f₂ y₁ y₂ z₁ z₂ g1 g2 g_off.1
        hf1_ne hf2_ne hy1_ne hy2_ne hf1_zs hf2_zs
        hz1_pair.1 hz1_pair.2.1 hz1_pair.2.2 hz2_pair.1 hz2_pair.2.1 hz2_pair.2.2
        (by rw [hE_eq_e12, hy1_eq, hy2_eq]) (by rw [hy1_eq, hy2_eq]; exact hli_e12) hg12
        (Finset.mem_filter.mp hg1_in).2 (Finset.mem_filter.mp hg2_in).2
        (fun heq => hg_off_not1 (by rw [show g_off = g1 from Subtype.ext heq]; exact hg1_in))
        (fun heq => hg_off_not1 (by rw [show g_off = g2 from Subtype.ext heq]; exact hg2_in))
        hroff3
    · have h2eq2 : S_f2.card = 2 := by omega
      obtain ⟨g1, g2, hg12, hS2_eq⟩ := Finset.card_eq_two.mp h2eq2
      have hg1_in : g1 ∈ S_f2 := by rw [hS2_eq]; simp
      have hg2_in : g2 ∈ S_f2 := by rw [hS2_eq]; simp
      exact hno_dim3_outside_two_axis f₂ f₁ y₂ y₁ z₂ z₁ g1 g2 g_off.1
        hf2_ne hf1_ne hy2_ne hy1_ne hf2_zs hf1_zs
        hz2_pair.1 hz2_pair.2.2 hz2_pair.2.1 hz1_pair.1 hz1_pair.2.2 hz1_pair.2.1
        (by rw [hE_eq_e12, hy1_eq, hy2_eq, Set.pair_comm])
        (by rw [LinearIndependent.pair_iff]; intro a b hab; rw [hy1_eq, hy2_eq] at hab; have hp := LinearIndependent.pair_iff.mp hli_e12 b a (by rw [add_comm]; exact hab); exact ⟨hp.2, hp.1⟩)
        hg12 (Finset.mem_filter.mp hg1_in).2 (Finset.mem_filter.mp hg2_in).2
        (fun heq => hg_off_not2 (by rw [show g_off = g1 from Subtype.ext heq]; exact hg1_in))
        (fun heq => hg_off_not2 (by rw [show g_off = g2 from Subtype.ext heq]; exact hg2_in))
        hroff3
  obtain ⟨g11, g12, hg1_ne, hS1_eq⟩ := Finset.card_eq_two.mp hSf1_eq2_and_Sf2_eq2.1
  obtain ⟨g21, g22, hg2_ne, hS2_eq⟩ := Finset.card_eq_two.mp hSf1_eq2_and_Sf2_eq2.2
  have hg11_in : g11 ∈ S_f1 := by rw [hS1_eq]; simp
  have hg12_in : g12 ∈ S_f1 := by rw [hS1_eq]; simp
  have hg21_in : g21 ∈ S_f2 := by rw [hS2_eq]; simp
  have hg22_in : g22 ∈ S_f2 := by rw [hS2_eq]; simp
  -- Every group `h : G_idx` has `finrank (B_g h) ≤ 2`! (Because any `h` misses either `{g11, g12}` or `{g21, g22}`!)
  have hr_le2_all (h : G_idx) : finrank K (B_g h) ≤ 2 := by
    by_contra hgt
    have hr3 : finrank K (B_g h) = 3 := by have := hr_le3 h; omega
    by_cases h1 : h = g11.1 ∨ h = g12.1
    · -- Then `h ∉ {g21.1, g22.1}` (by `hS12_disj`), contradicting `hno_dim3_outside_two_axis` on axis 2!
      have hne21 : h ≠ g21.1 := by
        intro heq; rcases h1 with rfl | rfl
        · exact Finset.disjoint_left.mp hS12_disj hg11_in (by rwa [show g11 = g21 from Subtype.ext heq])
        · exact Finset.disjoint_left.mp hS12_disj hg12_in (by rwa [show g12 = g21 from Subtype.ext heq])
      have hne22 : h ≠ g22.1 := by
        intro heq; rcases h1 with rfl | rfl
        · exact Finset.disjoint_left.mp hS12_disj hg11_in (by rwa [show g11 = g22 from Subtype.ext heq])
        · exact Finset.disjoint_left.mp hS12_disj hg12_in (by rwa [show g12 = g22 from Subtype.ext heq])
      exact hno_dim3_outside_two_axis f₂ f₁ y₂ y₁ z₂ z₁ g21 g22 h
        hf2_ne hf1_ne hy2_ne hy1_ne hf2_zs hf1_zs
        hz2_pair.1 hz2_pair.2.2 hz2_pair.2.1 hz1_pair.1 hz1_pair.2.2 hz1_pair.2.1
        (by rw [hE_eq_e12, hy1_eq, hy2_eq, Set.pair_comm])
        (by rw [LinearIndependent.pair_iff]; intro a b hab; rw [hy1_eq, hy2_eq] at hab; have hp := LinearIndependent.pair_iff.mp hli_e12 b a (by rw [add_comm]; exact hab); exact ⟨hp.2, hp.1⟩)
        hg2_ne (Finset.mem_filter.mp hg21_in).2 (Finset.mem_filter.mp hg22_in).2 hne21 hne22 hr3
    · push_neg at h1
      exact hno_dim3_outside_two_axis f₁ f₂ y₁ y₂ z₁ z₂ g11 g12 h
        hf1_ne hf2_ne hy1_ne hy2_ne hf1_zs hf2_zs
        hz1_pair.1 hz1_pair.2.1 hz1_pair.2.2 hz2_pair.1 hz2_pair.2.1 hz2_pair.2.2
        (by rw [hE_eq_e12, hy1_eq, hy2_eq]) (by rw [hy1_eq, hy2_eq]; exact hli_e12) hg1_ne
        (Finset.mem_filter.mp hg11_in).2 (Finset.mem_filter.mp hg12_in).2 h1.1 h1.2 hr3
  -- §5: Four `(2, 1)` groups `{g11, g12, g21, g22}` (`r = 2` each, sum `8`) + ONE `(1, 0)` singleton `g0` (`r = 1`)!
  have hr_act_eq2 (g : act) : finrank K (B_g g.1) = 2 := by
    have hge := hr_ge_sub_ell g; have hel := hell_le1 g; have hle := hr_le2_all g.1; omega
  have hsum_nonact : (∑ g ∈ Finset.univ \ act, finrank K (B_g g)) = 1 := by
    have hsp := Finset.sum_sdiff (s₁ := act) (s₂ := Finset.univ) (f := fun g : G_idx => finrank K (B_g g)) (Finset.subset_univ _)
    have hact_sum : (∑ g ∈ act, finrank K (B_g g)) = 8 := by
      rw [← Finset.sum_coe_sort act (fun g => finrank K (B_g g))]
      have h2 : ∑ g : act, finrank K (B_g g.1) = ∑ _g : act, 2 := Finset.sum_congr rfl (fun g _ => hr_act_eq2 g)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hact_card, smul_eq_mul] at h2; exact h2
    rw [hBg_sum_dim, hact_sum] at hsp; omega
  have hnonact_pos (g : G_idx) : 1 ≤ finrank K (B_g g) := by
    -- Every `g : G_idx` is nonempty (`∃ j : J, grp j = g`), and `alg.V j ≠ 0` (at length 21)!
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp g.2
    have hVj_mem : alg.V j.1 ∈ B_g g := Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Subtype.ext hj⟩⟩, rfl⟩
    have hVj_ne : alg.V j.1 ≠ 0 := by
      intro h0
      let I' := {i : I // i ≠ j.1}
      let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I' := {
        U := fun i => alg.U i.1, V := fun i => alg.V i.1, W := fun i => alg.W i.1
        exact_formula := fun A B => by
          have hf := alg.exact_formula A B
          change B * A = ∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i at hf
          rw [hf, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j.1), h0, Matrix.zero_mul,
            trace_zero, mul_zero, zero_smul, zero_add]
          symm
          exact Finset.sum_bij (fun (i : I') _ => i.1)
            (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl) }
      have h21 := alg'.length_bound_twenty_one rfl rfl rfl
      have h20 : Fintype.card I' = 20 := by
        have hsp := Fintype.card_subtype_compl (fun i : I => i = j.1)
        have hu : Fintype.card {x : I // x = j.1} = 1 := Fintype.card_unique
        change Fintype.card I' = Fintype.card I - Fintype.card {x : I // x = j.1} at hsp
        rw [hl, hu] at hsp; exact hsp
      omega
    have hm := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hVj_mem)
    rwa [finrank_span_singleton hVj_ne] at hm
  have hnonact_card1 : (Finset.univ \ act).card = 1 := by
    have hle : (Finset.univ \ act).card ≤ 1 := by
      have h1 : (Finset.univ \ act).card = ∑ _g ∈ Finset.univ \ act, 1 := by simp
      have h2 : ∑ _g ∈ Finset.univ \ act, 1 ≤ ∑ g ∈ Finset.univ \ act, finrank K (B_g g) :=
        Finset.sum_le_sum (fun g _ => hnonact_pos g)
      omega
    have hpos : 0 < (Finset.univ \ act).card := by
      by_contra h0
      have hemp : Finset.univ \ act = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.sum_empty] at hsum_nonact; omega
    omega
  obtain ⟨g0, hg0_eq⟩ := Finset.card_eq_one.mp hnonact_card1
  have hg0_not_act : g0 ∉ act := (Finset.mem_sdiff.mp (by rw [hg0_eq]; simp : g0 ∈ Finset.univ \ act)).2
  have hr_g0_1 : finrank K (B_g g0) = 1 := by rw [hg0_eq, Finset.sum_singleton] at hsum_nonact; exact hsum_nonact
  -- Every `g : G_idx` is one of `g11.1, g12.1, g21.1, g22.1, g0`!
  have hGidx_cover (g : G_idx) : g = g11.1 ∨ g = g12.1 ∨ g = g21.1 ∨ g = g22.1 ∨ g = g0 := by
    by_cases hact : g ∈ act
    · have hun : S_f1 ∪ S_f2 = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hS12_disj, hSf1_eq2_and_Sf2_eq2.1, hSf1_eq2_and_Sf2_eq2.2,
          Fintype.card_coe, hact_card]
      have hm : (⟨g, hact⟩ : act) ∈ S_f1 ∪ S_f2 := hun ▸ Finset.mem_univ _
      rw [hS1_eq, hS2_eq] at hm
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with (h | h) | (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
    · have hm : g ∈ Finset.univ \ act := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hact⟩
      rw [hg0_eq, Finset.mem_singleton] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
  -- For `g ∈ {g21, g22}` (axis 2), `B_g g ≤ P ⊔ rowLineCR8 f₂`!
  -- Because `B_g g` (dim 2) maps into `(B_g g + P) / P` which contains 2D `(rowLineCR8 f₂ + P) / P`, hence EQUALITY!
  have hBg_le_axis (g : act) (f_ax : CR8Vec K) (hf_ax : f_ax ≠ 0) (hf_mem : f_act g ∈ Submodule.span K {f_ax}) :
      B_g g.1 ≤ P ⊔ rowLineCR8 f_ax := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf_mem
    have hc_ne : c ≠ 0 := fun h0 => (hact_spec g).2.2.1 (by rw [← hc, h0, zero_smul])
    have hRf_eq : rowLineCR8 (f_act g) = rowLineCR8 f_ax := by
      ext M; simp only [mem_rowLineCR8, ← hc, vecMulVec_smul_cr8]
      exact ⟨fun ⟨q, hq⟩ => ⟨c • q, by rw [smul_vecMulVec_cr8]; exact hq⟩,
             fun ⟨q, hq⟩ => ⟨c⁻¹ • q, by rw [smul_vecMulVec_cr8, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]; exact hq⟩⟩
    have hRf_le : rowLineCR8 (f_act g) ≤ P ⊔ B_g g.1 := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨p, hp⟩ := exists_dotProduct_eq_one (x_act g) (hact_spec g).2.1
      have hAC : vecMulVec q p * vecMulVec (x_act g) (f_act g) = vecMulVec q (f_act g) := by
        rw [vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, hp, one_smul]
      change vecMulVec q (f_act g) ∈ P ⊔ B_g g.1
      rw [← hAC]; exact hAC_mem_P_Bg g.1 _ (hact_spec g).2.2.2.2.1 (vecMulVec q p)
    have hdim_Rf : finrank K ((rowLineCR8 (f_act g)).map P.mkQ) = 2 := by
      have hRf_B0 : rowLineCR8 (f_act g) ≤ B₀ := by
        rintro _ ⟨q, rfl⟩; change vecMulVec q (f_act g) *ᵥ z_s = 0
        rw [vecMulVec_mulVec_cr8, (hact_spec g).2.2.2.1, zero_smul]
      have hker : (P.mkQ.domRestrict (rowLineCR8 (f_act g))).ker =
          (E ⊓ rowLineCR8 (f_act g)).comap (rowLineCR8 (f_act g)).subtype := by
        ext ⟨b, hb⟩; simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.coe_subtype, Submodule.mem_inf]
        exact ⟨fun hP => ⟨by rw [← hPE_inf]; exact ⟨hP, hRf_B0 hb⟩, hb⟩,
               fun ⟨hE, _⟩ => by rw [hP_eq]; exact Submodule.mem_sup_right hE⟩
      have hrn := (P.mkQ.domRestrict (rowLineCR8 (f_act g))).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict, hker, finrank_rowLineCR8 (hact_spec g).2.2.1] at hrn
      have hk : finrank K ((E ⊓ rowLineCR8 (f_act g)).comap (rowLineCR8 (f_act g)).subtype) = ell (f_act g) := by
        have hm := map_comap_subtype_eq_cr8 (inf_le_right : E ⊓ rowLineCR8 (f_act g) ≤ rowLineCR8 (f_act g))
        rw [← Submodule.finrank_map_subtype_eq (rowLineCR8 (f_act g)), hm]
      rw [hk] at hrn
      have hel1 : ell (f_act g) = 1 := by
        have hle := hell_le1 g; have hge := hr_ge_sub_ell g; have hr2 := hr_act_eq2 g; omega
      omega
    have hq_le : (rowLineCR8 (f_act g)).map P.mkQ ≤ (B_g g.1).map P.mkQ := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨p, hp, bg, hbg, rfl⟩ := Submodule.mem_sup.mp (hRf_le hb)
      exact ⟨bg, hbg, by have hp0 : P.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hp; rw [map_add, hp0, zero_add]⟩
    have hq_eq : (rowLineCR8 (f_act g)).map P.mkQ = (B_g g.1).map P.mkQ :=
      Submodule.eq_of_le_of_finrank_eq hq_le (by
        have h1 := Submodule.finrank_map_le P.mkQ (B_g g.1); rw [hr_act_eq2 g] at h1
        have h2 := Submodule.finrank_mono hq_le; rw [hdim_Rf] at h2; omega)
    intro b hb
    have hm : P.mkQ b ∈ (rowLineCR8 (f_act g)).map P.mkQ := by rw [hq_eq]; exact ⟨b, hb, rfl⟩
    obtain ⟨r, hr, hmk⟩ := hm
    have hsub : b - r ∈ P := (Submodule.Quotient.mk_eq_zero P).mp (by change P.mkQ (b - r) = 0; rw [map_sub, hmk, sub_self])
    rw [show b = (b - r) + r by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hsub) (Submodule.mem_sup_right (by rw [← hRf_eq]; exact hr))
  -- Now construct `H₁ = {vecMulVec u z₁ | u ∈ coordinateHyperplane y₁}` (`dim 2`)!
  let H₁ : Submodule K (CR8Mat K) := {
    carrier := {M | ∃ u ∈ coordinateHyperplane y₁, M = vecMulVec u z₁}
    zero_mem' := ⟨0, Submodule.zero_mem _, by ext r c; simp [vecMulVec_apply]⟩
    add_mem' := by rintro _ _ ⟨u1, hu1, rfl⟩ ⟨u2, hu2, rfl⟩; exact ⟨u1 + u2, Submodule.add_mem _ hu1 hu2, (add_vecMulVec u1 u2 z₁).symm⟩
    smul_mem' := by rintro c _ ⟨u, hu, rfl⟩; exact ⟨c • u, Submodule.smul_mem _ c hu, (smul_vecMulVec_cr8 c u z₁).symm⟩ }
  have hz1_ne : z₁ ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [h] using hz1_pair.2.1)
  -- Every `M ∈ H₁` kills `P` AND `rowLineCR8 f₂` (hence kills `B_g g21` and `B_g g22`), so `H₁ ≤ D_g g11 ⊔ D_g g12 ⊔ D_g g0`!
  have hH1_kill_P (M : CR8Mat K) (hM : M ∈ H₁) (b : CR8Mat K) (hb : b ∈ P) :
      trace (M.transpose * b) = 0 := by
    obtain ⟨u, hu, rfl⟩ := hM
    rw [hP_eq] at hb
    obtain ⟨bs, ⟨q, hq_eq⟩, e, heE, rfl⟩ := Submodule.mem_sup.mp hb
    have hbs : bs = vecMulVec q s := hq_eq.symm
    have ht1 : trace ((vecMulVec u z₁).transpose * vecMulVec q s) = 0 :=
      (trace_transpose_mul_vecMulVec_cr8 (vecMulVec u z₁) q s).trans (by
        rw [vecMulVec_mulVec_cr8, dotProduct_comm z₁, hz1_pair.1, zero_smul, dotProduct_zero])
    rw [hbs, Matrix.mul_add, trace_add, ht1, zero_add]
    rw [hE_eq_e12, Submodule.span_insert] at heE
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp heE
    obtain ⟨a1, rfl⟩ := Submodule.mem_span_singleton.mp hw1
    obtain ⟨a2, rfl⟩ := Submodule.mem_span_singleton.mp hw2
    have hu' : y₁ ⬝ᵥ u = 0 := hu
    rw [← hy1_eq, ← hy2_eq, Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul,
      trace_smul, trace_smul, trace_transpose_mul_vecMulVec_cr8, trace_transpose_mul_vecMulVec_cr8,
      vecMulVec_mulVec_cr8, vecMulVec_mulVec_cr8, dotProduct_comm z₁, hz1_pair.2.1, one_smul,
      hu', smul_zero,
      dotProduct_comm z₁, hz1_pair.2.2, zero_smul, dotProduct_zero, smul_zero, add_zero]
  have hH1_kill_axis2 (M : CR8Mat K) (hM : M ∈ H₁) (g : act) (hg : g = g21 ∨ g = g22)
      (b : CR8Mat K) (hb : b ∈ B_g g.1) : trace (M.transpose * b) = 0 := by
    have hle := hBg_le_axis g f₂ hf2_ne (by
      rcases hg with rfl | rfl
      · exact (Finset.mem_filter.mp hg21_in).2
      · exact (Finset.mem_filter.mp hg22_in).2)
    obtain ⟨p, hp, r, ⟨q, hq_eq⟩, rfl⟩ := Submodule.mem_sup.mp (hle hb)
    rw [Matrix.mul_add, trace_add, hH1_kill_P M hM p hp, zero_add]
    have hr_eq : r = vecMulVec q f₂ := hq_eq.symm
    obtain ⟨u, _, rfl⟩ := hM
    rw [hr_eq, trace_transpose_mul_vecMulVec_cr8, vecMulVec_mulVec_cr8, dotProduct_comm z₁, hz1_pair.2.2,
      zero_smul, dotProduct_zero]
  have hH1_split (M : CR8Mat K) (hM : M ∈ H₁) :
      M = Pd g11.1 M + Pd g12.1 M + Pd g0 M := by
    have hPd_zero_ax2 (g : act) (hg : g = g21 ∨ g = g22) : Pd g.1 M = 0 := by
      apply Matrix.ext_iff_trace_mul_right.mpr; intro b
      -- Wait: prove `Pd g.1 M = 0` via `trace ((Pd g.1 M)ᵀ * b) = 0` for all `b`!
      have h0 (X : CR8Mat K) : trace ((Pd g.1 M).transpose * X) = 0 := by
        rw [hPd_adj]; exact hH1_kill_axis2 M hM g hg (P_g g.1 X) (hPg_mem g.1 X)
      have hM0 : Pd g.1 M = 0 := by
        ext r c
        simpa only [trace_mul_single_one_cr8, Matrix.transpose_apply, Matrix.zero_apply] using
          h0 (Matrix.single r c 1)
      rw [hM0, Matrix.zero_mul, trace_zero]
    conv_lhs => rw [← hPd_sum M]
    have h11_ne_12 : g11.1 ≠ g12.1 := fun h => hg1_ne (Subtype.ext h)
    have h11_ne_0 : g11.1 ≠ g0 := fun h => hg0_not_act (h ▸ g11.2)
    have h12_ne_0 : g12.1 ≠ g0 := fun h => hg0_not_act (h ▸ g12.2)
    have hsub_all : Finset.univ = ({g11.1, g12.1, g0} : Finset G_idx) ∪ {g21.1, g22.1} := by
      ext g; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hGidx_cover g with rfl | rfl | rfl | rfl | rfl <;> simp
    have hdisj : Disjoint ({g11.1, g12.1, g0} : Finset G_idx) {g21.1, g22.1} := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg1 hg2
      rcases hg1 with rfl | rfl | rfl
      · rcases hg2 with h | h
        · exact Finset.disjoint_left.mp hS12_disj hg11_in (by rwa [show g11 = g21 from Subtype.ext h])
        · exact Finset.disjoint_left.mp hS12_disj hg11_in (by rwa [show g11 = g22 from Subtype.ext h])
      · rcases hg2 with h | h
        · exact Finset.disjoint_left.mp hS12_disj hg12_in (by rwa [show g12 = g21 from Subtype.ext h])
        · exact Finset.disjoint_left.mp hS12_disj hg12_in (by rwa [show g12 = g22 from Subtype.ext h])
      · rcases hg2 with h | h
        · exact hg0_not_act (h ▸ g21.2)
        · exact hg0_not_act (h ▸ g22.2)
    rw [hsub_all, Finset.sum_union hdisj]
    have h20 : ∑ g ∈ ({g21.1, g22.1} : Finset G_idx), Pd g M = 0 := by
      rw [Finset.sum_pair (fun h => hg2_ne (Subtype.ext h)),
        hPd_zero_ax2 g21 (Or.inl rfl), hPd_zero_ax2 g22 (Or.inr rfl), add_zero]
    rw [h20, add_zero, Finset.sum_insert (by simp [h11_ne_12, h11_ne_0]),
      Finset.sum_pair h12_ne_0, ← add_assoc]
  -- Projection of `H₁` onto `D_g g11` and `D_g g12` is SURJECTIVE (both have dim 2, and `H₁ → D_g g1a` is injective)!
  have hH1_proj_surj (g : act) (hg : g = g11 ∨ g = g12) :
      ∀ N ∈ D_g g.1, ∃ M ∈ H₁, Pd g.1 M = N := by
    have hH1_dim : finrank K H₁ = 2 := by
      let m : coordinateHyperplane y₁ →ₗ[K] H₁ := {
        toFun := fun u => ⟨vecMulVec u.1 z₁, u.1, u.2, rfl⟩
        map_add' := fun u1 u2 => Subtype.ext (add_vecMulVec u1.1 u2.1 z₁)
        map_smul' := fun c u => Subtype.ext (smul_vecMulVec_cr8 c u.1 z₁) }
      have hbij : Function.Bijective m :=
        ⟨fun u1 u2 h => by
          apply Subtype.ext
          obtain ⟨k, hk⟩ : ∃ k, z₁ k ≠ 0 := by simpa [funext_iff] using hz1_ne
          ext r; exact mul_right_cancel₀ hk (congrFun (congrFun (congrArg Subtype.val h) r) k),
         fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩
      have h1 := finrank_coordinateHyperplane_add_one y₁ hy1_ne; rw [Fintype.card_fin] at h1
      rw [← (LinearEquiv.ofBijective m hbij).finrank_eq]; omega
    let f : H₁ →ₗ[K] D_g g.1 := {
      toFun := fun M => ⟨Pd g.1 M.1, hPd_mem g.1 M.1⟩
      map_add' := fun M1 M2 => Subtype.ext (map_add (Pd g.1) M1.1 M2.1)
      map_smul' := fun c M => Subtype.ext (map_smul (Pd g.1) c M.1) }
    have hfinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro M hker
      have hPd0 : Pd g.1 M.1 = 0 := congrArg Subtype.val hker
      -- `M` kills `B_g g.1` AND `P`, hence kills `P ⊔ B_g g.1 ⊇ rowLineCR8 f₁`!
      have hkill_Rf1 (q : CR8Vec K) : trace (M.1.transpose * vecMulVec q f₁) = 0 := by
        have hfg_sp : f_act g ∈ Submodule.span K {f₁} := by
          rcases hg with rfl | rfl
          · exact (Finset.mem_filter.mp hg11_in).2
          · exact (Finset.mem_filter.mp hg12_in).2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfg_sp
        have hc_ne : c ≠ 0 := fun h0 => (hact_spec g).2.2.1 (by rw [← hc, h0, zero_smul])
        obtain ⟨p, hp⟩ := exists_dotProduct_eq_one (x_act g) (hact_spec g).2.1
        have hmem : vecMulVec (c • q) f₁ ∈ P ⊔ B_g g.1 := by
          have h1 : vecMulVec (c • q) f₁ = vecMulVec q p * vecMulVec (x_act g) (f_act g) := by
            rw [← hc, vecMulVec_mul_cr8, vecMul_vecMulVec_cr8, hp, one_smul,
              smul_vecMulVec_cr8, vecMulVec_smul_cr8]
          rw [h1]; exact hAC_mem_P_Bg g.1 _ (hact_spec g).2.2.2.2.1 (vecMulVec q p)
        have hmem1 : vecMulVec q f₁ ∈ P ⊔ B_g g.1 := by
          have := Submodule.smul_mem _ c⁻¹ hmem
          rwa [← smul_vecMulVec_cr8, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at this
        obtain ⟨p0, hp0, bg, hbg, heq⟩ := Submodule.mem_sup.mp hmem1
        rw [← heq, Matrix.mul_add, trace_add, hH1_kill_P M.1 M.2 p0 hp0, zero_add,
          ← hPg_self g.1 bg hbg, ← hPd_adj g.1 M.1 bg, hPd0, Matrix.transpose_zero, Matrix.zero_mul, trace_zero]
      obtain ⟨u, _, hu_eq⟩ := M.2
      have hu0 : u = 0 := by
        ext r
        have h1 := hkill_Rf1 (Pi.single r 1)
        rw [hu_eq, trace_transpose_mul_vecMulVec_cr8, vecMulVec_mulVec_cr8, dotProduct_comm z₁,
          hz1_pair.2.1, one_smul, single_dotProduct, one_mul] at h1
        exact h1
      apply Subtype.ext; rw [hu_eq, hu0]; ext r c; simp [vecMulVec_apply]
    have hsurj : Function.Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hH1_dim, hDg_dim, hr_act_eq2 g])).mp hfinj
    intro N hN
    obtain ⟨M, hM⟩ := hsurj ⟨N, hN⟩
    exact ⟨M.1, M.2, congrArg Subtype.val hM⟩
  -- Pick nonzero generator `vecMulVec (dirs g0) w₀` of 1D `D_g g0`!
  have hDg0_dim : finrank K (D_g g0) = 1 := by rw [hDg_dim, hr_g0_1]
  have hDg0_ne : D_g g0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hDg0_dim; omega
  obtain ⟨M0, hM0D, hM0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDg0_ne
  obtain ⟨w₀, hM0_eq⟩ := hDg_vec g0 M0 hM0D
  have hw0_ne : w₀ ≠ 0 := fun h => hM0_ne (by rw [hM0_eq, h]; ext r c; simp [vecMulVec_apply])
  have hDg0_sp : D_g g0 = Submodule.span K {vecMulVec (dirs g0) w₀} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hDg0_dim (by rw [← hM0_eq]; exact hM0D) (by rw [← hM0_eq]; exact hM0_ne)
  -- Final §5 kill: `dirs g11, dirs g12, dirs g0` are linearly dependent -> `dirs g0 = lam • dirs g11 + mu • dirs g12`
  -- with `dirs g11, dirs g12` independent -> `Z_{g11} = Z_{g12} = span {z₁, w₀}` -> `M0 ∈ D_g g11 ⊔ D_g g12`, contradiction!
  let α₁ := dirs g11.1; let α₂ := dirs g12.1; let α₀ := dirs g0
  have hα_y0 (g : G_idx) : dirs g ⬝ᵥ y₀ = 1 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp g.2; dsimp only [dirs]; rw [← hj]; exact hα_y₀ j.1 j.2
  have hα_pair_indep (g g' : G_idx) (hne : g ≠ g') : LinearIndependent K ![dirs g, dirs g'] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    have hdot : (a • dirs g + b • dirs g') ⬝ᵥ y₀ = 0 := by rw [hab, zero_dotProduct]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hα_y0 g, hα_y0 g', smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at hdot
    have hb_eq : b = -a := eq_neg_of_add_eq_zero_right hdot
    by_cases ha : a = 0
    · exact ⟨ha, by simp [hb_eq, ha]⟩
    · exfalso; apply hne; apply hdirs_inj
      rw [hb_eq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp hab).resolve_left ha)
  have hli_α12 : LinearIndependent K ![α₁, α₂] := hα_pair_indep g11.1 g12.1 (fun h => hg1_ne (Subtype.ext h))
  -- Show `α₀ ∈ span {α₁, α₂}`!
  have hα0_mem : α₀ ∈ Submodule.span K ({α₁, α₂} : Set (CR8Vec K)) := by
    by_contra hnot
    -- Then `α₁, α₂, α₀` are linearly independent! Pick `y` with `α₁ · y = 1, α₂ · y = 0, α₀ · y = 0`.
    have hli3 : LinearIndependent K ![α₁, α₂, α₀] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc2 : c 2 = 0 := by
        by_contra h2; apply hnot
        have hsum : c 0 • α₁ + c 1 • α₂ + c 2 • α₀ = 0 := by simpa [Fin.sum_univ_three] using hc
        have h1 : c 2 • α₀ = -(c 0 • α₁ + c 1 • α₂) := eq_neg_of_add_eq_zero_right hsum
        have hm : (c 2)⁻¹ • (c 2 • α₀) ∈ Submodule.span K ({α₁, α₂} : Set (CR8Vec K)) := by
          rw [h1]; exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hm
      have h12 : c 0 • α₁ + c 1 • α₂ = 0 := by simpa [Fin.sum_univ_three, hc2] using hc
      have hp := LinearIndependent.pair_iff.mp hli_α12 (c 0) (c 1) h12
      intro k; fin_cases k <;> [exact hp.1; exact hp.2; exact hc2]
    let M_α : CR8Mat K := Matrix.of fun r c => ![α₁, α₂, α₀] r c
    have hMα_inj : Function.Injective M_α.mulVecLin := by
      have hinj_r : Function.Injective M_α.vecMulLinear := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
        have hv' : ∑ r : Fin 3, v r • ![α₁, α₂, α₀] r = 0 := by
          ext c; have := congrFun (LinearMap.mem_ker.mp hv) c
          simpa [M_α, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply] using this
        ext r; exact Fintype.linearIndependent_iff.mp hli3 v hv' r
      let eR := LinearEquiv.ofBijective M_α.vecMulLinear
        ⟨hinj_r, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_r⟩
      let R : CR8Mat K := Matrix.of fun r c => eR.symm (Pi.single (M := fun _ : Fin 3 => K) r (1 : K)) c
      have hRM : R * M_α = 1 := by
        ext r c
        rw [Matrix.mul_apply, Matrix.one_apply]
        change (∑ x : Fin 3, eR.symm (Pi.single (M := fun _ : Fin 3 => K) r (1 : K)) x * M_α x c) =
          if r = c then 1 else 0
        have h1 : (M_α.vecMulLinear (eR.symm (Pi.single (M := fun _ : Fin 3 => K) r (1 : K)))) c =
            Pi.single (M := fun _ : Fin 3 => K) r (1 : K) c :=
          congrFun (eR.apply_symm_apply (Pi.single (M := fun _ : Fin 3 => K) r (1 : K))) c
        change (∑ x : Fin 3, eR.symm (Pi.single (M := fun _ : Fin 3 => K) r (1 : K)) x * M_α x c) =
            Pi.single (M := fun _ : Fin 3 => K) r (1 : K) c at h1
        rw [h1]; simp [Pi.single_apply, eq_comm]
      have hdet : M_α.det ≠ 0 := fun hd0 => by
        have h1 := congrArg Matrix.det hRM; rw [Matrix.det_mul, Matrix.det_one, hd0, mul_zero] at h1
        exact (one_ne_zero : (1 : K) ≠ 0) h1.symm
      have hu := (Matrix.isUnit_iff_isUnit_det M_α).mpr (isUnit_iff_ne_zero.mpr hdet)
      have hinv : hu.unit.inv * M_α = 1 := by simpa [hu.unit_spec] using hu.unit.inv_val
      intro v1 v2 h
      change M_α *ᵥ v1 = M_α *ᵥ v2 at h
      calc v1 = hu.unit.inv *ᵥ (M_α *ᵥ v1) := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
        _ = hu.unit.inv *ᵥ (M_α *ᵥ v2) := by rw [h]
        _ = v2 := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    let eMα := LinearEquiv.ofBijective M_α.mulVecLin
      ⟨hMα_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hMα_inj⟩
    let y_sep : CR8Vec K := eMα.symm ![1, 0, 0]
    have hy_sep : α₁ ⬝ᵥ y_sep = 1 ∧ α₂ ⬝ᵥ y_sep = 0 ∧ α₀ ⬝ᵥ y_sep = 0 := by
      have h : M_α *ᵥ y_sep = ![1, 0, 0] := eMα.apply_symm_apply ![1, 0, 0]
      exact ⟨by simpa [M_α, Matrix.mulVec, dotProduct, Matrix.cons_val_zero, Fin.isValue] using congrFun h 0,
             by simpa [M_α, Matrix.mulVec, dotProduct, Matrix.cons_val_one, Fin.isValue] using congrFun h 1,
             by simpa [M_α, Matrix.mulVec, dotProduct, Matrix.cons_val_two, Fin.isValue] using congrFun h 2⟩
    -- Contracting `y_sep` on the left maps 2D `D_g g11` injectively into 1D `span {z₁}`, contradiction!
    let φ : D_g g11.1 →ₗ[K] CR8Vec K := {
      toFun := fun N => y_sep ᵥ* N.1
      map_add' := fun N1 N2 => by
        change y_sep ᵥ* (N1.1 + N2.1) = y_sep ᵥ* N1.1 + y_sep ᵥ* N2.1
        ext j
        simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      map_smul' := fun c N => by
        change y_sep ᵥ* (c • N.1) = c • (y_sep ᵥ* N.1)
        ext j
        simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro N hker
      obtain ⟨z, hz⟩ := hDg_vec g11.1 N.1 N.2
      have h0 : y_sep ᵥ* vecMulVec α₁ z = 0 := by rw [← hz]; exact hker
      rw [vecMul_vecMulVec_cr8, dotProduct_comm, hy_sep.1, one_smul] at h0
      apply Subtype.ext; rw [hz, h0]; ext r c; simp [vecMulVec_apply]
    have hφ_le : φ.range ≤ Submodule.span K {z₁} := by
      rintro _ ⟨⟨N, hND⟩, rfl⟩
      obtain ⟨M, hMH1, hPdM⟩ := hH1_proj_surj g11 (Or.inl rfl) N hND
      have hsplit := hH1_split M hMH1
      obtain ⟨z12, hz12⟩ := hDg_vec g12.1 (Pd g12.1 M) (hPd_mem g12.1 M)
      obtain ⟨z0, hz0⟩ := hDg_vec g0 (Pd g0 M) (hPd_mem g0 M)
      have hleft : y_sep ᵥ* M = y_sep ᵥ* N := by
        rw [hsplit, Matrix.vecMul_add, Matrix.vecMul_add, hz12, hz0,
          vecMul_vecMulVec_cr8, vecMul_vecMulVec_cr8,
          dotProduct_comm y_sep α₂, hy_sep.2.1, zero_smul, add_zero,
          dotProduct_comm y_sep α₀, hy_sep.2.2, zero_smul, add_zero, hPdM]
      obtain ⟨u, _, hMu⟩ := hMH1
      change y_sep ᵥ* N ∈ Submodule.span K {z₁}
      rw [← hleft, hMu, vecMul_vecMulVec_cr8]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hm := Submodule.finrank_mono hφ_le
    rw [LinearMap.finrank_range_of_inj hφ_inj, hDg_dim, hr_act_eq2 g11, finrank_span_singleton hz1_ne] at hm
    omega
  -- Write `α₀ = lam • α₁ + mu • α₂`!
  rw [Submodule.span_insert] at hα0_mem
  obtain ⟨p1, hp1, p2, hp2, hα0_eq⟩ := Submodule.mem_sup.mp hα0_mem
  obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hp1
  obtain ⟨mu, rfl⟩ := Submodule.mem_span_singleton.mp hp2
  -- Show EVERY `N ∈ D_g g11` (`N = vecMulVec α₁ v₁`) has `v₁ ∈ span {z₁, w₀}`, and EVERY `N ∈ D_g g12` (`N = vecMulVec α₂ v₂`) has `v₂ ∈ span {z₁, w₀}`!
  have hZ_sub (g : act) (hg : g = g11 ∨ g = g12) (v : CR8Vec K) (hvD : vecMulVec (dirs g.1) v ∈ D_g g.1) :
      v ∈ Submodule.span K ({z₁, w₀} : Set (CR8Vec K)) := by
    obtain ⟨M, hMH1, hPdM⟩ := hH1_proj_surj g hg (vecMulVec (dirs g.1) v) hvD
    have hsplit := hH1_split M hMH1
    obtain ⟨v1, hv1⟩ := hDg_vec g11.1 (Pd g11.1 M) (hPd_mem g11.1 M)
    obtain ⟨v2, hv2⟩ := hDg_vec g12.1 (Pd g12.1 M) (hPd_mem g12.1 M)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by rw [← hDg0_sp]; exact hPd_mem g0 M)
    obtain ⟨u, _, hMu⟩ := hMH1
    -- `vecMulVec u z₁ = vecMulVec α₁ (v1 + (lam * t) • w₀) + vecMulVec α₂ (v2 + (mu * t) • w₀)`!
    have heq : vecMulVec u z₁ =
        vecMulVec α₁ (v1 + (lam * t) • w₀) + vecMulVec α₂ (v2 + (mu * t) • w₀) := by
      dsimp only [α₀, α₁, α₂] at hα0_eq
      rw [← hMu, hsplit, hv1, hv2, ← ht, ← hα0_eq]
      dsimp only [α₁, α₂]
      ext r c; simp [vecMulVec_apply]; ring
    -- Pick dual functionals `q₁, q₂` with `q₁ ⬝ᵥ α₁ = 1, q₁ ⬝ᵥ α₂ = 0` and `q₂ ⬝ᵥ α₁ = 0, q₂ ⬝ᵥ α₂ = 1`!
    obtain ⟨Pα, hP0, hP1⟩ := exists_unit_cols_from_pair_w62 α₁ α₂ hli_α12
    have hq1_pair : (fun k => Pα.inv 0 k) ⬝ᵥ α₁ = 1 ∧ (fun k => Pα.inv 0 k) ⬝ᵥ α₂ = 0 := by
      exact ⟨by simpa [Matrix.mul_apply, dotProduct, ← hP0] using congrFun (congrFun Pα.inv_val 0) 0,
             by simpa [Matrix.mul_apply, dotProduct, ← hP1] using congrFun (congrFun Pα.inv_val 0) 1⟩
    have hq2_pair : (fun k => Pα.inv 1 k) ⬝ᵥ α₁ = 0 ∧ (fun k => Pα.inv 1 k) ⬝ᵥ α₂ = 1 := by
      exact ⟨by simpa [Matrix.mul_apply, dotProduct, ← hP0] using congrFun (congrFun Pα.inv_val 1) 0,
             by simpa [Matrix.mul_apply, dotProduct, ← hP1] using congrFun (congrFun Pα.inv_val 1) 1⟩
    rcases hg with rfl | rfl
    · have hv_eq_v1 : v = v1 := by
        have hα1_ne : α₁ ≠ 0 := hli_α12.ne_zero 0
        exact fixedColumnMap_injective hα1_ne (hPdM.symm.trans hv1)
      have hleft := congrArg ((fun k => Pα.inv 0 k) ᵥ* ·) heq
      rw [Matrix.vecMul_add, vecMul_vecMulVec_cr8, vecMul_vecMulVec_cr8, vecMul_vecMulVec_cr8,
        hq1_pair.1, hq1_pair.2, one_smul, zero_smul, add_zero] at hleft
      rw [hv_eq_v1, show v1 = ((fun k => Pα.inv 0 k) ⬝ᵥ u) • z₁ - (lam * t) • w₀ by rw [hleft]; abel]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have hv_eq_v2 : v = v2 := by
        have hα2_ne : α₂ ≠ 0 := hli_α12.ne_zero 1
        exact fixedColumnMap_injective hα2_ne (hPdM.symm.trans hv2)
      have hleft := congrArg ((fun k => Pα.inv 1 k) ᵥ* ·) heq
      rw [Matrix.vecMul_add, vecMul_vecMulVec_cr8, vecMul_vecMulVec_cr8, vecMul_vecMulVec_cr8,
        hq2_pair.1, hq2_pair.2, zero_smul, one_smul, zero_add] at hleft
      rw [hv_eq_v2, show v2 = ((fun k => Pα.inv 1 k) ⬝ᵥ u) • z₁ - (mu * t) • w₀ by rw [hleft]; abel]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  -- Since `dim Z_{g11} = dim Z_{g12} = 2` and `span {z₁, w₀}` has dim `≤ 2`, BOTH EQUAL `span {z₁, w₀}`,
  -- so `w₀ ∈ Z_{g11}` AND `w₀ ∈ Z_{g12}`, i.e. `vecMulVec α₁ w₀ ∈ D_g g11` AND `vecMulVec α₂ w₀ ∈ D_g g12`!
  have hw0_in_D (g : act) (hg : g = g11 ∨ g = g12) : vecMulVec (dirs g.1) w₀ ∈ D_g g.1 := by
    let Zg : Submodule K (CR8Vec K) := {
      carrier := {v | vecMulVec (dirs g.1) v ∈ D_g g.1}
      zero_mem' := by
        change vecMulVec (dirs g.1) (0 : CR8Vec K) ∈ D_g g.1
        simp [show vecMulVec (dirs g.1) (0 : CR8Vec K) = 0 from by ext r c; simp [vecMulVec]]
      add_mem' := fun h1 h2 => by change vecMulVec (dirs g.1) (_ + _) ∈ D_g g.1; rw [vecMulVec_add_cr8]; exact Submodule.add_mem _ h1 h2
      smul_mem' := fun c _ h => by change vecMulVec (dirs g.1) (_ • _) ∈ D_g g.1; rw [vecMulVec_smul_cr8]; exact Submodule.smul_mem _ c h }
    have hdg_ne : dirs g.1 ≠ 0 := fun hz => (one_ne_zero : (1 : K) ≠ 0) (by simpa [hz] using hα_y0 g.1)
    have hZg_dim : finrank K Zg = 2 := by
      let eZ : Zg →ₗ[K] D_g g.1 := {
        toFun := fun v => ⟨vecMulVec (dirs g.1) v.1, v.2⟩
        map_add' := fun v1 v2 => Subtype.ext (vecMulVec_add_cr8 (dirs g.1) v1.1 v2.1)
        map_smul' := fun c v => Subtype.ext (vecMulVec_smul_cr8 c (dirs g.1) v.1) }
      have hbij : Function.Bijective eZ :=
        ⟨fun v1 v2 h => Subtype.ext (fixedColumnMap_injective hdg_ne (congrArg Subtype.val h)),
         fun ⟨M, hM⟩ => by obtain ⟨v, hv⟩ := hDg_vec g.1 M hM; exact ⟨⟨v, by change vecMulVec (dirs g.1) v ∈ D_g g.1; rwa [← hv]⟩, Subtype.ext hv.symm⟩⟩
      rw [(LinearEquiv.ofBijective eZ hbij).finrank_eq, hDg_dim, hr_act_eq2 g]
    have hZg_le : Zg ≤ Submodule.span K ({z₁, w₀} : Set (CR8Vec K)) := fun v hv => hZ_sub g hg v hv
    have hsp_le2 : finrank K (Submodule.span K ({z₁, w₀} : Set (CR8Vec K))) ≤ 2 := by
      have hr : Set.range (![z₁, w₀] : Fin 2 → CR8Vec K) = {z₁, w₀} := by ext v; simp [eq_comm, or_comm]
      rw [← hr]; exact (finrank_range_le_card (R := K) ![z₁, w₀]).trans (by simp)
    have hZg_eq : Zg = Submodule.span K ({z₁, w₀} : Set (CR8Vec K)) :=
      Submodule.eq_of_le_of_finrank_eq hZg_le (by have := Submodule.finrank_mono hZg_le; omega)
    have hm : w₀ ∈ Zg := by rw [hZg_eq]; exact Submodule.subset_span (by simp)
    exact hm
  -- Therefore `M0 = vecMulVec α₀ w₀ = lam • vecMulVec α₁ w₀ + mu • vecMulVec α₂ w₀ ∈ D_g g11 ⊔ D_g g12`,
  -- contradicting `Pd g0 M0 = M0 ≠ 0` while `Pd g0 (D_g g11 ⊔ D_g g12) = 0`!!
  have hM0_in_12 : M0 ∈ D_g g11.1 ⊔ D_g g12.1 := by
    dsimp only [α₀, α₁, α₂] at hα0_eq
    rw [hM0_eq, ← hα0_eq, add_vecMulVec, smul_vecMulVec_cr8, smul_vecMulVec_cr8]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ lam (hw0_in_D g11 (Or.inl rfl))))
      (Submodule.mem_sup_right (Submodule.smul_mem _ mu (hw0_in_D g12 (Or.inr rfl))))
  obtain ⟨D1, hD1, D2, hD2, hM0_sum⟩ := Submodule.mem_sup.mp hM0_in_12
  have h0_eq : Pd g0 M0 = 0 := by
    rw [← hM0_sum, map_add,
      hPd_orth g0 g11.1 (fun h => hg0_not_act (h.symm ▸ g11.2)) D1 hD1,
      hPd_orth g0 g12.1 (fun h => hg0_not_act (h.symm ▸ g12.2)) D2 hD2, add_zero]
  rw [hPd_self g0 M0 hM0D] at h0_eq
  exact hM0_ne h0_eq

#print axioms eight_plane_common_row_excluded

end CommonRow8Core

end MMRank.ExactAlgorithm
