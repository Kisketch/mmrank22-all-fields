import Cap.WP1A_CrossPrereq
import Cap.LowVisibleFullSplit
import Cap.PhysicalLineCapacity21
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

section SpectralSplittingOnExactAlgorithm

universe uK
variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- The actual second-factor linear combination map on a complement label set `J`. -/
noncomputable def sevenPlaneMapB
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (J : Set I) :
    (J → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
  Fintype.linearCombination K (fun j : J => alg.V j.1)

/-- The actual external-row-tensored map `E(c) y = ∑ j : J, c j * (α j ⬝ᵥ y) • alg.V j`
    on `J` (`seven_plane_six_visible_invariant_exclusion.md` L13). -/
noncomputable def sevenPlaneExtMapE
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (α : I → (Fin 3 → K)) (J : Set I) :
    (J → K) →ₗ[K] ((Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K) :=
  Fintype.linearCombination K (fun j : J =>
    ({ toFun := fun y => α j.1 ⬝ᵥ y
       map_add' := fun y₁ y₂ => dotProduct_add _ y₁ y₂
       map_smul' := fun r y => by simp [dotProduct_smul] } : (Fin 3 → K) →ₗ[K] K).smulRight (alg.V j.1))

/-- Whenever a basepoint `y₀` normalizes every external row `α j ⬝ᵥ y₀ = 1` on `J`,
    `(sevenPlaneExtMapE alg α J).ker ≤ (sevenPlaneMapB alg J).ker`. -/
theorem seven_plane_ext_kernel_le_B_kernel
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (α : I → (Fin 3 → K)) (J : Set I)
    (y₀ : Fin 3 → K) (hy₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1) :
    (sevenPlaneExtMapE alg α J).ker ≤ (sevenPlaneMapB alg J).ker := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  have heval := congrArg (fun f : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K => f y₀) hc
  simp only [sevenPlaneExtMapE, Fintype.linearCombination_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.zero_apply] at heval
  change ∑ j : J, c j • ((α j.1 ⬝ᵥ y₀) • alg.V j.1) = 0 at heval
  have heq : (∑ j : J, c j • alg.V j.1) = ∑ j : J, c j • ((α j.1 ⬝ᵥ y₀) • alg.V j.1) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hy₀ j.1 j.2, one_smul]
  change ∑ j : J, c j • alg.V j.1 = 0
  rw [heq]
  exact heval

/-- External-row diagonal scaling operator `D_y : (J → K) →ₗ[K] (J → K)` multiplying
    coordinate `j` by `α j ⬝ᵥ y`. -/
def sevenPlaneDiagOp {J : Type*} (α : J → (Fin 3 → K)) (y : Fin 3 → K) :
    (J → K) →ₗ[K] (J → K) where
  toFun c j := (α j ⬝ᵥ y) * c j
  map_add' c₁ c₂ := by ext j; simp [mul_add]
  map_smul' r c := by ext j; simp [mul_left_comm]

private noncomputable def stepSepOp {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) :
    (J → K) →ₗ[K] (J → K) := by
  classical
  exact if hgh : g = h then LinearMap.id
    else let r := Classical.choose (Function.ne_iff.mp hgh)
      (g r - h r)⁻¹ • (sevenPlaneDiagOp α (Pi.single r (1 : K)) - (h r) • LinearMap.id)

private lemma stepSepOp_invariant {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (S : Submodule K (J → K))
    (hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOp α y s ∈ S)
    (g h : Fin 3 → K) (s : J → K) (hs : s ∈ S) :
    stepSepOp α g h s ∈ S := by
  classical
  unfold stepSepOp
  by_cases hgh : g = h
  · simp [hgh, hs]
  · simp only [hgh, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
    apply S.smul_mem
    apply S.sub_mem
    · exact hinv _ s hs
    · exact S.smul_mem _ hs

private lemma stepSepOp_eq_self_at {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J) (hj : α j = g) :
    stepSepOp α g h c j = c j := by
  classical
  unfold stepSepOp
  by_cases hgh : g = h
  · simp [hgh]
  · simp only [hgh, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    set r := Classical.choose (Function.ne_iff.mp hgh)
    have hr_ne : g r ≠ h r := Classical.choose_spec (Function.ne_iff.mp hgh)
    have hdot : α j ⬝ᵥ (Pi.single r (1 : K) : Fin 3 → K) = g r := by
      rw [hj, dotProduct_comm, single_dotProduct, one_mul]
    change (g r - h r)⁻¹ * ((α j ⬝ᵥ Pi.single r (1 : K)) * c j - h r * c j) = c j
    rw [hdot, ← sub_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hr_ne), one_mul]

private lemma stepSepOp_eq_zero_at {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J)
    (hj : α j = h) (hgh : g ≠ h) :
    stepSepOp α g h c j = 0 := by
  classical
  unfold stepSepOp
  simp only [hgh, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  set r := Classical.choose (Function.ne_iff.mp hgh)
  have hdot : α j ⬝ᵥ (Pi.single r (1 : K) : Fin 3 → K) = h r := by
    rw [hj, dotProduct_comm, single_dotProduct, one_mul]
  change (g r - h r)⁻¹ * ((α j ⬝ᵥ Pi.single r (1 : K)) * c j - h r * c j) = 0
  rw [hdot, sub_self, mul_zero]

private lemma stepSepOp_preserves_zero {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g h : Fin 3 → K) (c : J → K) (j : J) (hc : c j = 0) :
    stepSepOp α g h c j = 0 := by
  classical
  unfold stepSepOp
  by_cases hgh : g = h
  · simp [hgh, hc]
  · simp [hgh, sevenPlaneDiagOp, hc]

private noncomputable def applyStepList {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) : List (Fin 3 → K) → (J → K) →ₗ[K] (J → K)
  | [] => LinearMap.id
  | h :: hs => (stepSepOp α g h).comp (applyStepList α g hs)

private lemma applyStepList_invariant {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (S : Submodule K (J → K))
    (hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOp α y s ∈ S)
    (g : Fin 3 → K) : ∀ hs : List (Fin 3 → K), ∀ s ∈ S, applyStepList α g hs s ∈ S
  | [], _s, hs => hs
  | h :: hs, s, hsS =>
      stepSepOp_invariant α S hinv g h _ (applyStepList_invariant α S hinv g hs s hsS)

private lemma applyStepList_eq_self_at {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J) (hj : α j = g) :
    ∀ hs : List (Fin 3 → K), applyStepList α g hs c j = c j
  | [] => rfl
  | h :: hs => by
      change stepSepOp α g h (applyStepList α g hs c) j = c j
      rw [stepSepOp_eq_self_at α g h _ j hj, applyStepList_eq_self_at α g c j hj hs]

private lemma applyStepList_eq_zero_at {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J)
    (hneq : g ≠ α j) : ∀ hs : List (Fin 3 → K), α j ∈ hs → applyStepList α g hs c j = 0
  | [], hmem => False.elim (List.not_mem_nil hmem)
  | h :: hs, hmem => by
      change stepSepOp α g h (applyStepList α g hs c) j = 0
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact stepSepOp_eq_zero_at α g (α j) _ j rfl hneq
      · exact stepSepOp_preserves_zero α g h _ j (applyStepList_eq_zero_at α g c j hneq hs htail)

private lemma applyStepList_preserves_zero {J : Type*} [DecidableEq K]
    (α : J → (Fin 3 → K)) (g : Fin 3 → K) (c : J → K) (j : J) (hc : c j = 0) :
    ∀ hs : List (Fin 3 → K), applyStepList α g hs c j = 0
  | [] => hc
  | h :: hs =>
      stepSepOp_preserves_zero α g h _ j (applyStepList_preserves_zero α g c j hc hs)

/-- Over **every** `[Field K]` (explicitly including `𝔽_2` / `char K = 2`), any subspace
    `S ≤ (J → K)` invariant under all external-row diagonal operators `sevenPlaneDiagOp α y`
    decomposes into coordinate-group subspaces `K_g g := {s : S | ∀ j, α j ≠ g.1 → s.1 j = 0}`
    equipped with spectral projections `proj g : S →ₗ[K] K_g g` satisfying the exact hypotheses
    (`hproj_sum`, `hproj_self`, `hproj_orth`) of `W55`'s `rk(E) = 9` and `rk(E) = 10` exclusions. -/
theorem seven_plane_diag_invariance_spectral_split
    {J : Type*} [Fintype J]
    (α : J → (Fin 3 → K)) (S : Submodule K (J → K))
    (hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOp α y s ∈ S) :
    ∃ (G_idx : Type uK) (_ : Fintype G_idx) (dirs : G_idx → (Fin 3 → K))
      (K_g : G_idx → Submodule K S) (proj : ∀ g : G_idx, S →ₗ[K] K_g g),
      Function.Injective dirs ∧
      (∀ (g : G_idx) (y : K_g g) (j : J), α j ≠ dirs g → ((y.1 : S) : J → K) j = 0) ∧
      (∀ s : S, (∑ g : G_idx, (proj g s : S)) = s) ∧
      (∀ (g : G_idx) (y : K_g g), proj g y.1 = y) ∧
      (∀ (g h : G_idx), g ≠ h → ∀ (y : K_g h), proj g y.1 = 0) := by
  classical
  let G_dirs : Finset (Fin 3 → K) := Finset.univ.image α
  let L_dirs : List (Fin 3 → K) := G_dirs.toList
  have hL_mem : ∀ j : J, α j ∈ L_dirs := fun j =>
    Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let K_g : G_dirs → Submodule K S := fun g => {
    carrier := {s : S | ∀ j : J, α j ≠ g.1 → s.1 j = 0}
    add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun r a ha j hj => by simp [ha j hj] }
  let proj : ∀ g : G_dirs, S →ₗ[K] K_g g := fun g => {
    toFun := fun s => ⟨⟨applyStepList α g.1 L_dirs s.1,
      applyStepList_invariant α S hinv g.1 L_dirs s.1 s.2⟩,
      fun j hj => applyStepList_eq_zero_at α g.1 s.1 j hj.symm L_dirs (hL_mem j)⟩
    map_add' := fun s₁ s₂ => by
      apply Subtype.ext; apply Subtype.ext
      change applyStepList α g.1 L_dirs (s₁.1 + s₂.1) = _
      rw [map_add]; rfl
    map_smul' := fun r s => by
      apply Subtype.ext; apply Subtype.ext
      change applyStepList α g.1 L_dirs (r • s.1) = _
      rw [map_smul]; rfl }
  refine ⟨G_dirs, inferInstance, (Subtype.val : G_dirs → (Fin 3 → K)), K_g, proj, Subtype.val_injective,
    fun g y j hj => y.2 j hj, ?_, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    ext j
    simp only [Submodule.coe_sum, Finset.sum_apply]
    have hαj : α j ∈ G_dirs := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [Finset.sum_eq_single ⟨α j, hαj⟩]
    · exact applyStepList_eq_self_at α (α j) s.1 j rfl L_dirs
    · intro g _ hne
      have hneq : g.1 ≠ α j := fun h => hne (Subtype.ext h)
      exact applyStepList_eq_zero_at α g.1 s.1 j hneq L_dirs (hL_mem j)
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro g y
    apply Subtype.ext; apply Subtype.ext
    ext j
    change applyStepList α g.1 L_dirs y.1.1 j = y.1.1 j
    by_cases hj : α j = g.1
    · exact applyStepList_eq_self_at α g.1 y.1.1 j hj L_dirs
    · rw [applyStepList_eq_zero_at α g.1 y.1.1 j (Ne.symm hj) L_dirs (hL_mem j),
        y.2 j hj]
  · intro g h hgh y
    apply Subtype.ext; apply Subtype.ext
    ext j
    change applyStepList α g.1 L_dirs y.1.1 j = 0
    by_cases hj : α j = h.1
    · have hneq : g.1 ≠ α j := fun heq => hgh (Subtype.ext (heq.trans hj))
      exact applyStepList_eq_zero_at α g.1 y.1.1 j hneq L_dirs (hL_mem j)
    · exact applyStepList_preserves_zero α g.1 y.1.1 j (y.2 j hj) L_dirs
end SpectralSplittingOnExactAlgorithm
end MMRank.ExactAlgorithm
