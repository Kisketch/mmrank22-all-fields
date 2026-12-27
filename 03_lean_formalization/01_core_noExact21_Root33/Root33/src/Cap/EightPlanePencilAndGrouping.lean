import Cap.EightPlaneFoundationAux
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section ArbitraryFieldHelpers

variable {K : Type uK} {I : Type*} [Field K] [Fintype I] [UpstreamW64Capacities K I]

lemma trace_mul_vecMulVec_ep {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q K) (y : Q → K) (x : P → K) :
    trace (M * vecMulVec y x) = x ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma dotProduct_mulVec_eq_vecMul_ep {P Q : Type*} [Fintype P] [Fintype Q]
    (x : P → K) (M : Matrix P Q K) (y : Q → K) :
    x ⬝ᵥ (M *ᵥ y) = (x ᵥ* M) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma trace_vecMulVec_mul_ep {P Q : Type*} [Fintype P] [Fintype Q]
    (a : P → K) (b : Q → K) (C : Matrix Q P K) :
    trace (vecMulVec a b * C) = b ⬝ᵥ (C *ᵥ a) := by
  rw [trace_mul_comm, trace_mul_vecMulVec_ep]

/-- At length `21`, an `8`-label subset `G` of a `2`-D column plane `F` saturates the entire
    column plane `{i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}`. -/
theorem eight_plane_eq_full_plane [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    G = {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} := by
  have hcap8 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 8 :=
    plane_card_le_eight_ep alg hl F hF
  exact Set.eq_of_subset_of_ncard_le hG (hcap8.trans hG8.symm.le)

/-- All-orientations `≤ 8` plane capacity on `V`-rows (`matricesInto E`). -/
theorem plane_card_V_rows_le_eight [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (E : Submodule K (Fin 3 → K)) (hE : finrank K E = 2) :
    {i : I | alg.V i ∈ matricesInto (S := Fin 3) E}.ncard ≤ 8 := by
  have h := plane_card_le_eight_ep alg.rotate.reflect hl E hE
  have hset : {i : I | alg.V i ∈ matricesInto (S := Fin 3) E} =
      {i : I | (alg.rotate.reflect.U i).transpose ∈ matricesInto (S := Fin 3) E} := by
    ext i
    change alg.V i ∈ matricesInto (S := Fin 3) E ↔
      ((alg.V i).transpose).transpose ∈ matricesInto (S := Fin 3) E
    rw [Matrix.transpose_transpose]
  rwa [hset]

/-- All-orientations `≤ 8` plane capacity on `V`-columns (`Vᵀ ∈ matricesInto E`). -/
theorem plane_card_V_cols_le_eight [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (E : Submodule K (Fin 3 → K)) (hE : finrank K E = 2) :
    {i : I | (alg.V i).transpose ∈ matricesInto (S := Fin 3) E}.ncard ≤ 8 :=
  plane_card_le_eight_ep alg.rotate hl E hE

/-- All-orientations `≤ 8` plane capacity on `W`-rows (`W ∈ matricesInto E`). -/
theorem plane_card_W_rows_le_eight [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (E : Submodule K (Fin 3 → K)) (hE : finrank K E = 2) :
    {i : I | alg.W i ∈ matricesInto (S := Fin 3) E}.ncard ≤ 8 := by
  have h := plane_card_le_eight_ep alg.rotate.rotate.reflect hl E hE
  have hset : {i : I | alg.W i ∈ matricesInto (S := Fin 3) E} =
      {i : I | (alg.rotate.rotate.reflect.U i).transpose ∈ matricesInto (S := Fin 3) E} := by
    ext i
    change alg.W i ∈ matricesInto (S := Fin 3) E ↔
      ((alg.W i).transpose).transpose ∈ matricesInto (S := Fin 3) E
    rw [Matrix.transpose_transpose]
  rwa [hset]

/-- All-fields `≤ 7` physical cross capacity on `U` (`alg.rotate.W = alg.U`). -/
theorem cross_subspace_U_capacity_le_seven
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (ρ x₀ : Fin 3 → K) (hρ : ρ ≠ 0) (hx₀ : x₀ ≠ 0) :
    {i : I | alg.U i ∈ crossSubspaceEp ρ x₀}.ncard ≤ 7 :=
  cross_subspace_capacity_le_seven_ep alg.rotate hl ρ x₀ hρ hx₀

/-- All-fields `≤ 7` physical cross capacity on `V` (`alg.rotate.rotate.W = alg.V`). -/
theorem cross_subspace_V_capacity_le_seven
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (f y₀ : Fin 3 → K) (hf : f ≠ 0) (hy₀ : y₀ ≠ 0) :
    {i : I | alg.V i ∈ crossSubspaceEp f y₀}.ncard ≤ 7 :=
  cross_subspace_capacity_le_seven_ep alg.rotate.rotate hl f y₀ hf hy₀

/-- Nonzero vector `v : Fin 3 → K` extends to `P ∈ (Matrix (Fin 3) (Fin 3) K)ˣ` with column `0` equal to `v`. -/
lemma exists_unit_col0_ep (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ P : (Matrix (Fin 3) (Fin 3) K)ˣ, (↑P : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 (1 : K) = v := by
  have hdim1 : finrank K (Submodule.span K ({v} : Set (Fin 3 → K))) ≤ 2 := by
    rw [finrank_span_singleton hv]; decide
  obtain ⟨v₁, hv₁⟩ := extend_vec_outside_span_ep (Submodule.span K {v}) hdim1
  have hli2 : LinearIndependent K ![v, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hfsum : f 0 • v + f 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hf
    have hf1 : f 1 = 0 := by
      by_contra h1
      apply hv₁
      have hneg : f 1 • v₁ = -(f 0 • v) := eq_neg_of_add_eq_zero_right hfsum
      have hmul := congrArg ((f 1)⁻¹ • ·) hneg
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul] at hmul
      rw [hmul]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))))
    rw [hf1, zero_smul, add_zero] at hfsum
    have hf0 : f 0 = 0 := (smul_eq_zero.mp hfsum).resolve_right hv
    intro k; fin_cases k <;> simp [hf0, hf1]
  obtain ⟨P, hP0, _⟩ := exists_unit_cols_from_pair_ep v v₁ hli2
  refine ⟨P, ?_⟩
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0
    (fun k _ hk => by simp [Pi.single_apply, hk])
    (fun hm => False.elim (hm (Finset.mem_univ 0)))]
  simpa using congrFun hP0 r

/-- General `GL_3 × GL_3`-conjugated `U`-cross joint substitution bound (`cross_capacity.md` eq (1)):
    for any nonzero `x₀, ρ : Fin 3 → K`, on `S_cross := {i | alg.U i ∈ crossSubspaceEp ρ x₀}` and
    `J_out := S_crossᶜ`, `11 + dim span{ρ ᵥ* V_l | l ∈ J_out} + dim span{W_l *ᵥ x₀ | l ∈ J_out} ≤ 21 - |S_cross|`. -/
theorem eight_plane_U_cross_uv_bound
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (x₀ ρ : Fin 3 → K) (hx₀ : x₀ ≠ 0) (hρ : ρ ≠ 0) :
    let S_cross : Set I := {i : I | alg.U i ∈ crossSubspaceEp ρ x₀}
    let J_out : Set I := S_crossᶜ
    11 + finrank K (Submodule.span K (Set.range fun l : J_out => ρ ᵥ* alg.V l.1)) +
      finrank K (Submodule.span K (Set.range fun l : J_out => alg.W l.1 *ᵥ x₀)) ≤
      21 - S_cross.ncard := by
  classical
  obtain ⟨P_X, hPX⟩ := exists_unit_col0_ep x₀ hx₀
  obtain ⟨P_Yt, hPYt⟩ := exists_unit_col0_ep ρ hρ
  let P_Y : (Matrix (Fin 3) (Fin 3) K)ˣ :=
    ⟨(↑P_Yt : Matrix (Fin 3) (Fin 3) K).transpose,
     (↑(P_Yt⁻¹) : Matrix (Fin 3) (Fin 3) K).transpose,
     by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
     by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  have hPY_row : Pi.single (0 : Fin 3) (1 : K) ᵥ* (↑P_Y : Matrix (Fin 3) (Fin 3) K) = ρ := by
    ext j
    have hj := congrFun hPYt j
    simpa [P_Y, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hj
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := {
    U := fun i => (↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) * alg.U i * (↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K)
    V := fun i => (↑P_Y : Matrix (Fin 3) (Fin 3) K) * alg.V i
    W := fun i => alg.W i * (↑P_X : Matrix (Fin 3) (Fin 3) K)
    exact_formula := fun A' B' => by
      have h0 := alg.exact_formula
        ((↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K) * A' * (↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K))
        (B' * (↑P_Y : Matrix (Fin 3) (Fin 3) K))
      have hlhs : ((B' * (↑P_Y : Matrix (Fin 3) (Fin 3) K)) *
          ((↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K) * A' * (↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K))) *
          (↑P_X : Matrix (Fin 3) (Fin 3) K) = B' * A' := by
        calc _ = B' * ((↑P_Y : Matrix (Fin 3) (Fin 3) K) * (↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K)) *
              A' * ((↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) * (↑P_X : Matrix (Fin 3) (Fin 3) K)) := by
              simp only [Matrix.mul_assoc]
          _ = B' * A' := by simp [Units.mul_inv, Units.inv_mul]
      rw [← hlhs, h0, Coefficients.evaluate, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul]
      congr 2
      · change trace (alg.U i * ((↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K) * A' * (↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K))) =
          trace (((↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) * alg.U i * (↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K)) * A')
        rw [Matrix.mul_assoc ((↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) * alg.U i),
            Matrix.mul_assoc (↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K),
            trace_mul_comm (↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K)]
        simp only [Matrix.mul_assoc]
      · change trace (alg.V i * (B' * (↑P_Y : Matrix (Fin 3) (Fin 3) K))) =
          trace (((↑P_Y : Matrix (Fin 3) (Fin 3) K) * alg.V i) * B')
        rw [trace_mul_comm ((↑P_Y : Matrix (Fin 3) (Fin 3) K) * alg.V i) B',
            ← Matrix.mul_assoc B', trace_mul_comm (B' * (↑P_Y : Matrix (Fin 3) (Fin 3) K))] }
  have hcross_eq : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg'.U i r c = 0} =
      {i : I | alg.U i ∈ crossSubspaceEp ρ x₀} := by
    ext i
    constructor
    · intro h0
      let u0 : Fin 3 → K := fun c => alg'.U i 0 c
      let v0 : Fin 3 → K := fun r => if r = 0 then 0 else alg'.U i r 0
      have hU' : alg'.U i = vecMulVec (Pi.single 0 (1 : K)) u0 + vecMulVec v0 (Pi.single 0 (1 : K)) := by
        ext r c
        by_cases hr : r = 0 <;> by_cases hc : c = 0 <;>
          simp [u0, v0, vecMulVec, Pi.single_apply, hr, hc]
        exact h0 r c hr hc
      have hUi : alg.U i = (↑P_X : Matrix (Fin 3) (Fin 3) K) * alg'.U i * (↑P_Y : Matrix (Fin 3) (Fin 3) K) := by
        dsimp [alg']
        calc alg.U i = 1 * alg.U i * 1 := by simp
          _ = ((↑P_X : Matrix (Fin 3) (Fin 3) K) * (↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K)) * alg.U i *
                ((↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K) * (↑P_Y : Matrix (Fin 3) (Fin 3) K)) := by
                simp [Units.mul_inv, Units.inv_mul]
          _ = _ := by simp only [Matrix.mul_assoc]
      refine ⟨u0 ᵥ* (↑P_Y : Matrix (Fin 3) (Fin 3) K), (↑P_X : Matrix (Fin 3) (Fin 3) K) *ᵥ v0, ?_⟩
      rw [hUi, hU', Matrix.mul_add, Matrix.add_mul]
      congr 1
      · ext r c
        have hr0 := congrFun hPX r
        simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, Pi.single_apply] at hr0 ⊢
        simp [← hr0, Finset.mul_sum, mul_assoc]
      · ext r c
        have hc0 := congrFun hPY_row c
        simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, Pi.single_apply] at hc0 ⊢
        simp [← hc0, Finset.sum_mul, mul_assoc]
    · rintro ⟨f, g, hfg⟩ r c hr hc
      have h1 : (↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ x₀ = Pi.single 0 (1 : K) := by
        rw [← hPX, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      have h2 : ρ ᵥ* (↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K) = Pi.single 0 (1 : K) := by
        rw [← hPY_row, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      dsimp [alg']
      rw [hfg, Matrix.mul_add, Matrix.add_mul]
      have hA : ((↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) * vecMulVec x₀ f *
          (↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K)) r c =
          ((↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ x₀) r *
            (f ᵥ* (↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K)) c := by
        simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
      have hB : ((↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) * vecMulVec g ρ *
          (↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K)) r c =
          ((↑(P_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ g) r *
            (ρ ᵥ* (↑(P_Y⁻¹) : Matrix (Fin 3) (Fin 3) K)) c := by
        simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Matrix.add_apply, hA, hB, h1, h2]
      simp [Pi.single_apply, hr, hc]
  have hraw := cross_uv_substitution_le_ten_ep alg' hl
  dsimp only at hraw ⊢
  have hV_eq : ∀ i : I, alg'.V i 0 = ρ ᵥ* alg.V i := fun i => by
    have hrow : alg'.V i 0 = Pi.single (0 : Fin 3) (1 : K) ᵥ* ((↑P_Y : Matrix (Fin 3) (Fin 3) K) * alg.V i) := by
      ext k; simp [alg', Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [← Matrix.vecMul_vecMul, hPY_row] at hrow
    exact hrow
  have hW_eq : ∀ i : I, (fun r => alg'.W i r 0) = alg.W i *ᵥ x₀ := fun i => by
    have hcol : (fun s => alg'.W i s 0) = (alg.W i * (↑P_X : Matrix (Fin 3) (Fin 3) K)) *ᵥ Pi.single 0 (1 : K) := by
      ext s; simp [alg', Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← Matrix.mulVec_mulVec, hPX] at hcol
    exact hcol
  have hVr : (Set.range fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg'.U i r c = 0}ᶜ : Set I) => alg'.V l.1 0) =
      (Set.range fun l : ({i : I | alg.U i ∈ crossSubspaceEp ρ x₀}ᶜ : Set I) => ρ ᵥ* alg.V l.1) := by
    ext v; simp [hcross_eq, hV_eq]
  have hWr : (Set.range fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg'.U i r c = 0}ᶜ : Set I) => fun r => alg'.W l.1 r 0) =
      (Set.range fun l : ({i : I | alg.U i ∈ crossSubspaceEp ρ x₀}ᶜ : Set I) => alg.W l.1 *ᵥ x₀) := by
    ext v; simp [hcross_eq, hW_eq]
  rwa [hVr, hWr, hcross_eq] at hraw

end ArbitraryFieldHelpers

private theorem pencil_kernel_injective (k : Type*) (X Y : Type*) [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (f : X →ₗ[k] Y) (h : ∀ x ∈ f.ker, x = 0) : Function.Injective f := by
  exact LinearMap.ker_eq_bot.mp (le_antisymm (fun x hx => h x hx) bot_le)

private theorem pencil_dual_finrank
    (k : Type*) (v : Type*) [Field k] [AddCommGroup v] [Module k v] [Module.Finite k v] :
    finrank k (Module.Dual k v) = finrank k v := by
  rw [Subspace.dual_finrank_eq]

private noncomputable def pencil_fin_basis
    (k : Type*) (v : Type*) [Field k] [AddCommGroup v] [Module k v] [Module.Finite k v]
    {n : ℕ} (h : finrank k v = n) : Basis (Fin n) k v :=
  Module.finBasisOfFinrankEq k v h

private theorem pencil_pi_finrank
    (k : Type*) (ι : Type*) (v : ι → Type*) [Field k] [Fintype ι]
    [∀ i, AddCommGroup (v i)] [∀ i, Module k (v i)] [∀ i, Module.Finite k (v i)] :
    finrank k (∀ i, v i) = ∑ i, finrank k (v i) := by
  rw [Module.finrank_pi_fintype]

section AdjacentPlaneAndThirteenGrouping

variable {K : Type uK} {I : Type*} [Field K] [Fintype I] [UpstreamW64Capacities K I]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Direct derivation on `MMRank.ExactAlgorithm` over `[Infinite K]`: no `8`-label `U`-column plane
    `G` can simultaneously have all `8` of its `V`-factors inside a `2`-D `V`-row plane `E`
    (`double_plane_exclusion.md` §2 lines 56–62). -/
theorem eight_plane_adjacent_V_plane_false [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F E : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (hE : finrank K E = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hGE : ∀ i ∈ G, alg.V i ∈ matricesInto (S := Fin 3) E) :
    False := by
  classical
  have hG_eq := alg.eight_plane_eq_full_plane hl F hF G hG8 hGF
  let J : Set I := Gᶜ
  letI : Fintype J := @Subtype.fintype I (· ∈ J) (fun a => Classical.propDecidable (a ∈ J)) inferInstance
  have hI8 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 8 :=
    hG_eq ▸ hG8
  have horthF : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal F ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horthF; omega)
  have horthE : finrank K (coordinateOrthogonal E) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hE]
  obtain ⟨z₁, hz₁_mem, hz₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal E ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horthE; omega)
  have hV_kill_G : ∀ i ∈ G, alg.V i *ᵥ z₁ = 0 := fun i hi => by
    ext r
    have hrow : Pi.single r (1 : K) ᵥ* alg.V i ∈ E :=
      (mem_matricesInto E (alg.V i)).mp (hGE i hi) ⟨Pi.single r 1, rfl⟩
    have hd := hz₁_mem _ hrow
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply] using hd
  have hx₀_U : ∀ i ∈ G, x₀ ᵥ* alg.U i = 0 := fun i hi => by
    ext c
    have hcol : Pi.single c (1 : K) ᵥ* (alg.U i).transpose ∈ F :=
      (mem_matricesInto F _).mp (hGF i hi) ⟨Pi.single c 1, rfl⟩
    have hd := hx₀_mem _ hcol
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hd
  have hα_raw_ne : ∀ j : J, x₀ ᵥ* alg.U j.1 ≠ 0 := fun j hz => by
    have hj_not : j.1 ∉ G := j.2
    rw [hG_eq] at hj_not
    apply hj_not
    change (alg.U j.1).transpose ∈ matricesInto (S := Fin 3) F
    rw [mem_matricesInto]
    rintro _ ⟨y, rfl⟩
    have hdouble := (coordinateOrthogonal_involutive F).symm
    rw [hdouble]
    intro w hw
    rw [eq_span_singleton_of_mem_of_finrank_eq_one horthF hx₀_mem hx₀_ne] at hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change (c • x₀) ⬝ᵥ ((alg.U j.1).transpose.vecMulLinear y) = 0
    have h0 : x₀ ⬝ᵥ ((alg.U j.1).transpose.vecMulLinear y) = (x₀ ᵥ* alg.U j.1) ⬝ᵥ y := by
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.transpose_apply, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [smul_dotProduct, smul_eq_mul, h0, hz, zero_dotProduct, mul_zero]
  let evalForm : J → (Fin 3 → K) →ₗ[K] K := fun j =>
    { toFun := fun y => (x₀ ᵥ* alg.U j.1) ⬝ᵥ y
      map_add' := dotProduct_add _
      map_smul' := fun r y => dotProduct_smul r _ y }
  obtain ⟨y₀, _, hy₀_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K (Fin 3 → K)) evalForm fun j => by
      obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (x₀ ᵥ* alg.U j.1) (hα_raw_ne j)
      exact ⟨y, Submodule.mem_top, by
        change (x₀ ᵥ* alg.U j.1) ⬝ᵥ y ≠ 0; rw [dotProduct_comm, hy]; exact one_ne_zero⟩
  let α : I → (Fin 3 → K) := fun i =>
    if i ∈ J then (((x₀ ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U i) else 0
  have hy₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1 := fun j hj => by
    simp only [α, hj, ↓reduceIte, smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ (hy₀_nz ⟨j, hj⟩)
  have hB9 : finrank K (sevenPlaneMapBEp alg J).range = 9 := by
    have hJ_eq : J = {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}ᶜ := by
      dsimp [J]; rw [hG_eq]
    rw [hJ_eq]
    exact alg.seven_plane_mapB_range_eq_nine_ep F hF
  have hJ13 : Fintype.card J = 13 := by
    rw [Set.fintypeCard_eq_ncard]
    have hs := Set.ncard_add_ncard_compl G
    rw [hG8, Nat.card_eq_fintype_card, hl] at hs
    change 8 + J.ncard = 21 at hs; omega
  let S := (sevenPlaneMapBEp alg J).ker
  have hKB4 : finrank K S = 4 := by
    have hd := (sevenPlaneMapBEp alg J).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, hJ13, hB9] at hd
    change 9 + finrank K S = 13 at hd; omega
  have hT2 : finrank K (alg.toCoefficients.supportedTests G) = 2 :=
    alg.plane_supportedTests_dim_eq_two_of_card_eq_eight_ep hl F hF G hG8 hGF
  obtain ⟨hCold6, hT_le_Cold⟩ : finrank K (oldOutSubspaceEp x₀) = 6 ∧
      alg.toCoefficients.supportedTests G ≤ oldOutSubspaceEp x₀ := by
    have h := alg.seven_plane_old_output_subspace_le_ep F x₀ hx₀_ne hx₀_mem
    rwa [← hG_eq] at h
  let qMap : oldOutSubspaceEp x₀ →ₗ[K] (J → K) :=
    { toFun := fun C j => ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) * trace (alg.W j.1 * C.1)
      map_add' := fun _ _ => by ext j; simp [trace_add, mul_add]
      map_smul' := fun _ _ => by ext j; simp [trace_smul, smul_eq_mul]; ring }
  have hQ_le_E : qMap.range ≤ (sevenPlaneExtMapEEp alg α J).ker := by
    rintro _ ⟨C, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro y; ext r c
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.single c r (1 : K)
    have hBtr : ∀ M : Matrix (Fin 3) (Fin 3) K, trace (M * B) = M r c := fun M => by
      fin_cases r <;> fin_cases c <;>
        simp [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
    rw [← hBtr ((sevenPlaneExtMapEEp alg α J (qMap C)) y)]
    have he := congrArg (fun M => trace (M * C.1)) (alg.exact_formula (vecMulVec y x₀) B)
    have hlhs0 : trace ((B * vecMulVec y x₀) * C.1) = 0 := by
      have hm : (B * vecMulVec y x₀) * C.1 = vecMulVec (B *ᵥ y) (x₀ ᵥ* C.1) := by
        ext p q; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [hm, C.2]; simp [Matrix.trace, vecMulVec]
    rw [hlhs0, Coefficients.evaluate, Matrix.sum_mul, trace_sum] at he
    have hrest : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
        trace (((trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) • alg.W i) * C.1)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiG : i ∈ G := not_not.mp (Finset.mem_filter.mp hi).2
        rw [trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep, hx₀_U i hiG, zero_dotProduct]
        simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J), hrest, add_zero] at he
    have hsumJ : (∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B)) *
        trace (alg.W j.1 * C.1)) = 0 := by
      have hsub : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ J),
          (trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B)) * trace (alg.W i * C.1)) =
          ∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B)) *
            trace (alg.W j.1 * C.1) :=
        Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : J))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [← hsub]
      simpa [Matrix.smul_mul, trace_smul, smul_eq_mul] using he.symm
    have hEeq : trace (((sevenPlaneExtMapEEp alg α J (qMap C)) y) * B) =
        ∑ j : J, (trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B)) *
          trace (alg.W j.1 * C.1) := by
      simp only [sevenPlaneExtMapEEp, Fintype.linearCombination_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, Matrix.sum_mul, trace_sum]
      apply Finset.sum_congr rfl; intro j _
      change trace ((qMap C j • ((α j.1 ⬝ᵥ y) • alg.V j.1)) * B) = _
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, qMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hαj : α j.1 = (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U j.1) := if_pos j.2
      rw [hαj, smul_dotProduct, smul_eq_mul, trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep]
      calc ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀ * trace (alg.W j.1 * C.1)) *
            ((((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹ * ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y)) * trace (alg.V j.1 * B))
          = (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) * ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) *
              (((x₀ ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1)) := by ring
        _ = ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1) := by
            have hnz_j : (x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀ ≠ 0 := hy₀_nz j
            rw [mul_inv_cancel₀ hnz_j, one_mul]
    rw [hEeq, hsumJ]; simp
  have hker_q : qMap.ker.map (oldOutSubspaceEp x₀).subtype = alg.toCoefficients.supportedTests G := by
    ext C; constructor
    · rintro ⟨⟨C, hCold⟩, hk, rfl⟩; rw [Coefficients.mem_supportedTests]; intro j hjG
      exact (mul_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hk) ⟨j, hjG⟩)).resolve_left (hy₀_nz ⟨j, hjG⟩)
    · intro hC; refine ⟨⟨C, hT_le_Cold hC⟩, ?_, rfl⟩; ext j
      exact mul_eq_zero_of_right _ ((Coefficients.mem_supportedTests _ _ _).mp hC j.1 j.2)
  have hQ4 : finrank K qMap.range = 4 := by
    have hd := qMap.finrank_range_add_finrank_ker
    rw [← (oldOutSubspaceEp x₀).finrank_map_subtype_eq qMap.ker, hker_q, hT2, hCold6] at hd; omega
  have hker_le_B : (sevenPlaneExtMapEEp alg α J).ker ≤ S :=
    seven_plane_ext_kernel_le_B_kernel_ep alg α J y₀ hy₀
  have hq_eq_S : qMap.range = S :=
    Submodule.eq_of_le_of_finrank_eq (hQ_le_E.trans hker_le_B) (hQ4.trans hKB4.symm)
  have hE_eq_S : (sevenPlaneExtMapEEp alg α J).ker = S :=
    Submodule.eq_of_le_of_finrank_eq hker_le_B (by
      have h1 := Submodule.finrank_mono hQ_le_E
      have h2 := Submodule.finrank_mono hker_le_B
      omega)
  have hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOpEp (fun j : J => α j.1) y s ∈ S :=
    fun y s hs => (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker_ep alg α J s).mp (hE_eq_S.symm ▸ hs) y
  obtain ⟨G_idx, _, dirs, K_g, proj, hdirs_inj, hsupp, hproj_sum, hproj_self, hproj_orth⟩ :=
    seven_plane_diag_invariance_spectral_split_ep (fun j : J => α j.1) S hinv
  let Q_out := Module.Dual K S
  have hQout4 : finrank K Q_out = 4 := by rw [Subspace.dual_finrank_eq, hKB4]
  let Q_g : G_idx → Submodule K Q_out := fun g => ((K_g g).subtype.comp (proj g)).dualMap.range
  let proj_out : ∀ g : G_idx, Q_out →ₗ[K] Q_g g := fun g =>
    (((K_g g).subtype.comp (proj g)).dualMap).codRestrict (Q_g g) fun φ => ⟨φ, rfl⟩
  have hpsum : ∀ q : Q_out, (∑ g : G_idx, (proj_out g q : Q_out)) = q := fun q => LinearMap.ext fun s => by
    have hpo : ∀ x : G_idx, (proj_out x q : Q_out) s = q (proj x s).1 := fun _ => rfl
    rw [LinearMap.sum_apply]; simp_rw [hpo]; rw [← map_sum, hproj_sum s]
  have hpself : ∀ (g : G_idx) (y : Q_g g), proj_out g y.1 = y := fun g y => by
    obtain ⟨φ, hy⟩ := y.2; apply Subtype.ext; apply LinearMap.ext; intro s
    change y.1 (proj g s).1 = y.1 s; rw [← hy]
    change φ (proj g (proj g s).1).1 = φ (proj g s).1; rw [hproj_self g (proj g s)]
  have hporth : ∀ (g h : G_idx), g ≠ h → ∀ (y : Q_g h), proj_out g y.1 = 0 := fun g h hne y => by
    obtain ⟨φ, hy⟩ := y.2; apply Subtype.ext; apply LinearMap.ext; intro s
    change y.1 (proj g s).1 = 0; rw [← hy]
    change φ (proj h (proj g s).1).1 = 0; rw [hproj_orth h g hne.symm (proj g s), Submodule.coe_zero, map_zero]
  let qMap_cod : oldOutSubspaceEp x₀ →ₗ[K] S := qMap.codRestrict S fun C => hq_eq_S ▸ ⟨C, rfl⟩
  have hq_surj : Function.Surjective qMap_cod := fun s => by
    obtain ⟨C, hC⟩ := (hq_eq_S.symm ▸ s.2 : s.1 ∈ qMap.range); exact ⟨C, Subtype.ext hC⟩
  let bS := Module.finBasis K S
  choose C_b hC_b using fun k => hq_surj (bS k)
  let σ : S →ₗ[K] oldOutSubspaceEp x₀ := bS.constr K C_b
  have hqσ : qMap_cod.comp σ = LinearMap.id := bS.ext fun k => by simp [σ, hC_b k]
  have hZ_kill_T : ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z₁ = 0 := fun C hC => by
    have hlhs : C * vecMulVec z₁ (Pi.single (0 : Fin 3) (1 : K)) =
        vecMulVec (C *ᵥ z₁) (Pi.single (0 : Fin 3) (1 : K)) := by
      ext a b; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    have h0 : vecMulVec (C *ᵥ z₁) (Pi.single (0 : Fin 3) (1 : K)) =
        ∑ i : I, (trace (alg.V i * vecMulVec z₁ (Pi.single (0 : Fin 3) (1 : K))) *
          trace (alg.W i * C)) • alg.U i :=
      hlhs.symm.trans (alg.rotate.exact_formula (vecMulVec z₁ (Pi.single (0 : Fin 3) (1 : K))) C)
    have hrhs0 : (∑ i : I, (trace (alg.V i * vecMulVec z₁ (Pi.single 0 (1 : K))) *
        trace (alg.W i * C)) • alg.U i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        by_cases hiG : i ∈ G
        · rw [trace_mul_vecMulVec_ep, hV_kill_G i hiG, dotProduct_zero, zero_mul, zero_smul]
        · have hWi : trace (alg.W i * C) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hC i hiG
          rw [hWi, mul_zero, zero_smul]
    rw [hrhs0] at h0
    ext p
    simpa [vecMulVec, Pi.single_apply] using congrFun (congrFun h0 p) 0
  let P_map : (Fin 3 → K) →ₗ[K] Q_out :=
    { toFun := fun f =>
        { toFun := fun s => f ⬝ᵥ ((σ s).1 *ᵥ z₁)
          map_add' := fun _ _ => by rw [map_add, Submodule.coe_add, Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun _ _ => by rw [map_smul, Submodule.coe_smul, Matrix.smul_mulVec, dotProduct_smul]; rfl }
      map_add' := fun f₁ f₂ => LinearMap.ext fun s => add_dotProduct f₁ f₂ _
      map_smul' := fun r f => LinearMap.ext fun s => smul_dotProduct r f _ }
  have hP_qMap : ∀ (f : Fin 3 → K) (C : oldOutSubspaceEp x₀), P_map f (qMap_cod C) = f ⬝ᵥ (C.1 *ᵥ z₁) := fun f C => by
    have hdiff : C.1 - (σ (qMap_cod C)).1 ∈ alg.toCoefficients.supportedTests G := by
      rw [← hker_q]
      have hqm : qMap_cod (C - σ (qMap_cod C)) = 0 := by
        rw [map_sub, show qMap_cod (σ (qMap_cod C)) = qMap_cod C from LinearMap.congr_fun hqσ (qMap_cod C), sub_self]
      exact ⟨C - σ (qMap_cod C), LinearMap.mem_ker.mpr (congrArg Subtype.val hqm), rfl⟩
    have hkill := hZ_kill_T _ hdiff
    change f ⬝ᵥ ((σ (qMap_cod C)).1 *ᵥ z₁) = f ⬝ᵥ (C.1 *ᵥ z₁)
    rw [Matrix.sub_mulVec, sub_eq_zero] at hkill; rw [hkill]
  have hP_ker : P_map.ker = Submodule.span K {x₀} := by
    apply le_antisymm
    · intro f hf
      have hF_orth : f ∈ coordinateOrthogonal F := fun w hw => by
        have hwx : w ⬝ᵥ x₀ = 0 := hx₀_mem w hw
        obtain ⟨z_ex, hz_ex⟩ := exists_dotProduct_eq_one z₁ hz₁_ne
        let Cw : oldOutSubspaceEp x₀ := ⟨vecMulVec w z_ex, by
          ext c; simp [Matrix.vecMul, vecMulVec, dotProduct]; simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, show (∑ p, x₀ p * w p) = w ⬝ᵥ x₀ from by simp [dotProduct, mul_comm], hwx, zero_mul]⟩
        have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hf) (qMap_cod Cw); rw [hP_qMap] at h0
        have hCwz : Cw.1 *ᵥ z₁ = w := by
          ext r; simp only [Cw, Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct]; simp_rw [mul_assoc]
          rw [← Finset.mul_sum]; change w r * (z_ex ⬝ᵥ z₁) = w r; rw [hz_ex, mul_one]
        rw [hCwz, dotProduct_comm] at h0; exact h0
      rwa [← eq_span_singleton_of_mem_of_finrank_eq_one horthF hx₀_mem hx₀_ne]
    · rw [Submodule.span_le]; rintro x hx; rw [Set.mem_singleton_iff.mp hx]
      apply LinearMap.ext; intro s
      change x₀ ⬝ᵥ ((σ s).1 *ᵥ z₁) = 0
      rw [dotProduct_mulVec_eq_vecMul_ep, (σ s).2, zero_dotProduct]
  let P_out := P_map.range
  have hP2 : finrank K P_out = 2 := by
    have hd := P_map.finrank_range_add_finrank_ker
    rw [hP_ker, finrank_span_singleton hx₀_ne, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    change finrank K P_map.range = 2; omega
  let B_g : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K) := fun g =>
    Submodule.span K (Set.range fun j : {j : J // α j.1 = dirs g} => alg.V j.1.1)
  let r : G_idx → ℕ := fun g => finrank K (B_g g)
  let mapBg : ∀ g : G_idx, ({j : J // α j.1 = dirs g} → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K := fun g =>
    { toFun := fun x => ∑ j : {j : J // α j.1 = dirs g}, x j • alg.V j.1.1
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have hBg_rng : ∀ g, (mapBg g).range = B_g g := fun g => by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, by simp [mapBg]⟩
  have hKg_equiv : ∀ g : G_idx, (mapBg g).ker ≃ₗ[K] K_g g := fun g => by
    let incS : (mapBg g).ker →ₗ[K] S :=
      { toFun := fun x => ⟨fun j => if hj : α j.1 = dirs g then x.1 ⟨j, hj⟩ else 0, by
          rw [LinearMap.mem_ker]
          have hx0 : (∑ j : {j : J // α j.1 = dirs g}, x.1 j • alg.V j.1.1) = 0 :=
            LinearMap.mem_ker.mp x.2
          rw [sevenPlaneMapBEp, Fintype.linearCombination_apply]
          have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g),
              (if hj : α j.1 = dirs g then x.1 ⟨j, hj⟩ else 0) • alg.V j.1) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2, zero_smul]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g), h0_not, add_zero, ← hx0]
          exact Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
            (fun j hj => by simp [(Finset.mem_filter.mp hj).2])⟩
        map_add' := fun _ _ => Subtype.ext (funext fun _ => by dsimp; split_ifs <;> simp)
        map_smul' := fun _ _ => Subtype.ext (funext fun _ => by dsimp; split_ifs <;> simp) }
    let fKg : (mapBg g).ker →ₗ[K] K_g g := (proj g).comp incS
    refine LinearEquiv.ofBijective fKg ⟨fun x₁ x₂ heq => Subtype.ext (funext fun j => by
        have hval : ∀ x : (mapBg g).ker, ((fKg x).1 : J → K) j.1 = x.1 j := fun x => by
          have hs := congrFun (congrArg Subtype.val (hproj_sum (incS x))) j.1
          rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single g] at hs
          · dsimp [fKg]; rw [hs]; dsimp [incS]; simp [j.2]
          · intro h _ hne; exact hsupp h (proj h (incS x)) j.1 (fun he => hne (hdirs_inj (he.symm.trans j.2)))
          · intro hm; exact False.elim (hm (Finset.mem_univ g))
        rw [← hval x₁, ← hval x₂, heq]),
      fun y =>
        let x_y : (mapBg g).ker := ⟨fun j => (y.1 : J → K) j.1, by
          rw [LinearMap.mem_ker]
          have hy0 : (∑ j : J, (y.1 : J → K) j • alg.V j.1) = 0 := by
            simpa only [sevenPlaneMapBEp, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp y.1.2
          change (∑ j : {j : J // α j.1 = dirs g}, (y.1 : J → K) j.1 • alg.V j.1.1) = 0
          have hsub_y : (∑ j ∈ Finset.univ.filter (fun j : J => α j.1 = dirs g),
              (y.1 : J → K) j • alg.V j.1) =
              ∑ j : {j : J // α j.1 = dirs g}, (y.1 : J → K) j.1 • alg.V j.1.1 :=
            Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : J // α j.1 = dirs g}))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [← hsub_y]
          have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g),
              (y.1 : J → K) j • alg.V j.1) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hsupp g y j (Finset.mem_filter.mp hj).2, zero_smul]
          rw [← hy0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g), h0_not, add_zero]⟩
        ⟨x_y, by
          have hinc_eq : incS x_y = y.1 :=
            Subtype.ext (funext fun j => by
              dsimp [incS, x_y]; split_ifs with h <;> [rfl; exact (hsupp g y j h).symm])
          exact (congrArg (proj g) hinc_eq).trans (hproj_self g y)⟩⟩
  have hQg_dim : ∀ g, finrank K (Q_g g) = finrank K (K_g g) := fun g => by
    let evKg : Q_g g →ₗ[K] Module.Dual K (K_g g) :=
      { toFun := fun q => q.1.comp (K_g g).subtype
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    have hbij : Function.Bijective evKg :=
      ⟨fun q₁ q₂ heq => by
        obtain ⟨φ₁, h1⟩ := q₁.2; obtain ⟨φ₂, h2⟩ := q₂.2
        apply Subtype.ext; apply LinearMap.ext; intro s
        have hp := LinearMap.congr_fun heq (proj g s)
        dsimp [evKg, LinearMap.comp_apply, Submodule.coe_subtype] at hp
        rw [← h1, ← h2] at hp ⊢
        dsimp [LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        rwa [← hproj_self g (proj g s)],
       fun ψ => ⟨proj_out g (ψ.comp (proj g)), LinearMap.ext fun y => by
         change (ψ.comp (proj g)) ((K_g g).subtype (proj g y.1)) = ψ y
         simp [hproj_self g y]⟩⟩
    exact (LinearEquiv.ofBijective evKg hbij).finrank_eq.trans
      (pencil_dual_finrank K (K_g g))
  let g_set : G_idx → Set I := fun g => {i : I | ∃ hj : i ∈ J, α i = dirs g}
  have hg_disj : ∀ g₁ g₂, g₁ ≠ g₂ → Disjoint (g_set g₁) (g_set g₂) := fun g₁ g₂ hne =>
    Set.disjoint_left.mpr fun i ⟨_, h1⟩ ⟨_, h2⟩ => hne (hdirs_inj (h1.symm.trans h2))
  have hg_size : ∀ g, (g_set g).ncard = r g + finrank K (Q_g g) := fun g => by
    have hd := (mapBg g).finrank_range_add_finrank_ker
    rw [hBg_rng g, (hKg_equiv g).finrank_eq, ← hQg_dim g, Module.finrank_fintype_fun_eq_card] at hd
    have hbij_set : g_set g = Subtype.val '' ({j : J | α j.1 = dirs g} : Set J) := by
      ext i; constructor
      · rintro ⟨hj, hα⟩; exact ⟨⟨i, hj⟩, hα, rfl⟩
      · rintro ⟨⟨i, hj⟩, hα, rfl⟩; exact ⟨hj, hα⟩
    rw [hbij_set, Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.fintypeCard_eq_ncard]
    exact hd.symm
  have hB_direct : ∀ S_sub : Finset G_idx,
      (∑ g ∈ S_sub, r g) = finrank K ↥(⨆ g ∈ S_sub, B_g g) := by
    intro S_sub
    induction S_sub using Finset.induction_on with
    | empty =>
      have hb : (⨆ g ∈ (∅ : Finset G_idx), B_g g) = ⊥ := by simp
      rw [Finset.sum_empty, hb, finrank_bot]
    | @insert g₀ s hnot ih =>
      rw [Finset.sum_insert hnot, ih, Finset.iSup_insert]
      have hinf : B_g g₀ ⊓ (⨆ g ∈ s, B_g g) = ⊥ := by
        rw [eq_bot_iff]; rintro M ⟨hgM, hsM⟩
        obtain ⟨x₁, hx₁⟩ := (hBg_rng g₀).symm ▸ hgM
        have hex2 : ∃ x₂ : J → K, (∀ j : J, α j.1 = dirs g₀ → x₂ j = 0) ∧
            (∑ j : J, x₂ j • alg.V j.1) = M := by
          clear hgM hx₁
          -- direct induction over Submodule.mem of biSup
          have hsub_span : (⨆ g ∈ s, B_g g) ≤
              Submodule.span K (Set.range fun j : {j : J // α j.1 ≠ dirs g₀} => alg.V j.1.1) := by
            refine iSup₂_le fun g hgs => ?_
            dsimp [B_g]; rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            exact Submodule.subset_span ⟨⟨j.1, fun h0 => hnot (hdirs_inj (j.2.symm.trans h0) ▸ hgs)⟩, rfl⟩
          have hm' := hsub_span hsM
          clear hsM
          induction hm' using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨j, rfl⟩ := h
            exact ⟨Pi.single j.1 1, fun i hi => by
              simp [Pi.single_apply, show i ≠ j.1 from fun he => j.2 (he ▸ hi)], by simp⟩
          | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
          | add _ _ _ _ ih₁ ih₂ =>
            obtain ⟨y₁, hy₁, hs₁⟩ := ih₁; obtain ⟨y₂, hy₂, hs₂⟩ := ih₂
            exact ⟨y₁ + y₂, fun j hj => by simp [hy₁ j hj, hy₂ j hj],
              by simp [add_smul, Finset.sum_add_distrib, hs₁, hs₂]⟩
          | smul c _ _ ih₁ =>
            obtain ⟨y, hy, hs₁⟩ := ih₁
            exact ⟨c • y, fun j hj => by simp [hy j hj], by
              rw [← hs₁, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [smul_smul]⟩
        obtain ⟨x₂, hx₂_0, hx₂_sum⟩ := hex2
        let x_tot : J → K := fun j => (if h : α j.1 = dirs g₀ then x₁ ⟨j, h⟩ else 0) - x₂ j
        have hx_S : x_tot ∈ S := by
          rw [LinearMap.mem_ker]
          simp only [sevenPlaneMapBEp, Fintype.linearCombination_apply, x_tot, sub_smul,
            Finset.sum_sub_distrib, hx₂_sum]
          have heq : (∑ j : J, (if h : α j.1 = dirs g₀ then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = M := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g₀)]
            have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g₀),
                (if h : α j.1 = dirs g₀ then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = 0 :=
              Finset.sum_eq_zero fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2, zero_smul]
            rw [h0_not, add_zero, ← hx₁]
            exact Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
              (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          rw [heq, sub_self]
        have hx1_eq : ∀ j : {j : J // α j.1 = dirs g₀},
            x₁ j = ((proj g₀ ⟨x_tot, hx_S⟩).1 : J → K) j.1 := fun j => by
          have hp_sum := congrFun (congrArg Subtype.val (hproj_sum ⟨x_tot, hx_S⟩)) j.1
          rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single g₀] at hp_sum
          · rw [hp_sum]; simp [x_tot, j.2, hx₂_0 j.1 j.2]
          · intro h _ hne; exact hsupp h (proj h ⟨x_tot, hx_S⟩) j.1 (fun he => hne (hdirs_inj (he.symm.trans j.2)))
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hsum_V : (∑ j : J, ((proj g₀ ⟨x_tot, hx_S⟩).1 : J → K) j • alg.V j.1) = 0 := by
          simpa only [sevenPlaneMapBEp, Fintype.linearCombination_apply] using
            LinearMap.mem_ker.mp (proj g₀ ⟨x_tot, hx_S⟩).1.2
        rw [Submodule.mem_bot, ← hx₁]; change (∑ j, x₁ j • alg.V j.1.1) = 0; rw [← hsum_V]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g₀)]
        have hrest0 : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g₀),
            ((proj g₀ ⟨x_tot, hx_S⟩).1 : J → K) j • alg.V j.1) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hsupp g₀ (proj g₀ ⟨x_tot, hx_S⟩) j (Finset.mem_filter.mp hj).2, zero_smul]
        rw [hrest0, add_zero]
        exact (Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
          (fun j hj => by rw [← hx1_eq ⟨j, (Finset.mem_filter.mp hj).2⟩])).symm
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (B_g g₀) (⨆ g ∈ s, B_g g)
      rw [hinf, finrank_bot, add_zero] at hsup
      exact hsup.symm
  have hr_sum : (∑ g : G_idx, r g) ≤ 9 := by
    rw [hB_direct Finset.univ]
    exact (Submodule.finrank_le _).trans (by
      rw [Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one])
  have hr_le3 : ∀ g : G_idx, r g ≤ 3 := fun g => by
    by_cases hne : ∃ j : J, α j.1 = dirs g
    · obtain ⟨j₀, hj₀⟩ := hne
      let B_notg : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
        Submodule.span K (Set.range fun j : {j : J // α j.1 ≠ dirs g} => alg.V j.1.1)
      have hdir : B_g g ⊓ B_notg = ⊥ := by
        rw [eq_bot_iff]; rintro M ⟨hgM, hngM⟩
        obtain ⟨x₁, hx₁⟩ := (hBg_rng g).symm ▸ hgM
        have hex2 : ∃ x₂ : J → K, (∀ j, α j.1 = dirs g → x₂ j = 0) ∧ (∑ j : J, x₂ j • alg.V j.1) = M := by
          clear hgM hx₁; induction hngM using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨j, rfl⟩ := h
            exact ⟨Pi.single j.1 1, fun i hi => by
              simp [Pi.single_apply, show i ≠ j.1 from fun he => j.2 (he ▸ hi)], by simp⟩
          | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
          | add _ _ _ _ ih₁ ih₂ =>
            obtain ⟨y₁, hy₁, hs₁⟩ := ih₁; obtain ⟨y₂, hy₂, hs₂⟩ := ih₂
            exact ⟨y₁ + y₂, fun j hj => by simp [hy₁ j hj, hy₂ j hj],
              by simp [add_smul, Finset.sum_add_distrib, hs₁, hs₂]⟩
          | smul c _ _ ih =>
            obtain ⟨y, hy, hs⟩ := ih
            exact ⟨c • y, fun j hj => by simp [hy j hj], by
              rw [← hs, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [smul_smul]⟩
        obtain ⟨x₂, hx₂_0, hx₂_sum⟩ := hex2
        let x_tot : J → K := fun j => (if h : α j.1 = dirs g then x₁ ⟨j, h⟩ else 0) - x₂ j
        have hx_ker : x_tot ∈ S := by
          rw [LinearMap.mem_ker]
          simp only [sevenPlaneMapBEp, Fintype.linearCombination_apply, x_tot, sub_smul,
            Finset.sum_sub_distrib, hx₂_sum]
          have heq : (∑ j : J, (if h : α j.1 = dirs g then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = M := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g)]
            have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g),
                (if h : α j.1 = dirs g then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = 0 :=
              Finset.sum_eq_zero fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2, zero_smul]
            rw [h0_not, add_zero, ← hx₁]
            exact Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
              (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          rw [heq, sub_self]
        have h0 : ∀ j : {j : J // α j.1 = dirs g},
            x₁ j = ((proj g ⟨x_tot, hx_ker⟩).1 : J → K) j.1 := fun j => by
          have hp_sum := congrFun (congrArg Subtype.val (hproj_sum ⟨x_tot, hx_ker⟩)) j.1
          rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single g] at hp_sum
          · rw [hp_sum]; simp [x_tot, j.2, hx₂_0 j.1 j.2]
          · intro h _ hne; exact hsupp h (proj h ⟨x_tot, hx_ker⟩) j.1 (fun hh => hne (hdirs_inj (hh.symm.trans j.2)))
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hsum_V : (∑ j : J, ((proj g ⟨x_tot, hx_ker⟩).1 : J → K) j • alg.V j.1) = 0 := by
          simpa only [sevenPlaneMapBEp, Fintype.linearCombination_apply] using
            LinearMap.mem_ker.mp (proj g ⟨x_tot, hx_ker⟩).1.2
        rw [Submodule.mem_bot, ← hx₁]; change (∑ j, x₁ j • alg.V j.1.1) = 0; rw [← hsum_V]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g)]
        have hrest0 : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g),
            ((proj g ⟨x_tot, hx_ker⟩).1 : J → K) j • alg.V j.1) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hsupp g (proj g ⟨x_tot, hx_ker⟩) j (Finset.mem_filter.mp hj).2, zero_smul]
        rw [hrest0, add_zero]
        exact (Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
          (fun j hj => by rw [← h0 ⟨j, (Finset.mem_filter.mp hj).2⟩])).symm
      have hsup_top : B_g g ⊔ B_notg = ⊤ := by
        rw [eq_top_iff]; intro M _
        have htop : (sevenPlaneMapBEp alg J).range = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [hB9, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one])
        obtain ⟨x, rfl⟩ := (htop ▸ Submodule.mem_top : M ∈ (sevenPlaneMapBEp alg J).range)
        rw [sevenPlaneMapBEp, Fintype.linearCombination_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g)]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.sum_mem _ fun j hj =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩)))
          (Submodule.mem_sup_right (Submodule.sum_mem _ fun j hj =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩)))
      have hcpl : IsCompl (B_g g) B_notg := ⟨disjoint_iff.mpr hdir, codisjoint_iff.mpr hsup_top⟩
      let P_proj : Matrix (Fin 3) (Fin 3) K →ₗ[K] B_g g := (B_g g).projectionOnto B_notg hcpl
      have hPg_kill : ∀ w : Fin 3 → K, dirs g ⬝ᵥ w = 0 → ∀ z : Fin 3 → K, P_proj (vecMulVec w z) = 0 := fun w hw z => by
        have hmem_notg : vecMulVec w z ∈ B_notg := by
          by_contra hnot
          let bQ := Module.finBasis K (Matrix (Fin 3) (Fin 3) K ⧸ B_notg)
          have hqn0 : B_notg.mkQ (vecMulVec w z) ≠ 0 := fun hq => hnot ((Submodule.Quotient.mk_eq_zero B_notg).mp hq)
          obtain ⟨k₀, hk₀⟩ : ∃ k₀, bQ.repr (B_notg.mkQ (vecMulVec w z)) k₀ ≠ 0 := by
            by_contra! h0; exact hqn0 (bQ.repr.injective (by ext k; exact (h0 k).trans (by simp)))
          obtain ⟨B_t, hBt⟩ := trace_repr_ep ((bQ.coord k₀).comp B_notg.mkQ)
          have hB_notg0 : ∀ j : J, α j.1 ≠ dirs g → trace (alg.V j.1 * B_t) = 0 := fun j hj => by
            rw [trace_mul_comm, ← hBt]
            change bQ.coord k₀ (B_notg.mkQ ((fun x : {x : J // α x.1 ≠ dirs g} => alg.V x.1.1) ⟨j, hj⟩)) = 0
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B_notg).mpr (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩), map_zero]
          have hB_w0 : B_t * vecMulVec w x₀ = 0 := by
            rw [alg.exact_formula (vecMulVec w x₀) B_t]; apply Finset.sum_eq_zero; intro i _
            by_cases hiG : i ∈ G
            · rw [trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep, hx₀_U i hiG, zero_dotProduct, zero_mul, zero_smul]
            · by_cases hig : α i = dirs g
              · have hαi : α i = (((x₀ ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x₀ ᵥ* alg.U i) := if_pos hiG
                have hxU : x₀ ᵥ* alg.U i = ((x₀ ᵥ* alg.U i) ⬝ᵥ y₀) • dirs g := by
                  have hnz_i : (x₀ ᵥ* alg.U i) ⬝ᵥ y₀ ≠ 0 := hy₀_nz ⟨i, hiG⟩
                  rw [← hig, hαi, smul_smul, mul_inv_cancel₀ hnz_i, one_smul]
                rw [trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep, hxU, smul_dotProduct, smul_eq_mul, hw, mul_zero, zero_mul, zero_smul]
              · simp [hB_notg0 ⟨i, hiG⟩ hig]
          have hBt_w : B_t *ᵥ w = 0 := by
            obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx₀_ne; ext r₀
            have hrc := congrFun (congrFun hB_w0 r₀) c₀
            have hm : (B_t * vecMulVec w x₀) r₀ c₀ = (B_t *ᵥ w) r₀ * x₀ c₀ := by
              simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hm] at hrc; exact (mul_eq_zero.mp hrc).resolve_right hc₀
          apply hk₀; change ((bQ.coord k₀).comp B_notg.mkQ) (vecMulVec w z) = 0
          rw [hBt, trace_mul_vecMulVec_ep, hBt_w, dotProduct_zero]
        exact (B_g g).projectionOnto_apply_right hcpl ⟨vecMulVec w z, hmem_notg⟩
      let zMap : (Fin 3 → K) →ₗ[K] B_g g :=
        { toFun := fun z => P_proj (vecMulVec y₀ z)
          map_add' := fun z₁ z₂ => by
            rw [show vecMulVec y₀ (z₁ + z₂) = vecMulVec y₀ z₁ + vecMulVec y₀ z₂ from by
              ext a b; simp [vecMulVec, mul_add], map_add]
          map_smul' := fun c z => by
            rw [show vecMulVec y₀ (c • z) = c • vecMulVec y₀ z from by
              ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm], map_smul]; rfl }
      have hrng_eq : B_g g ≤ zMap.range.map (B_g g).subtype := by
        rintro M hM
        have hM_dec : M = ∑ a : Fin 3, ∑ b : Fin 3, M a b • vecMulVec (Pi.single a 1) (Pi.single b 1) := by
          ext a b; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Pi.single_apply]
        have hPM : P_proj M = ⟨M, hM⟩ := (B_g g).projectionOnto_apply_left hcpl ⟨M, hM⟩
        have hMz : P_proj M ∈ zMap.range := by
          rw [hM_dec]; simp only [map_sum, map_smul]
          apply Submodule.sum_mem; intro a _; apply Submodule.sum_mem; intro b _
          apply Submodule.smul_mem
          let w := Pi.single a (1 : K) - (dirs g ⬝ᵥ Pi.single a 1) • y₀
          have hw_dot : dirs g ⬝ᵥ w = 0 := by
            have hg1 : dirs g ⬝ᵥ y₀ = 1 := by rw [← hj₀]; exact hy₀ j₀.1 j₀.2
            simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hg1]
          have hsplit : vecMulVec (Pi.single a 1) (Pi.single b 1) =
              vecMulVec w (Pi.single b 1) + (dirs g ⬝ᵥ Pi.single a 1) • vecMulVec y₀ (Pi.single b 1) := by
            ext p q; simp [w, vecMulVec, sub_mul, add_mul]; ring
          rw [hsplit, map_add, map_smul, hPg_kill w hw_dot, zero_add]
          exact Submodule.smul_mem _ _ ⟨Pi.single b 1, rfl⟩
        rw [hPM] at hMz; exact ⟨⟨M, hM⟩, hMz, rfl⟩
      have hfin := Submodule.finrank_mono hrng_eq; rw [Submodule.finrank_map_subtype_eq] at hfin
      exact hfin.trans (zMap.finrank_range_le.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
    · push Not at hne
      have hbot : B_g g = ⊥ := by
        dsimp [B_g]; rw [Submodule.span_eq_bot]; rintro _ ⟨j, rfl⟩; exact False.elim (hne j.1 j.2)
      dsimp [r]; rw [hbot, finrank_bot]; omega
  have hslice_z1 : ∀ (g : G_idx) (C : Matrix (Fin 3) (Fin 3) K),
      (∀ j : J, α j.1 ≠ dirs g → trace (alg.W j.1 * C) = 0) →
      ∀ (A : Matrix (Fin 3) (Fin 3) K) (c : Fin 3),
        (A *ᵥ (C *ᵥ z₁)) c = ∑ j : {j : J // α j.1 = dirs g},
          (trace (alg.U j.1.1 * A) * trace (alg.W j.1.1 * C)) * (alg.V j.1.1 *ᵥ z₁) c := by
    intro g C hvan A c
    have he := congrArg (fun M => trace (M * C)) (alg.exact_formula A (vecMulVec z₁ (Pi.single c 1)))
    have hlhs : trace ((vecMulVec z₁ (Pi.single c 1) * A) * C) = (A *ᵥ (C *ᵥ z₁)) c := by
      rw [trace_mul_comm _ C, ← Matrix.mul_assoc C,
        show C * vecMulVec z₁ (Pi.single c 1) = vecMulVec (C *ᵥ z₁) (Pi.single c 1) from by
          ext a b; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc],
        trace_vecMulVec_mul_ep, single_dotProduct, one_mul]
    rw [hlhs, Coefficients.evaluate, Matrix.sum_mul, trace_sum] at he
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J ∧ α i = dirs g)] at he
    have hrest0 : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ (i ∈ J ∧ α i = dirs g)),
        trace (((trace (alg.U i * A) * trace (alg.V i * vecMulVec z₁ (Pi.single c 1))) • alg.W i) * C)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hn := (Finset.mem_filter.mp hi).2
        by_cases hiG : i ∈ G
        · rw [trace_mul_vecMulVec_ep, hV_kill_G i hiG, dotProduct_zero]; simp
        · have hiJ : i ∈ J := hiG
          simp [trace_smul, hvan ⟨i, hiJ⟩ (fun h => hn ⟨hiJ, h⟩)]
    rw [hrest0, add_zero] at he; rw [he]; symm
    refine Finset.sum_bij (fun j _ => j.1.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1.2, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun x hx => ⟨⟨⟨x, (Finset.mem_filter.mp hx).2.1⟩, (Finset.mem_filter.mp hx).2.2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => ?_
    rw [trace_mul_vecMulVec_ep, single_dotProduct, one_mul]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]; ring
  have hP_nonvanish : ∀ g : G_idx, P_out.map (proj_out g) ≠ ⊥ → r g = 3 ∧ finrank K (Q_g g) = 1 := fun g hPne => by
    have hex_τ : ∃ (s : S) (f : Fin 3 → K), P_map f (proj g s).1 ≠ 0 := by
      by_contra! h0; apply hPne; rw [eq_bot_iff]; rintro _ ⟨q, ⟨f, rfl⟩, rfl⟩
      rw [Submodule.mem_bot]; apply Subtype.ext; apply LinearMap.ext; intro s; exact h0 s f
    obtain ⟨s₀, f₀, hf₀⟩ := hex_τ
    let τ := proj g s₀
    let C_τ := σ τ.1
    have hCτ_q : qMap_cod C_τ = τ.1 := LinearMap.congr_fun hqσ τ.1
    have hwτ_ne : C_τ.1 *ᵥ z₁ ≠ 0 := fun hw => hf₀ (by
      have h1 := hP_qMap f₀ C_τ; rw [hCτ_q, hw, dotProduct_zero] at h1; exact h1)
    have hτ_van : ∀ j : J, α j.1 ≠ dirs g → trace (alg.W j.1 * C_τ.1) = 0 := fun j hj => by
      have h1 : (qMap_cod C_τ).1 j = 0 := by rw [hCτ_q]; exact hsupp g τ j hj
      exact (mul_eq_zero.mp h1).resolve_left (hy₀_nz j)
    let colZMap : B_g g →ₗ[K] (Fin 3 → K) :=
      { toFun := fun M => M.1 *ᵥ z₁
        map_add' := fun _ _ => Matrix.add_mulVec _ _ _
        map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
    have hcolZ_surj : Function.Surjective colZMap := fun a => by
      obtain ⟨w_star, hw_star⟩ := exists_dotProduct_eq_one (C_τ.1 *ᵥ z₁) hwτ_ne
      let M_a : Matrix (Fin 3) (Fin 3) K := ∑ j : {j : J // α j.1 = dirs g},
        (trace (alg.U j.1.1 * vecMulVec a w_star) * trace (alg.W j.1.1 * C_τ.1)) • alg.V j.1.1
      refine ⟨⟨M_a, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩, ?_⟩
      ext c; change (M_a *ᵥ z₁) c = a c
      simp only [M_a, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hslice_z1 g C_τ.1 hτ_van (vecMulVec a w_star) c]
      simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, mul_assoc, ← Finset.mul_sum]
      have hdot : (∑ i : Fin 3, w_star i * ∑ x : Fin 3, C_τ.1 i x * z₁ x) = 1 := hw_star
      rw [hdot, mul_one]
    have hrg3 : r g = 3 := by
      have h3 := LinearMap.finrank_le_finrank_of_surjective hcolZ_surj
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
      have := hr_le3 g; dsimp [r] at *; omega
    have hcolZ_bij : Function.Bijective colZMap :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by change r g = _; rw [hrg3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])).mpr hcolZ_surj,
       hcolZ_surj⟩
    let resP : K_g g →ₗ[K] Module.Dual K P_out :=
      { toFun := fun τ' => { toFun := fun p => p.1 τ'.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        map_add' := fun _ _ => LinearMap.ext fun _ => by simp
        map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
    have hresP_inj : Function.Injective resP := by
      refine pencil_kernel_injective K (K_g g) (Module.Dual K P_out) resP ?_
      intro τ' hker
      let C' := σ τ'.1
      have hC'_q : qMap_cod C' = τ'.1 := LinearMap.congr_fun hqσ τ'.1
      have hC'_z : C'.1 *ᵥ z₁ = 0 := by
        by_contra hne; obtain ⟨f, hf⟩ := exists_dotProduct_eq_one (C'.1 *ᵥ z₁) hne
        have hp0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨P_map f, ⟨f, rfl⟩⟩
        change P_map f τ'.1 = 0 at hp0; rw [← hC'_q, hP_qMap, hf] at hp0; exact one_ne_zero hp0
      have hτ'_van : ∀ j : J, α j.1 ≠ dirs g → trace (alg.W j.1 * C'.1) = 0 := fun j hj => by
        have h1 : (qMap_cod C').1 j = 0 := by rw [hC'_q]; exact hsupp g τ' j hj
        exact (mul_eq_zero.mp h1).resolve_left (hy₀_nz j)
      have hMA0 : ∀ A : Matrix (Fin 3) (Fin 3) K,
          (∑ j : {j : J // α j.1 = dirs g},
            (trace (alg.U j.1.1 * A) * trace (alg.W j.1.1 * C'.1)) • alg.V j.1.1) = 0 := fun A => by
        let M_A := ∑ j : {j : J // α j.1 = dirs g},
          (trace (alg.U j.1.1 * A) * trace (alg.W j.1.1 * C'.1)) • alg.V j.1.1
        have hMa_mem : M_A ∈ B_g g :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hMz0 : M_A *ᵥ z₁ = 0 := by
          ext c; simp only [M_A, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hslice_z1 g C'.1 hτ'_van A c, hC'_z, Matrix.mulVec_zero, Pi.zero_apply]
        exact congrArg Subtype.val (hcolZ_bij.1 (show colZMap ⟨M_A, hMa_mem⟩ = colZMap 0 from by
          change M_A *ᵥ z₁ = 0 *ᵥ z₁; rw [hMz0, Matrix.zero_mulVec]))
      have hτ'_0 : ∀ j : J, α j.1 = dirs g → trace (alg.W j.1 * C'.1) = 0 := fun j hj => by
        by_contra hnz
        let μ : I → K := fun i => if i ∈ J ∧ α i = dirs g then trace (alg.W i * C'.1) else 0
        have hsum0 : ∀ A B : Matrix (Fin 3) (Fin 3) K,
            (∑ i : I, μ i * (trace (alg.U i * A) * trace (alg.V i * B))) = 0 := fun A B => by
          have hm := congrArg (fun M => trace (M * B)) (hMA0 A)
          rw [Matrix.sum_mul, trace_sum, Matrix.zero_mul, trace_zero] at hm
          have h0_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ (i ∈ J ∧ α i = dirs g)),
              μ i * (trace (alg.U i * A) * trace (alg.V i * B))) = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [μ, (Finset.mem_filter.mp hi).2]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J ∧ α i = dirs g), h0_not, add_zero, ← hm]
          exact Finset.sum_bij (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2.1⟩, (Finset.mem_filter.mp hi).2.2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg (fun z : {j : J // α j.1 = dirs g} => z.1.1) h)
            (fun y _ => ⟨y.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2⟩, rfl⟩)
            (fun i hi => by have hmem := (Finset.mem_filter.mp hi).2; simp only [μ, if_pos hmem, Matrix.smul_mul, trace_smul, smul_eq_mul]; ring)
        exact pair_col_elim_false_ep alg hl μ j.1 (by simp [μ, j.2, hj, hnz]) hsum0
      apply Subtype.ext; apply Subtype.ext; ext j
      by_cases hj : α j.1 = dirs g
      · have hq0 : (qMap_cod C').1 j = 0 := by
          change ((x₀ ᵥ* alg.U j.1) ⬝ᵥ y₀) * trace (alg.W j.1 * C'.1) = 0
          rw [hτ'_0 j hj, mul_zero]
        rwa [hC'_q] at hq0
      · exact hsupp g τ' j hj
    have hKg_pos : 1 ≤ finrank K (K_g g) := Nat.pos_of_ne_zero fun hz =>
      hf₀ (by
        have h0 : (τ : S) = 0 := (Submodule.finrank_eq_zero.mp hz ▸ Submodule.mem_bot K).mp τ.2
        change P_map f₀ (τ : S) = 0; rw [h0]; simp)
    have hKg_le2 : finrank K (K_g g) ≤ 2 := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hresP_inj
      exact h1.trans_eq ((pencil_dual_finrank K P_out).trans hP2)
    have hKg_ne2 : finrank K (K_g g) ≠ 2 := fun h2 => by
      have hcard5 : Fintype.card {j : J // α j.1 = dirs g} = 5 := by
        have hd := (mapBg g).finrank_range_add_finrank_ker
        rw [hBg_rng g, (hKg_equiv g).finrank_eq, h2, Module.finrank_fintype_fun_eq_card] at hd
        dsimp [r] at hrg3; omega
      let bK := pencil_fin_basis K (K_g g) h2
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
      obtain ⟨U_w, hUw0, hUw1⟩ := exists_unit_cols_from_pair_ep (wK 0) (wK 1) hwK_li
      let eval2 : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 2 × Fin 3 → K) :=
        { toFun := fun A kr => (A *ᵥ wK kr.1) kr.2
          map_add' := fun _ _ => funext fun _ => by simp [Matrix.add_mulVec]
          map_smul' := fun _ _ => funext fun _ => by simp [Matrix.smul_mulVec] }
      have hev_surj : Function.Surjective eval2 := fun y => by
        let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r₀ c₀ => match c₀.1 with | 0 => y (0, r₀) | 1 => y (1, r₀) | _ => 0
        refine ⟨M * (↑(U_w⁻¹) : Matrix (Fin 3) (Fin 3) K), funext fun ⟨k, r₀⟩ => ?_⟩
        have hUw_col : wK k = (↑U_w : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single ⟨k.1, by omega⟩ (1 : K) := by
          ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          fin_cases k <;> [exact (congrFun hUw0 i).symm; exact (congrFun hUw1 i).symm]
        change ((M * (↑(U_w⁻¹) : Matrix (Fin 3) (Fin 3) K)) *ᵥ wK k) r₀ = y (k, r₀)
        rw [hUw_col, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
        fin_cases k <;> simp [M, Matrix.mulVec, dotProduct, Pi.single_apply]
      let fact : Matrix (Fin 3) (Fin 3) K →ₗ[K] ({j : J // α j.1 = dirs g} → K) :=
        { toFun := fun A j => trace (alg.U j.1.1 * A)
          map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
          map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
      let post : ({j : J // α j.1 = dirs g} → K) →ₗ[K] (Fin 2 × Fin 3 → K) :=
        { toFun := fun x kr => ∑ j : {j : J // α j.1 = dirs g},
            x j * ((alg.V j.1.1 *ᵥ z₁) kr.2 * trace (alg.W j.1.1 * (σ (bK kr.1).1).1))
          map_add' := fun _ _ => funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => funext fun _ => by
            simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
      have hev_fac : eval2 = post.comp fact := LinearMap.ext fun A => funext fun ⟨k, r₀⟩ => by
        have hvan : ∀ j : J, α j.1 ≠ dirs g → trace (alg.W j.1 * (σ (bK k).1).1) = 0 := fun j hj => by
          have hσk : qMap_cod (σ (bK k).1) = (bK k).1 := LinearMap.congr_fun hqσ (bK k).1
          have h1 : (qMap_cod (σ (bK k).1)).1 j = 0 := by rw [hσk]; exact hsupp g (bK k) j hj
          exact (mul_eq_zero.mp h1).resolve_left (hy₀_nz j)
        exact (hslice_z1 g (σ (bK k).1).1 hvan A r₀).trans
          (Finset.sum_congr rfl fun j _ => by dsimp [fact]; ring)
      have hfr : finrank K eval2.range = 6 := by
        rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hle := Submodule.finrank_mono (show eval2.range ≤ post.range from by
        rw [hev_fac]; rintro _ ⟨x, rfl⟩; exact ⟨fact x, rfl⟩)
      have hle5 : finrank K post.range ≤ 5 := post.finrank_range_le.trans (by
        rw [Module.finrank_fintype_fun_eq_card, hcard5])
      omega
    exact ⟨hrg3, by rw [hQg_dim g]; omega⟩
  have hP_vanish_r : ∀ g : G_idx, P_out.map (proj_out g) = ⊥ → 0 < finrank K (Q_g g) → 1 ≤ r g := fun g _ hdpos => by
    rw [hQg_dim g] at hdpos
    obtain ⟨τ, hτ_mem, hτ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show K_g g ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hdpos; omega)
    have hex_j : ∃ j : J, α j.1 = dirs g ∧ (τ : J → K) j ≠ 0 := by
      by_contra! hall
      apply hτ_ne; apply Subtype.ext; ext j
      by_cases hj : α j.1 = dirs g
      · exact hall j hj
      · exact hsupp g ⟨τ, hτ_mem⟩ j hj
    obtain ⟨j₀, hj₀, hτj₀⟩ := hex_j
    have hVj₀ : alg.V j₀.1 ≠ 0 := fun hV0 => by
      let μ : I → K := fun i => if i = j₀.1 then 1 else 0
      exact pair_col_elim_false_ep alg hl μ j₀.1 (by simp [μ]) fun A B => by
        rw [Finset.sum_eq_single j₀.1 (fun i _ hne => by simp [μ, hne]) (fun hm => False.elim (hm (Finset.mem_univ _)))]
        simp [μ, hV0]
    have hne_bot : B_g g ≠ ⊥ := fun hb =>
      hVj₀ ((Submodule.mem_bot K).mp (hb ▸ Submodule.subset_span ⟨⟨j₀, hj₀⟩, rfl⟩))
    exact Nat.pos_of_ne_zero fun hz => hne_bot (Submodule.finrank_eq_zero.mp hz)
  let C_cross : Set I := {i : I | alg.W i ∈ crossSubspaceEp x₀ z₁}
  have hcross7 : C_cross.ncard ≤ 7 :=
    cross_subspace_capacity_le_seven_ep alg hl x₀ z₁ hx₀_ne hz₁_ne
  let c_out : J → Q_out := fun j => { toFun := fun s => s.1 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hc_mem : ∀ (j : J) (g : G_idx), α j.1 = dirs g → c_out j ∈ Q_g g := fun j g hjg =>
    ⟨c_out j, LinearMap.ext fun s => by
      dsimp [c_out]
      have hs := congrArg (fun x : S => x.1 j) (hproj_sum s).symm
      rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single g] at hs
      · exact hs.symm
      · intro h _ hne; exact hsupp h (proj h s) j (fun he => hne (hdirs_inj (he.symm.trans hjg)))
      · intro hm; exact False.elim (hm (Finset.mem_univ _))⟩
  -- Let's apply the exact `P_act.card ∈ {2, 3}` argument directly with `P_out = ⨆ g ∈ P_act, Q_g g`!
  let P_act := Finset.univ.filter (fun g : G_idx => P_out.map (proj_out g) ≠ ⊥)
  have hP_le : P_out ≤ ⨆ g ∈ P_act, Q_g g := fun p hp => by
    rw [← hpsum p]; apply Submodule.sum_mem; intro g _
    by_cases hg : g ∈ P_act
    · exact (le_biSup Q_g hg) (proj_out g p).2
    · have hp0 : P_out.map (proj_out g) = ⊥ := by simpa [P_act] using hg
      have hm : proj_out g p ∈ P_out.map (proj_out g) := ⟨p, hp, rfl⟩
      rw [hp0, Submodule.mem_bot] at hm; rw [congrArg Subtype.val hm]; exact Submodule.zero_mem _
  have hSup_le : finrank K ↥(⨆ g ∈ P_act, Q_g g) ≤ P_act.card := by
    have hbi : (⨆ g ∈ P_act, Q_g g) = ⨆ g : P_act, Q_g g.1 :=
      le_antisymm (iSup₂_le fun g hg => le_iSup (fun x : P_act => Q_g x.1) ⟨g, hg⟩)
        (iSup_le fun g => le_biSup Q_g g.2)
    rw [hbi]
    let sSum : (∀ g : P_act, Q_g g.1) →ₗ[K] Q_out :=
      { toFun := fun y => ∑ g : P_act, (y g : Q_out)
        map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum] }
    have hrng : (⨆ g : P_act, Q_g g.1) ≤ sSum.range := iSup_le fun g v hv =>
      ⟨fun s => if hs : s = g then ⟨v, hs ▸ hv⟩ else 0, by
        change (∑ s : P_act, (((if hs : s = g then (⟨v, hs ▸ hv⟩ : Q_g s.1) else 0) : Q_g s.1) : Q_out)) = v
        rw [Finset.sum_eq_single g (fun s _ hsg => by simp [hsg]) (fun hm => False.elim (hm (Finset.mem_univ g)))]
        simp⟩
    have h1 := (Submodule.finrank_mono hrng).trans sSum.finrank_range_le
    rw [pencil_pi_finrank K P_act (fun g => Q_g g.1)] at h1
    have h2 : (∑ g : P_act, finrank K (Q_g g.1)) = P_act.card := by
      have heq : (∑ g : P_act, finrank K (Q_g g.1)) = ∑ _g : P_act, 1 :=
        Finset.sum_congr rfl fun g _ => (hP_nonvanish g.1 (Finset.mem_filter.mp g.2).2).2
      rw [heq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe]
    exact h1.trans h2.le
  have hP_ge2 : 2 ≤ P_act.card := by have := Submodule.finrank_mono hP_le; omega
  have hr_Pact : 3 * P_act.card ≤ ∑ g : G_idx, r g := by
    have h1 := Finset.sum_le_sum_of_subset (f := r) (Finset.subset_univ P_act)
    have h2 : (∑ _g ∈ P_act, 3) ≤ ∑ g ∈ P_act, r g :=
      Finset.sum_le_sum fun g hg => (hP_nonvanish g (Finset.mem_filter.mp hg).2).1.ge
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2; exact h2.trans h1
  have hd_sum : (∑ g : G_idx, finrank K (Q_g g)) = 4 := by
    let splitQ : Q_out →ₗ[K] (∀ g : G_idx, Q_g g) := LinearMap.pi proj_out
    have hbij : Function.Bijective splitQ :=
      ⟨fun q₁ q₂ heq => by
        rw [← hpsum q₁, ← hpsum q₂]
        exact Finset.sum_congr rfl fun g _ => congrArg Subtype.val (congrFun heq g),
       fun y => ⟨∑ h : G_idx, (y h : Q_out), by
        funext g; apply Subtype.ext; simp only [splitQ, LinearMap.pi_apply, map_sum, Submodule.coe_sum]
        rw [Finset.sum_eq_single g (fun h _ hne => by rw [hporth g h hne.symm (y h)]; rfl)
          (fun hm => False.elim (hm (Finset.mem_univ g)))]
        exact congrArg Subtype.val (hpself g (y g))⟩⟩
    have heq := (LinearEquiv.ofBijective splitQ hbij).finrank_eq
    rw [pencil_pi_finrank K G_idx (fun g => Q_g g), hQout4] at heq; exact heq.symm
  by_cases hcard3 : P_act.card = 3
  · have hr_eq9 : (∑ g ∈ P_act, r g) = 9 := by
      have h1 : (∑ g ∈ P_act, r g) = ∑ _g ∈ P_act, 3 :=
        Finset.sum_congr rfl fun g hg => (hP_nonvanish g (Finset.mem_filter.mp hg).2).1
      rw [h1, Finset.sum_const, smul_eq_mul, hcard3]
    have hsplit_r := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : G_idx => P_out.map (proj_out g) ≠ ⊥) r).symm
    change (∑ g : G_idx, r g) = (∑ g ∈ P_act, r g) + _ at hsplit_r
    have hr_rest0 : ∀ g ∉ P_act, r g = 0 := fun g hg => by
      have hmem : g ∈ Finset.univ.filter (fun g => ¬ P_out.map (proj_out g) ≠ ⊥) := by simpa [P_act] using hg
      have hle := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hmem
      omega
    have hd_rest0 : ∀ g ∉ P_act, finrank K (Q_g g) = 0 := fun g hg => by
      by_contra hdpos
      have hpv : P_out.map (proj_out g) = ⊥ := by simpa [P_act] using hg
      have hr1 := hP_vanish_r g hpv (Nat.pos_of_ne_zero hdpos)
      have hr0 := hr_rest0 g hg; omega
    have hsplit_d := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : G_idx => P_out.map (proj_out g) ≠ ⊥) (fun g => finrank K (Q_g g))).symm
    have hd_rest_sum : (∑ g ∈ Finset.univ.filter (fun g => ¬ P_out.map (proj_out g) ≠ ⊥), finrank K (Q_g g)) = 0 :=
      Finset.sum_eq_zero fun g hg => hd_rest0 g (by simpa [P_act] using (Finset.mem_filter.mp hg).2)
    have hd_Pact_sum : (∑ g ∈ P_act, finrank K (Q_g g)) = 3 := by
      have h1 : (∑ g ∈ P_act, finrank K (Q_g g)) = ∑ _g ∈ P_act, 1 :=
        Finset.sum_congr rfl fun g hg => (hP_nonvanish g (Finset.mem_filter.mp hg).2).2
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one, hcard3]
    change (∑ g : G_idx, finrank K (Q_g g)) = (∑ g ∈ P_act, finrank K (Q_g g)) + _ at hsplit_d
    rw [hd_sum, hd_Pact_sum, hd_rest_sum, add_zero] at hsplit_d; omega
  · have hcard2 : P_act.card = 2 := by omega
    have hP_eq : P_out = ⨆ g ∈ P_act, Q_g g :=
      Submodule.eq_of_le_of_finrank_eq hP_le (by have := Submodule.finrank_mono hP_le; omega)
    have hsub_cross : (⋃ g ∈ P_act, g_set g) ⊆ C_cross := by
      rintro i hi
      simp only [Set.mem_iUnion, exists_prop] at hi
      obtain ⟨g, hg, hj, hα⟩ := hi
      have hcout_P : c_out ⟨i, hj⟩ ∈ P_out := by
        rw [hP_eq]; exact (le_biSup Q_g hg) (hc_mem ⟨i, hj⟩ g hα)
      obtain ⟨f, hf⟩ := hcout_P
      let γj := (x₀ ᵥ* alg.U i) ⬝ᵥ y₀
      have hγj : γj ≠ 0 := hy₀_nz ⟨i, hj⟩
      let M := γj • alg.W i - vecMulVec z₁ f
      have hM_ann : ∀ C ∈ oldOutSubspaceEp x₀, trace (M * C) = 0 := fun C hC => by
        have hev := LinearMap.congr_fun hf (qMap_cod ⟨C, hC⟩); rw [hP_qMap] at hev
        change f ⬝ᵥ (C *ᵥ z₁) = γj * trace (alg.W i * C) at hev
        rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_vecMulVec_mul_ep, hev, sub_self]
      let trAnn : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
        { toFun := fun g_v => vecMulVec g_v x₀
          map_add' := fun _ _ => by ext a b; simp [vecMulVec, add_mul]
          map_smul' := fun _ _ => by ext a b; simp [vecMulVec, smul_eq_mul, mul_assoc] }
      have hM_in : M ∈ trAnn.range := by
        let evOld : Matrix (Fin 3) (Fin 3) K →ₗ[K] Module.Dual K (oldOutSubspaceEp x₀) :=
          { toFun := fun X =>
              { toFun := fun C => trace (X * C.1)
                map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
                map_smul' := fun _ _ => by simp [Matrix.mul_smul, trace_smul] }
            map_add' := fun _ _ => LinearMap.ext fun _ => by simp [Matrix.add_mul, trace_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [Matrix.smul_mul, trace_smul] }
        have htr_le : trAnn.range ≤ evOld.ker := by
          rintro _ ⟨g_v, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro C
          change trace (vecMulVec g_v x₀ * C.1) = 0
          rw [trace_vecMulVec_mul_ep, dotProduct_mulVec_eq_vecMul_ep, C.2, zero_dotProduct]
        have htr_inj : Function.Injective trAnn := fun g₁ g₂ heq => by
          obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx₀_ne; ext r₀
          exact mul_right_cancel₀ hc₀ (by simpa [trAnn, vecMulVec] using congrFun (congrFun heq r₀) c₀)
        have hdim_ker : finrank K evOld.ker ≤ 3 := by
          obtain ⟨C_sub, hC_sub⟩ := Submodule.exists_isCompl (oldOutSubspaceEp x₀)
          have hsurj : Function.Surjective evOld := fun ψ => by
            obtain ⟨X, hX⟩ := trace_repr_ep (ψ.comp ((oldOutSubspaceEp x₀).projectionOnto C_sub hC_sub))
            exact ⟨X, LinearMap.ext fun C => (hX C.1).symm.trans
              (congrArg ψ ((oldOutSubspaceEp x₀).projectionOnto_apply_left hC_sub C))⟩
          have hd := evOld.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hCold6,
            Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at hd; omega
        have htr_eq : trAnn.range = evOld.ker := Submodule.eq_of_le_of_finrank_eq htr_le (by
          have hle := Submodule.finrank_mono htr_le
          rw [LinearMap.finrank_range_of_inj htr_inj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle ⊢; omega)
        rw [htr_eq, LinearMap.mem_ker]; exact LinearMap.ext fun C => hM_ann C.1 C.2
      obtain ⟨g_v, hg_v⟩ := hM_in
      exact ⟨γj⁻¹ • f, γj⁻¹ • g_v, by
        have hW : alg.W i = γj⁻¹ • (vecMulVec g_v x₀ + vecMulVec z₁ f) := by
          change vecMulVec g_v x₀ = γj • alg.W i - vecMulVec z₁ f at hg_v
          rw [← sub_eq_iff_eq_add.mp hg_v.symm, smul_smul, inv_mul_cancel₀ hγj, one_smul]
        rw [hW]; ext a b; simp [vecMulVec, smul_eq_mul, mul_add]; ring⟩
    have hgen : ∀ S_f : Finset G_idx, (⋃ g ∈ S_f, g_set g).ncard = ∑ g ∈ S_f, (g_set g).ncard := fun S_f => by
      induction S_f using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has]
        have huni : (⋃ g ∈ insert a s, g_set g) = g_set a ∪ (⋃ g ∈ s, g_set g) := by ext x; simp
        have hdisj_a : Disjoint (g_set a) (⋃ g ∈ s, g_set g) := by
          rw [Set.disjoint_iUnion_right]; intro g; rw [Set.disjoint_iUnion_right]; intro hg
          exact hg_disj a g fun heq => has (heq ▸ hg)
        have hfin : (⋃ g ∈ s, g_set g).Finite := s.finite_toSet.biUnion fun _ _ => Set.toFinite _
        rw [huni, Set.ncard_union_eq hdisj_a (Set.toFinite _) hfin, ih]
    have h8 : (⋃ g ∈ P_act, g_set g).ncard = 8 := by
      rw [hgen P_act]
      have h4 : (∑ g ∈ P_act, (g_set g).ncard) = ∑ _g ∈ P_act, 4 := Finset.sum_congr rfl fun g hg => by
        have ⟨hr3, hd1⟩ := hP_nonvanish g (Finset.mem_filter.mp hg).2
        rw [hg_size g, hr3, hd1]
      rw [h4, Finset.sum_const, smul_eq_mul, hcard2]
    have hle7 := Set.ncard_le_ncard hsub_cross (Set.toFinite C_cross)
    omega

/-- Complete `13`-term exterior spectral grouping structure (`eight_plane_regular_kernel.md` eq (1)–(2))
    on `J = Gᶜ` for any `8`-label `2`-D physical column plane `G` at length `21`. -/
structure EightPlaneExteriorGrouping
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (G : Set I) where
  n_F : Fin 3 → K
  hn_F_ne : n_F ≠ 0
  hn_F_orth : n_F ∈ coordinateOrthogonal F
  y₀ : Fin 3 → K
  γ_y : (Gᶜ : Set I) → K
  hγ_nz : ∀ j : (Gᶜ : Set I), γ_y j ≠ 0
  G_idx : Type uK
  instFintype : Fintype G_idx
  dirs : G_idx → Fin 3 → K
  hdirs_inj : Function.Injective dirs
  hdirs_y₀ : ∀ g : G_idx, dirs g ⬝ᵥ y₀ = 1
  grp : (Gᶜ : Set I) → G_idx
  hU_outer : ∀ j : (Gᶜ : Set I), n_F ᵥ* alg.U j.1 = γ_y j • dirs (grp j)
  B_g : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K)
  hBg_def : ∀ g : G_idx, B_g g = Submodule.span K (Set.range fun j : {j : (Gᶜ : Set I) // grp j = g} => alg.V j.1.1)
  π_B : G_idx → Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K
  hπ_mem : ∀ (g : G_idx) (M : Matrix (Fin 3) (Fin 3) K), π_B g M ∈ B_g g
  hπ_sum : ∀ M : Matrix (Fin 3) (Fin 3) K, (∑ g : G_idx, @π_B g M) = M
  hπ_self : ∀ (g : G_idx) (b : Matrix (Fin 3) (Fin 3) K), b ∈ B_g g → π_B g b = b
  hπ_orth : ∀ (g h : G_idx), g ≠ h → ∀ b ∈ B_g h, π_B g b = 0
  L_g : G_idx → (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K
  hL_rng : ∀ g : G_idx, (L_g g).range = B_g g
  hπ_outer : ∀ (g : G_idx) (y f : Fin 3 → K), π_B g (vecMulVec y f) = (dirs g ⬝ᵥ y) • L_g g f
  D_dual : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K)
  hD_dim : ∀ g : G_idx, finrank K (D_dual g) = finrank K (B_g g)
  hD_orth : ∀ g₁ g₂ : G_idx, g₁ ≠ g₂ → ∀ M ∈ D_dual g₁, ∀ b ∈ B_g g₂, trace (M.transpose * b) = 0
  hD_form : ∀ (g : G_idx), ∀ M ∈ D_dual g, ∃ z : Fin 3 → K, M = vecMulVec (dirs g) z
  hD_disj : ∀ (S_sub : Finset G_idx),
    finrank K ↥(⨆ g : S_sub, D_dual g.1) = ∑ g : S_sub, finrank K (D_dual g.1)
  hvecMul_inj : ∀ (g : G_idx) (b : Matrix (Fin 3) (Fin 3) K), b ∈ B_g g → dirs g ᵥ* b = 0 → b = 0
  U_old : G_idx → Submodule K (oldOutSubspaceEp n_F)
  d_g : G_idx → ℕ
  hd_def : ∀ g : G_idx, d_g g = finrank K (U_old g)
  hr_le3 : ∀ g : G_idx, finrank K (B_g g) ≤ 3
  hr_sum : (∑ g : G_idx, finrank K (B_g g)) = 9
  hd_sum : (∑ g : G_idx, d_g g) = 4
  hsize : ∀ g : G_idx, (Finset.univ.filter (fun j : (Gᶜ : Set I) => grp j = g)).card =
    finrank K (B_g g) + d_g g
  hU_old_vanish : ∀ (g : G_idx) (C : oldOutSubspaceEp n_F), C ∈ U_old g →
    ∀ j : (Gᶜ : Set I), grp j ≠ g → trace (alg.W j.1 * C.1) = 0
  hU_old_cover : ∀ C : oldOutSubspaceEp n_F,
    ∃ (c_g : G_idx → oldOutSubspaceEp n_F) (T_part : Matrix (Fin 3) (Fin 3) K),
      (∀ g, c_g g ∈ U_old g) ∧ T_part ∈ alg.toCoefficients.supportedTests G ∧
      C.1 = T_part + ∑ g : G_idx, (c_g g).1
  hU_old_indep : ∀ c_g : G_idx → oldOutSubspaceEp n_F, (∀ g, c_g g ∈ U_old g) →
    (∑ g : G_idx, (c_g g).1) ∈ alg.toCoefficients.supportedTests G → ∀ g, c_g g = 0

attribute [instance] EightPlaneExteriorGrouping.instFintype

end AdjacentPlaneAndThirteenGrouping

end MMRank.ExactAlgorithm
