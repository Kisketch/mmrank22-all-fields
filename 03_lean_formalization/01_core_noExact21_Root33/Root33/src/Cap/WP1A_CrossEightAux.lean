import Cap.WP1A_CrossBothZero

set_option autoImplicit false




set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section CrossEightAuxW64

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private def zConjAlgW64 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (PZ : (Matrix (Fin 3) (Fin 3) K)ˣ) :
    ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I where
  U := alg.U
  V i := alg.V i * (↑(PZ⁻¹) : Matrix (Fin 3) (Fin 3) K)
  W i := (↑PZ : Matrix (Fin 3) (Fin 3) K) * alg.W i
  exact_formula A B := by
    let PZm : Matrix (Fin 3) (Fin 3) K := ↑PZ
    let PZim : Matrix (Fin 3) (Fin 3) K := ↑(PZ⁻¹)
    have hV : ∀ i, trace ((alg.V i * PZim) * B) = trace (alg.V i * (PZim * B)) :=
      fun i => by rw [Matrix.mul_assoc]
    have he := alg.exact_formula A (PZim * B)
    change (PZim * B) * A = ∑ i, (trace (alg.U i * A) * trace (alg.V i * (PZim * B))) • alg.W i at he
    have hlhs : PZm * ((PZim * B) * A) = B * A := by
      rw [← Matrix.mul_assoc PZm, ← Matrix.mul_assoc PZm, Units.mul_inv, Matrix.one_mul]
    have hrhs := congrArg (fun M => PZm * M) he
    rw [hlhs, Matrix.mul_sum] at hrhs; rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, ← hV i]

private lemma trace_mul_vecMulVec_ce_w64 {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q K) (y : Q → K) (x : P → K) :
    trace (M * vecMulVec y x) = x ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma span_one_pick_gen_w64 (S : Submodule K (Fin 3 → K)) (hS : finrank K S = 1) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∀ w ∈ S, w ∈ Submodule.span K ({v} : Set (Fin 3 → K)) := by
  have hne : S ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hS; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv_ne, fun w hw => by rw [← eq_span_singleton_of_mem_of_finrank_eq_one hS hv_mem hv_ne]; exact hw⟩

private lemma dual_fin2_basis_w64 {S : Submodule K (Fin 3 → K)} (hS : finrank K S = 2) :
    ∃ (b : Fin 2 → S) (d : Fin 2 → (Fin 3 → K)),
      LinearIndependent K (fun k => (b k).1) ∧
      ∀ q p : Fin 2, (b q).1 ⬝ᵥ d p = if q = p then 1 else 0 := by
  let bS := Module.finBasisOfFinrankEq K S hS
  have hli : LinearIndependent K (fun k => (bS k).1) :=
    (LinearIndependent.map' bS.linearIndependent S.subtype (Submodule.ker_subtype S))
  let V_S := Submodule.span K (Set.range (fun k => (bS k).1))
  have hV_eq : V_S = S := by
    apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (bS k).2))
    intro x hx; have hxS : (⟨x, hx⟩ : S) = ∑ k : Fin 2, bS.repr ⟨x, hx⟩ k • bS k := (bS.sum_repr ⟨x, hx⟩).symm
    rw [show x = (⟨x, hx⟩ : S).1 from rfl, hxS, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let bV : Basis (Fin 2) K V_S := Basis.span hli
  obtain ⟨W, hcpl⟩ := Submodule.exists_isCompl V_S
  let proj := V_S.projectionOnto W hcpl
  refine ⟨bS, fun p c => bV.coord p (proj (Pi.single c (1 : K))), hli, fun q p => ?_⟩
  have hv_sum : (bS q).1 = ∑ c : Fin 3, (bS q).1 c • Pi.single c (1 : K) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (bS q).1 ⬝ᵥ (fun c => bV.coord p (proj (Pi.single c (1 : K)))) = bV.coord p (proj (bS q).1) := by
    conv_rhs => rw [hv_sum, map_sum, map_sum]
    rw [dotProduct]; exact Finset.sum_congr rfl fun c _ => by rw [map_smul, map_smul, smul_eq_mul]
  rw [h1]
  have hmem : (bS q).1 ∈ V_S := Submodule.subset_span ⟨q, rfl⟩
  have hpj : proj (bS q).1 = ⟨(bS q).1, hmem⟩ := V_S.projectionOnto_apply_left hcpl ⟨(bS q).1, hmem⟩
  rw [hpj, ← Basis.span_apply hli q, bV.coord_apply, bV.repr_self, Finsupp.single_apply] <;> simp [eq_comm]

private lemma cross_eight_one_sided_z_kill_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hm8 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard = 8)
    (l_B l_C : Fin 3 → K) (hlB : l_B ≠ 0) (hlC : l_C ≠ 0)
    (hβ : ∀ l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I),
      alg.V l.1 0 ∈ Submodule.span K ({l_B} : Set (Fin 3 → K)))
    (hγ : ∀ l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I),
      (fun r => alg.W l.1 r 0) ∈ Submodule.span K ({l_C} : Set (Fin 3 → K))) :
    ∀ i ∈ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}, alg.V i *ᵥ l_C = 0 := by
  classical
  let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
  let J : Set I := I_setᶜ
  let U_B := coordinateOrthogonal (Submodule.span K ({l_B} : Set (Fin 3 → K)))
  let U_C := coordinateOrthogonal (Submodule.span K ({l_C} : Set (Fin 3 → K)))
  have hUB2 : finrank K U_B = 2 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, finrank_span_singleton hlB]
  have hUC2 : finrank K U_C = 2 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, finrank_span_singleton hlC]
  obtain ⟨bB, dB, _, hbB_dual⟩ := dual_fin2_basis_w64 hUB2
  obtain ⟨bC, dC, _, hbC_dual⟩ := dual_fin2_basis_w64 hUC2
  let y_arm : I → (Fin 2 → K) := fun i j => alg.U i j.succ 0
  let γ_I : I → (Fin 3 → K) := fun i r => alg.W i r 0
  let Y_all := Submodule.span K (Set.range (fun i : I_set => y_arm i.1))
  -- Step 1: test A = e₀ ⊗ z₃, B = b ⊗ e₀ (b ∈ U_B), C = zc₃ ⊗ c to get finrank Y_all = 2
  have hslice_y : ∀ (z z_c : Fin 2 → K) (b : U_B) (c : Fin 3 → K),
      (b.1 ⬝ᵥ c) * (z ⬝ᵥ z_c) = ∑ i : I_set, (y_arm i.1 ⬝ᵥ z) *
        (trace (alg.V i.1 * vecMulVec b.1 (Pi.single (0 : Fin 3) (1 : K))) *
          trace (alg.W i.1 * vecMulVec (fun k => if hk : k = 0 then 0 else z_c ⟨k.1 - 1, by omega⟩) c)) := by
    intro z z_c b c
    let z3 : Fin 3 → K := fun k => if hk : k = 0 then 0 else z ⟨k.1 - 1, by omega⟩
    let zc3 : Fin 3 → K := fun k => if hk : k = 0 then 0 else z_c ⟨k.1 - 1, by omega⟩
    have h0 := alg.trace_identity (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3)
      (vecMulVec b.1 (Pi.single (0 : Fin 3) (1 : K))) (vecMulVec zc3 c)
    have hlhs : trace (vecMulVec zc3 c * vecMulVec b.1 (Pi.single (0 : Fin 3) (1 : K)) *
        vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) = (b.1 ⬝ᵥ c) * (z ⬝ᵥ z_c) := by
      have hz0 : z3 0 = 0 := rfl; have hz1 : z3 1 = z 0 := rfl; have hz2 : z3 2 = z 1 := rfl
      have hzc0 : zc3 0 = 0 := rfl; have hzc1 : zc3 1 = z_c 0 := rfl; have hzc2 : zc3 2 = z_c 1 := rfl
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply,
        Fin.sum_univ_three, hz0, hz1, hz2, hzc0, hzc1, hzc2, Fin.zero_ne_one, (by decide : (0 : Fin 3) ≠ 2),
        (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0), ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, dotProduct, Fin.sum_univ_two]
      ring
    rw [hlhs] at h0
    have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ I_set),
        trace (alg.U i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) *
          trace (alg.V i * vecMulVec b.1 (Pi.single (0 : Fin 3) (1 : K))) *
          trace (alg.W i * vecMulVec zc3 c)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiJ : i ∈ J := (Finset.mem_filter.mp hi).2
        have hV0 : trace (alg.V i * vecMulVec b.1 (Pi.single (0 : Fin 3) (1 : K))) = 0 := by
          rw [trace_mul_vecMulVec_ce_w64]
          have hv : Pi.single (0 : Fin 3) (1 : K) ⬝ᵥ (alg.V i *ᵥ b.1) = alg.V i 0 ⬝ᵥ b.1 := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [hv]
          exact b.2 _ (hβ ⟨i, hiJ⟩)
        rw [hV0, mul_zero, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_set), h_not, add_zero] at h0
    exact h0.trans (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun i _ => by
        have hU : trace (alg.U i.1 * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) = y_arm i.1 ⬝ᵥ z := by
          rw [trace_mul_vecMulVec_ce_w64]
          dsimp only [z3]
          simp [y_arm, dotProduct, Matrix.mulVec, Pi.single_apply, Fin.sum_univ_three, Fin.sum_univ_two]
          ring
        rw [hU, mul_assoc]).symm
  have hY_all2 : finrank K Y_all = 2 := by
    apply le_antisymm
    · exact (Submodule.finrank_le Y_all).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    · by_contra! hlt
      have hex_z : ∃ z : Fin 2 → K, z ≠ 0 ∧ ∀ i : I_set, y_arm i.1 ⬝ᵥ z = 0 := by
        have hpos : 0 < finrank K (coordinateOrthogonal Y_all) := by
          rw [finrank_coordinateOrthogonal, Fintype.card_fin]; omega
        obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (show coordinateOrthogonal Y_all ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hpos; omega)
        exact ⟨z, hz_ne, fun i => hz_mem _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      obtain ⟨z, hz_ne, hz_kill⟩ := hex_z
      obtain ⟨z_c, hzc⟩ := exists_dotProduct_eq_one z hz_ne
      have hb0_ne : (bB 0).1 ≠ 0 := fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa [h0] using hbB_dual 0 0)
      obtain ⟨c, hc⟩ := exists_dotProduct_eq_one (bB 0).1 hb0_ne
      have hs := hslice_y z z_c (bB 0) c
      rw [Finset.sum_eq_zero fun i _ => by rw [hz_kill i, zero_mul]] at hs
      rw [dotProduct_comm (bB 0).1 c, hc, dotProduct_comm z z_c, hzc, one_mul] at hs
      exact (one_ne_zero : (1 : K) ≠ 0) hs
  -- Step 2: active items I_nz := {i : I_set // ∃ k : Fin 2, γ_I i.1 ⬝ᵥ (bC k).1 ≠ 0}
  let I_nz := {i : I_set // ∃ k : Fin 2, γ_I i.1 ⬝ᵥ (bC k).1 ≠ 0}
  let I_z := {i : I_set // ¬ ∃ k : Fin 2, γ_I i.1 ⬝ᵥ (bC k).1 ≠ 0}
  let V_map : Matrix (Fin 3) (Fin 3) K →ₗ[K] (I_nz → K) :=
    { toFun := fun B i => trace (alg.V i.1.1 * B)
      map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  let obs : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 × Fin 2 → K) :=
    { toFun := fun B ak => ((bC ak.2).1 ᵥ* B) ⬝ᵥ Pi.single ak.1 (1 : K)
      map_add' := fun B₁ B₂ => funext fun ⟨a, k⟩ => by simp [Matrix.vecMul_add, add_dotProduct]
      map_smul' := fun r B => funext fun ⟨a, k⟩ => by simp [Matrix.vecMul_smul, smul_dotProduct] }
  have hobs_surj : Function.Surjective obs := fun y => by
    refine ⟨∑ a : Fin 3, ∑ k : Fin 2, y (a, k) • vecMulVec (dC k) (Pi.single a (1 : K)), funext fun ⟨a₀, k₀⟩ => ?_⟩
    simp only [obs, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul_sum, Matrix.vecMul_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single k₀]
      · have hv : ((bC k₀).1 ᵥ* vecMulVec (dC k₀) (Pi.single a₀ (1 : K))) ⬝ᵥ Pi.single a₀ (1 : K) = 1 := by
          simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct, Pi.single_apply, Finset.sum_mul, Finset.mul_sum]
          have hd := hbC_dual k₀ k₀; rw [if_pos rfl, dotProduct] at hd
          rw [Finset.sum_eq_single a₀]
          · simp only [↓reduceIte, mul_one]; simpa [mul_comm] using hd
          · intro b _ hba; simp [hba]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hv, mul_one]
      · intro k _ hk
        have hv : ((bC k₀).1 ᵥ* vecMulVec (dC k) (Pi.single a₀ (1 : K))) ⬝ᵥ Pi.single a₀ (1 : K) = 0 := by
          simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct, Pi.single_apply, Finset.sum_mul, Finset.mul_sum]
          have hd := hbC_dual k₀ k; rw [if_neg hk.symm, dotProduct] at hd
          rw [Finset.sum_eq_single a₀]
          · simp only [↓reduceIte, mul_one]; simpa [mul_comm] using hd
          · intro b _ hba; simp [hba]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hv, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro a _ ha
      refine Finset.sum_eq_zero fun k _ => ?_
      have hv : ((bC k₀).1 ᵥ* vecMulVec (dC k) (Pi.single a (1 : K))) ⬝ᵥ Pi.single a₀ (1 : K) = 0 := by
        simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct, Pi.single_apply]
        exact Finset.sum_eq_zero fun b _ => by
          by_cases hb : b = a₀
          · subst hb; simp [ha.symm]
          · simp [hb]
      rw [hv, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hker_le : V_map.ker ≤ obs.ker := fun B hB => by
    rw [LinearMap.mem_ker]; ext ⟨a, k⟩
    have h0 := alg.trace_identity (vecMulVec (Pi.single a (1 : K)) (Pi.single (0 : Fin 3) (1 : K))) B
      (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1)
    have hlhs : trace (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1 * B *
        vecMulVec (Pi.single a (1 : K)) (Pi.single (0 : Fin 3) (1 : K))) = obs B (a, k) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply,
        obs, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct]
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp only [↓reduceIte, one_mul, mul_one]
      · intro r _ hr; exact Finset.sum_eq_zero fun _ _ => by simp [hr]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hlhs] at h0; rw [h0]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hiI : i ∈ I_set
    · by_cases hi_nz : ∃ k' : Fin 2, γ_I i ⬝ᵥ (bC k').1 ≠ 0
      · have hV0 := congrFun (LinearMap.mem_ker.mp hB) ⟨⟨i, hiI⟩, hi_nz⟩
        change trace (alg.V i * B) = 0 at hV0; rw [hV0, mul_zero, zero_mul]
      · have hW0 : trace (alg.W i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1) = 0 := by
          rw [trace_mul_vecMulVec_ce_w64]
          have heq : alg.W i *ᵥ Pi.single (0 : Fin 3) (1 : K) = γ_I i := by
            ext r; simp [γ_I, Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [heq, dotProduct_comm]; by_contra hne; exact hi_nz ⟨k, hne⟩
        rw [hW0, mul_zero]
    · have hiJ : i ∈ J := hiI
      have hW0 : trace (alg.W i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1) = 0 := by
        rw [trace_mul_vecMulVec_ce_w64]
        have heq : alg.W i *ᵥ Pi.single (0 : Fin 3) (1 : K) = fun r => alg.W i r 0 := by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [heq, dotProduct_comm]; exact (bC k).2 _ (hγ ⟨i, hiJ⟩)
      rw [hW0, mul_zero]
  have hV_rng_ge6 : 6 ≤ finrank K V_map.range := by
    let liftObs := V_map.ker.liftQ obs hker_le
    have hsurj_lift : Function.Surjective liftObs := fun y => by
      obtain ⟨B, rfl⟩ := hobs_surj y; exact ⟨V_map.ker.mkQ B, rfl⟩
    have h6 := LinearMap.finrank_le_finrank_of_surjective hsurj_lift
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h6
    have hd1 := V_map.finrank_range_add_finrank_ker
    have hd2 := Submodule.finrank_quotient_add_finrank V_map.ker
    omega
  have hV_I_nz : Fintype.card I_nz = 8 ∧ finrank K V_map.range = 6 := by
    let pairMap : (I_nz → K) →ₗ[K] (V_map.range →ₗ[K] K) :=
      { toFun := fun w =>
          { toFun := fun y => ∑ i : I_nz, w i * y.1 i
            map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun _ _ => by simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
        map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
    have hpm_surj : Function.Surjective pairMap := fun φ => by
      obtain ⟨W_c, hcpl⟩ := Submodule.exists_isCompl V_map.range
      let ψ : (I_nz → K) →ₗ[K] K := φ.comp (V_map.range.projectionOnto W_c hcpl)
      refine ⟨fun i => ψ (Pi.single i 1), LinearMap.ext fun y => ?_⟩
      have hsum : y.1 = ∑ i : I_nz, y.1 i • Pi.single i (1 : K) := by
        ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [hxi.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ i))
      calc ∑ i : I_nz, ψ (Pi.single i 1) * y.1 i = ∑ i : I_nz, y.1 i * ψ (Pi.single i 1) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = ψ y.1 := by
            conv_rhs => rw [hsum, map_sum]
            exact (Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul]).symm
        _ = φ y := congrArg φ (V_map.range.projectionOnto_apply_left hcpl y)
    have hpm_ker_dim : finrank K pairMap.ker = Fintype.card I_nz - finrank K V_map.range := by
      have hd := pairMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hpm_surj, finrank_top, Subspace.dual_finrank_eq,
        Module.finrank_fintype_fun_eq_card] at hd
      have hle := (Submodule.finrank_le V_map.range).trans (by rw [Module.finrank_fintype_fun_eq_card])
      omega
    have hf_in_ker : ∀ (z : Fin 2 → K) (k : Fin 2),
        (fun i : I_nz => (y_arm i.1.1 ⬝ᵥ z) * (γ_I i.1.1 ⬝ᵥ (bC k).1)) ∈ pairMap.ker := fun z k => by
      rw [LinearMap.mem_ker]; apply LinearMap.ext; rintro ⟨_, B, rfl⟩
      let z3 : Fin 3 → K := fun r => if hr : r = 0 then 0 else z ⟨r.1 - 1, by omega⟩
      have h0 := alg.trace_identity (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) B
        (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1)
      have hlhs : trace (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1 * B *
          vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) = 0 := by
        have hAC : vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3 * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1 = 0 := by
          ext r s; simp [Matrix.mul_apply, vecMulVec, Pi.single_apply, z3]
        rw [trace_mul_comm, ← Matrix.mul_assoc, hAC, Matrix.zero_mul, Matrix.trace_zero]
      rw [hlhs] at h0
      have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ (i ∈ I_set ∧ ∃ k' : Fin 2, γ_I i ⬝ᵥ (bC k').1 ≠ 0)),
          trace (alg.U i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) * trace (alg.V i * B) *
            trace (alg.W i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot := (Finset.mem_filter.mp hi).2; rw [not_and_or] at hnot
          have hW0 : trace (alg.W i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1) = 0 := by
            rw [trace_mul_vecMulVec_ce_w64]
            have heq : alg.W i *ᵥ Pi.single (0 : Fin 3) (1 : K) = γ_I i := by
              ext r; simp [γ_I, Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [heq, dotProduct_comm]
            rcases hnot with hiJ | hi0
            · exact (bC k).2 _ (hγ ⟨i, hiJ⟩)
            · by_contra hne; exact hi0 ⟨k, hne⟩
          rw [hW0, mul_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_set ∧ ∃ k' : Fin 2, γ_I i ⬝ᵥ (bC k').1 ≠ 0),
        h_not, add_zero] at h0
      change (∑ i : I_nz, ((y_arm i.1.1 ⬝ᵥ z) * (γ_I i.1.1 ⬝ᵥ (bC k).1)) * trace (alg.V i.1.1 * B)) = 0
      refine (Finset.sum_bij (fun i _ => i.1.1)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.1.2, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
        (fun x hx => ⟨⟨⟨x, (Finset.mem_filter.mp hx).2.1⟩, (Finset.mem_filter.mp hx).2.2⟩, Finset.mem_univ _, rfl⟩)
        fun i _ => by
          have hU : trace (alg.U i.1.1 * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) = y_arm i.1.1 ⬝ᵥ z := by
            rw [trace_mul_vecMulVec_ce_w64]
            dsimp only [z3]
            simp [y_arm, dotProduct, Matrix.mulVec, Pi.single_apply, Fin.sum_univ_three, Fin.sum_univ_two]
            ring
          have hW : trace (alg.W i.1.1 * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (bC k).1) = γ_I i.1.1 ⬝ᵥ (bC k).1 := by
            rw [trace_mul_vecMulVec_ce_w64, dotProduct_comm]; simp [γ_I, dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [hU, hW]; ring).trans h0.symm
    let Y_nz := Submodule.span K (Set.range (fun i : I_nz => y_arm i.1.1))
    let Y_z := Submodule.span K (Set.range (fun i : I_z => y_arm i.1.1))
    have hY_nz_le : finrank K Y_nz ≤ Fintype.card I_nz - finrank K V_map.range := by
      have hdim_sub : ∀ d ≤ finrank K Y_nz, d ≤ Fintype.card I_nz - finrank K V_map.range := fun d hd => by
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · omega
        · by_cases hd1 : d = 1
          · subst hd1
            have hne : Y_nz ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hd; omega
            obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
            have hex0 : ∃ i₀ : I_nz, y_arm i₀.1.1 ≠ 0 := by
              by_contra! hz; apply hy₀_ne; exact (Submodule.mem_bot K).mp ((Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [hz i])) hy₀_mem)
            obtain ⟨i₀, hi₀_ne⟩ := hex0
            obtain ⟨z₀, hz₀⟩ := exists_dotProduct_eq_one (y_arm i₀.1.1) hi₀_ne
            obtain ⟨k₀, hk₀⟩ := i₀.2
            let g₀ : pairMap.ker := ⟨fun i : I_nz => (y_arm i.1.1 ⬝ᵥ z₀) * (γ_I i.1.1 ⬝ᵥ (bC k₀).1), hf_in_ker z₀ k₀⟩
            have hne_f : (g₀ : I_nz → K) ≠ 0 := fun hz =>
              hk₀ (by have h1 := congrFun hz i₀; dsimp only [g₀] at h1; rwa [dotProduct_comm (y_arm i₀.1.1), hz₀, one_mul] at h1)
            have hne_k : g₀ ≠ 0 := fun hz => hne_f (congrArg Subtype.val hz)
            have hpos : 0 < finrank K pairMap.ker := by
              have hle := Submodule.finrank_le (Submodule.span K ({g₀} : Set pairMap.ker))
              rw [finrank_span_singleton hne_k] at hle
              exact hle
            omega
          · have hd2 : d = 2 := by
              have hle2 : finrank K Y_nz ≤ 2 := (Submodule.finrank_le Y_nz).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
              omega
            subst hd2
            have hex0 : ∃ i₀ : I_nz, y_arm i₀.1.1 ≠ 0 := by
              by_contra! hz; have hbot : Y_nz ≤ ⊥ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [hz i])
              have hle0 := Submodule.finrank_mono hbot; rw [finrank_bot] at hle0; omega
            obtain ⟨i₀, hi₀_ne⟩ := hex0
            have hex1 : ∃ i₁ : I_nz, y_arm i₁.1.1 ∉ Submodule.span K ({y_arm i₀.1.1} : Set (Fin 2 → K)) := by
              by_contra! hle
              have hsp : Y_nz ≤ Submodule.span K ({y_arm i₀.1.1} : Set (Fin 2 → K)) :=
                Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hle i)
              have hle1 := (Submodule.finrank_mono hsp).trans (finrank_span_singleton hi₀_ne).le; omega
            obtain ⟨i₁, hi₁_not⟩ := hex1
            have hli : LinearIndependent K ![y_arm i₀.1.1, y_arm i₁.1.1] := by
              rw [LinearIndependent.pair_iff]; intro a b hab
              by_cases hb : b = 0
              · rw [hb, zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.mp hab).resolve_right hi₀_ne, hb⟩
              · exfalso; apply hi₁_not; rw [Submodule.mem_span_singleton]; refine ⟨-(b⁻¹) * a, ?_⟩
                have h1 : b • y_arm i₁.1.1 = -(a • y_arm i₀.1.1) := eq_neg_of_add_eq_zero_right hab
                calc (-(b⁻¹) * a) • y_arm i₀.1.1 = b⁻¹ • (-(a • y_arm i₀.1.1)) := by rw [neg_mul, neg_smul, smul_neg, smul_smul]
                  _ = b⁻¹ • (b • y_arm i₁.1.1) := by rw [← h1]
                  _ = y_arm i₁.1.1 := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
            have hsp_top : Submodule.span K (Set.range ![y_arm i₀.1.1, y_arm i₁.1.1]) = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
            let bY : Basis (Fin 2) K (Fin 2 → K) := (Basis.span hli).map (LinearEquiv.ofTop _ hsp_top)
            let z : Fin 2 → (Fin 2 → K) := fun r j => bY.coord r (Pi.single j 1)
            have hz_dot : ∀ q r : Fin 2, (![y_arm i₀.1.1, y_arm i₁.1.1] q) ⬝ᵥ z r = if q = r then 1 else 0 := fun q r => by
              have hs : (![y_arm i₀.1.1, y_arm i₁.1.1] q) = ∑ j : Fin 2, (![y_arm i₀.1.1, y_arm i₁.1.1] q) j • Pi.single j (1 : K) := by
                ext j; simp [Finset.sum_apply, Pi.single_apply]
              have h1 : (![y_arm i₀.1.1, y_arm i₁.1.1] q) ⬝ᵥ z r = bY.coord r (![y_arm i₀.1.1, y_arm i₁.1.1] q) := by
                conv_rhs => rw [hs, map_sum]
                rw [dotProduct]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
              have hbq : bY q = ![y_arm i₀.1.1, y_arm i₁.1.1] q := by
                simp [bY, Basis.map_apply, Basis.span_apply]
              rw [h1, ← hbq, bY.coord_apply, bY.repr_self, Finsupp.single_apply] <;> simp [eq_comm]
            obtain ⟨k₀, hk₀⟩ := i₀.2; obtain ⟨k₁, hk₁⟩ := i₁.2
            let f₀ : pairMap.ker := ⟨_, hf_in_ker (z 0) k₀⟩
            let f₁ : pairMap.ker := ⟨_, hf_in_ker (z 1) k₁⟩
            have hli_f : LinearIndependent K ![f₀, f₁] := by
              rw [LinearIndependent.pair_iff]; intro a b hab
              have hi0 := congrArg (fun x : pairMap.ker => x.1 i₀) hab
              have hi1 := congrArg (fun x : pairMap.ker => x.1 i₁) hab
              simp only [f₀, f₁, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                ZeroMemClass.coe_zero, Pi.zero_apply] at hi0 hi1
              have hz00 := hz_dot 0 0; have hz01 := hz_dot 0 1; have hz10 := hz_dot 1 0; have hz11 := hz_dot 1 1
              dsimp at hz00 hz01 hz10 hz11
              rw [hz00, hz01, one_mul, zero_mul, mul_zero, add_zero, mul_eq_zero] at hi0
              rw [hz10, hz11, zero_mul, mul_zero, zero_add, one_mul, mul_eq_zero] at hi1
              exact ⟨hi0.resolve_right hk₀, hi1.resolve_right hk₁⟩
            have hle' := (Submodule.finrank_le (Submodule.span K (Set.range ![f₀, f₁]))).trans'
              (by rw [finrank_span_eq_card hli_f, Fintype.card_fin])
            omega
      exact hdim_sub (finrank K Y_nz) le_rfl
    have hsp_eq : Y_all = Y_nz ⊔ Y_z := by
      refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.1, rfl⟩))
        (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.1, rfl⟩)))
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      by_cases hnz : ∃ k : Fin 2, γ_I i.1 ⬝ᵥ (bC k).1 ≠ 0
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hnz⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, hnz⟩, rfl⟩)
    have hIz_le : finrank K Y_z ≤ Fintype.card I_z := finrank_range_le_card _
    have hcard_sum : Fintype.card I_nz + Fintype.card I_z = 8 := by
      have hcs := Fintype.card_subtype_compl (fun i : I_set => ∃ k : Fin 2, γ_I i.1 ⬝ᵥ (bC k).1 ≠ 0)
      have hle := Fintype.card_subtype_le (fun i : I_set => ∃ k : Fin 2, γ_I i.1 ⬝ᵥ (bC k).1 ≠ 0)
      rw [Set.fintypeCard_eq_ncard, hm8] at hcs hle
      change Fintype.card I_z = 8 - Fintype.card I_nz at hcs
      change Fintype.card I_nz ≤ 8 at hle
      omega
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq Y_nz Y_z
    rw [← hsp_eq, hY_all2] at hsup
    have h_card_nz : Fintype.card I_nz = 8 ∨ Fintype.card I_nz < 8 := Nat.eq_or_lt_of_le (by omega)
    rcases h_card_nz with h8 | hlt8
    · have hle8 : finrank K V_map.range ≤ 8 :=
        (Submodule.finrank_le V_map.range).trans (by rw [Module.finrank_fintype_fun_eq_card, h8])
      have hIz0 : Fintype.card I_z = 0 := by omega
      have hYz0 : finrank K Y_z = 0 := by omega
      exact ⟨h8, by omega⟩
    · -- Rule out |I_nz| < 8: Y_all = Y_nz ⊕ Y_z with finrank Y_z = |I_z| > 0
      have hV_le_nz : finrank K V_map.range ≤ Fintype.card I_nz :=
        (Submodule.finrank_le V_map.range).trans (by rw [Module.finrank_fintype_fun_eq_card])
      have hIz_eq : finrank K Y_z = Fintype.card I_z := by omega
      have hInf0 : Y_nz ⊓ Y_z = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hYz_li : LinearIndependent K (fun i : I_z => y_arm i.1.1) :=
        linearIndependent_iff_card_eq_finrank_span.mpr hIz_eq.symm
      have hIz_ne : Nonempty I_z := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i₀⟩ := hIz_ne
      -- Construct z killing Y_nz and all i ≠ i₀ in I_z, and hitting y_arm i₀ = 1
      let bYz : Basis I_z K Y_z := Basis.span hYz_li
      obtain ⟨W_yz, hcpl_yz⟩ := Submodule.exists_isCompl Y_all
      have h_proj_sub : ∃ φ_Y : Y_all →ₗ[K] K, φ_Y ⟨y_arm i₀.1.1, Submodule.subset_span ⟨i₀.1, rfl⟩⟩ = 1 ∧
          (∀ (y : Fin 2 → K) (hy : y ∈ Y_nz), φ_Y ⟨y, hsp_eq ▸ Submodule.mem_sup_left hy⟩ = 0) ∧
          (∀ i : I_z, i ≠ i₀ → φ_Y ⟨y_arm i.1.1, Submodule.subset_span ⟨i.1, rfl⟩⟩ = 0) := by
        let fSup : (↥Y_nz × ↥Y_z) →ₗ[K] ↥Y_all :=
          { toFun := fun p => ⟨p.1.1 + p.2.1, hsp_eq ▸ Submodule.add_mem _ (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
            map_add' := fun _ _ => Subtype.ext (add_add_add_comm _ _ _ _)
            map_smul' := fun c p => Subtype.ext (by
              change c • p.1.1 + c • p.2.1 = c • (p.1.1 + p.2.1)
              exact (smul_add c p.1.1 p.2.1).symm) }
        let eSup : (↥Y_nz × ↥Y_z) ≃ₗ[K] ↥Y_all :=
          LinearEquiv.ofBijective fSup
            ⟨fun p₁ p₂ heq => by
              rcases p₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
              rcases p₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
              have h0 : a₁ - a₂ = b₂ - b₁ := by
                have := congrArg Subtype.val heq; change a₁ + b₁ = a₂ + b₂ at this
                rw [sub_eq_sub_iff_add_eq_add, add_comm b₂ a₂]; exact this
              have hm : a₁ - a₂ ∈ Y_nz ⊓ Y_z := ⟨Y_nz.sub_mem ha₁ ha₂, h0 ▸ Y_z.sub_mem hb₂ hb₁⟩
              rw [hInf0, Submodule.mem_bot, sub_eq_zero] at hm
              have hbm : b₁ = b₂ := by rw [hm, sub_self, eq_comm, sub_eq_zero] at h0; exact h0.symm
              exact Prod.ext (Subtype.ext hm) (Subtype.ext hbm),
             fun ⟨y, hy⟩ => by
              rw [hsp_eq, Submodule.mem_sup] at hy
              obtain ⟨a, ha, b, hb, rfl⟩ := hy
              exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
        let φ_yz : Y_z →ₗ[K] K := bYz.coord i₀
        refine ⟨(φ_yz.comp (LinearMap.snd K ↥Y_nz ↥Y_z)).comp eSup.symm.toLinearMap, ?_, ?_, ?_⟩
        · have heq : eSup (0, bYz i₀) = ⟨y_arm i₀.1.1, Submodule.subset_span ⟨i₀.1, rfl⟩⟩ := by
            apply Subtype.ext; change 0 + (bYz i₀).1 = y_arm i₀.1.1; rw [zero_add, Basis.span_apply]
          rw [← heq]
          change φ_yz (eSup.symm (eSup (0, bYz i₀))).2 = 1
          rw [eSup.symm_apply_apply]; simp [φ_yz, bYz.coord_apply, bYz.repr_self]
        · intro y hy
          have heq : eSup (⟨y, hy⟩, 0) = ⟨y, hsp_eq ▸ Submodule.mem_sup_left hy⟩ := by
            apply Subtype.ext; change y + 0 = y; exact add_zero y
          rw [← heq]; simp
        · intro i hne
          have heq : eSup (0, bYz i) = ⟨y_arm i.1.1, Submodule.subset_span ⟨i.1, rfl⟩⟩ := by
            apply Subtype.ext; change 0 + (bYz i).1 = y_arm i.1.1; rw [zero_add, Basis.span_apply]
          rw [← heq]; simp [φ_yz, bYz.coord_apply, bYz.repr_self, Finsupp.single_apply, hne]
      obtain ⟨φ_Y, hφ1, hφnz, hφz⟩ := h_proj_sub
      have hY_top : Y_all = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [hY_all2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
      let z_iso : Fin 2 → K := fun j => φ_Y ⟨Pi.single j 1, hY_top.symm ▸ Submodule.mem_top⟩
      have h_iso_dot : ∀ x : Fin 2 → K, x ⬝ᵥ z_iso = φ_Y ⟨x, hY_top.symm ▸ Submodule.mem_top⟩ := fun x => by
        have hx : (⟨x, hY_top.symm ▸ Submodule.mem_top⟩ : Y_all) =
            ∑ j : Fin 2, x j • ⟨Pi.single j 1, hY_top.symm ▸ Submodule.mem_top⟩ := by
          apply Subtype.ext; ext r
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, Fin.sum_univ_two]
          fin_cases r <;> simp
        conv_rhs => rw [hx, map_sum]
        rw [dotProduct]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      obtain ⟨z_c, hzc⟩ := exists_dotProduct_eq_one z_iso (fun hz => by
        have h0 := h_iso_dot (y_arm i₀.1.1); rw [hz, dotProduct_zero] at h0; exact one_ne_zero (hφ1.symm.trans h0.symm))
      -- Plug z_iso into hslice_y: RHS reduces to SINGLE term i₀.1!
      have hrank1 : ∀ (k : Fin 2) (c : Fin 3 → K),
          (bB k).1 ⬝ᵥ c = trace (alg.V i₀.1.1 * vecMulVec (bB k).1 (Pi.single (0 : Fin 3) (1 : K))) *
            trace (alg.W i₀.1.1 * vecMulVec (fun r => if hr : r = 0 then 0 else z_c ⟨r.1 - 1, by omega⟩) c) := fun k c => by
        have hs := hslice_y z_iso z_c (bB k) c
        rw [dotProduct_comm z_iso z_c, hzc, mul_one] at hs
        rw [hs, Finset.sum_eq_single i₀.1]
        · have h1 : y_arm i₀.1.1 ⬝ᵥ z_iso = 1 := (h_iso_dot _).trans hφ1
          rw [h1, one_mul]
        · intro i _ hne
          have h0 : y_arm i.1 ⬝ᵥ z_iso = 0 := by
            rw [h_iso_dot]
            by_cases hnz : ∃ k' : Fin 2, γ_I i.1 ⬝ᵥ (bC k').1 ≠ 0
            · exact hφnz (y_arm i.1) (Submodule.subset_span ⟨⟨i, hnz⟩, rfl⟩)
            · exact hφz ⟨i, hnz⟩ (fun he => hne (congrArg Subtype.val he))
          rw [h0, zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      -- Rank-2 contradiction between k=0 and k=1 using c = dB 0 and c = dB 1!
      let a₀ := trace (alg.V i₀.1.1 * vecMulVec (bB 0).1 (Pi.single (0 : Fin 3) (1 : K)))
      let a₁ := trace (alg.V i₀.1.1 * vecMulVec (bB 1).1 (Pi.single (0 : Fin 3) (1 : K)))
      let b₀ := trace (alg.W i₀.1.1 * vecMulVec (fun r => if hr : r = 0 then 0 else z_c ⟨r.1 - 1, by omega⟩) (dB 0))
      let b₁ := trace (alg.W i₀.1.1 * vecMulVec (fun r => if hr : r = 0 then 0 else z_c ⟨r.1 - 1, by omega⟩) (dB 1))
      have h00 : (1 : K) = a₀ * b₀ := (hbB_dual 0 0 ▸ rfl : (bB 0).1 ⬝ᵥ dB 0 = 1) ▸ hrank1 0 (dB 0)
      have h11 : (1 : K) = a₁ * b₁ := (hbB_dual 1 1 ▸ rfl : (bB 1).1 ⬝ᵥ dB 1 = 1) ▸ hrank1 1 (dB 1)
      have h01 : (0 : K) = a₀ * b₁ := (hbB_dual 0 1 ▸ rfl : (bB 0).1 ⬝ᵥ dB 1 = 0) ▸ hrank1 0 (dB 1)
      have h10 : (0 : K) = a₁ * b₀ := (hbB_dual 1 0 ▸ rfl : (bB 1).1 ⬝ᵥ dB 0 = 0) ▸ hrank1 1 (dB 0)
      exfalso; apply (one_ne_zero : (1 : K) ≠ 0)
      calc (1 : K) = (a₀ * b₀) * (a₁ * b₁) := by rw [← h00, ← h11, mul_one]
        _ = (a₀ * b₁) * (a₁ * b₀) := by ring
        _ = 0 := by rw [← h01, ← h10, mul_zero]
  -- Step 3: conclude V_I.ker = K_B, forcing ∀ i ∈ I_set, alg.V i *ᵥ l_C = 0
  let V_I : Matrix (Fin 3) (Fin 3) K →ₗ[K] (I_set → K) :=
    { toFun := fun B i => trace (alg.V i.1 * B)
      map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  have hVI_ker : V_I.ker ≤ obs.ker := fun B hB => hker_le (by
    rw [LinearMap.mem_ker] at hB ⊢; ext i; exact congrFun hB i.1)
  let K_B := Submodule.span K (Set.range (fun w : Fin 3 → K => vecMulVec l_C w))
  have hKB_le : K_B ≤ obs.ker := Submodule.span_le.mpr (by
    rintro _ ⟨w, rfl⟩; change obs (vecMulVec l_C w) = 0; ext ⟨a, k⟩
    change ((bC k).1 ᵥ* vecMulVec l_C w) ⬝ᵥ Pi.single a (1 : K) = 0
    have hlC0 : (bC k).1 ⬝ᵥ l_C = 0 := by rw [dotProduct_comm]; exact (bC k).2 l_C (Submodule.subset_span rfl)
    have hvm : (bC k).1 ᵥ* vecMulVec l_C w = 0 := by
      ext c; simp only [Matrix.vecMul, dotProduct, vecMulVec, Matrix.of_apply, Pi.zero_apply]
      rw [show (∑ r, (bC k).1 r * (l_C r * w c)) = ((bC k).1 ⬝ᵥ l_C) * w c from by
        rw [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, hlC0, zero_mul]
    rw [hvm, zero_dotProduct])
  have hKB3 : finrank K K_B = 3 := by
    let emb : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
      { toFun := fun w => vecMulVec l_C w
        map_add' := fun w₁ w₂ => by ext r c; simp [vecMulVec, mul_add]
        map_smul' := fun r w => by ext p q; simp [vecMulVec]; ring }
    have hemb_inj : Function.Injective emb := fun w₁ w₂ h => by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hlC; ext c
      have := congrFun (congrFun h r₀) c; exact mul_left_cancel₀ hr₀ this
    have hrng : emb.range = K_B := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨w, rfl⟩
      · exact Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact ⟨w, rfl⟩)
    rw [← hrng, LinearMap.finrank_range_of_inj hemb_inj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hobs_ker_dim : finrank K obs.ker = 3 := by
    have hd := obs.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hobs_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_matrix, finrank_self, Fintype.card_fin] at hd
    omega
  have hVI_rng_eq6 : finrank K V_I.range = 6 := by
    have hcard : Fintype.card I_nz = Fintype.card I_set := by rw [hV_I_nz.1, Set.fintypeCard_eq_ncard I_set, hm8]
    have hV_I_eq : finrank K V_I.range = finrank K V_map.range := by
      let res : (I_set → K) →ₗ[K] (I_nz → K) :=
        { toFun := fun f i => f i.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hres_inj : Function.Injective res := fun f₁ f₂ h => funext fun i => by
        by_contra hne
        -- wait: Fintype.card I_nz = Fintype.card I_set = 8 means ∀ i : I_set, ∃ k, ...!
        have h_all : ∀ x : I_set, ∃ k : Fin 2, γ_I x.1 ⬝ᵥ (bC k).1 ≠ 0 := fun x => by
          by_contra hx
          have hcs := Fintype.card_subtype_compl (fun y : I_set => ∃ k : Fin 2, γ_I y.1 ⬝ᵥ (bC k).1 ≠ 0)
          have hpos : 0 < Fintype.card {y : I_set // ¬ ∃ k : Fin 2, γ_I y.1 ⬝ᵥ (bC k).1 ≠ 0} :=
            Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
          change Fintype.card {y : I_set // ¬ ∃ k : Fin 2, γ_I y.1 ⬝ᵥ (bC k).1 ≠ 0} = Fintype.card I_set - Fintype.card I_nz at hcs
          omega
        exact hne (congrFun h ⟨i, h_all i⟩)
      rw [show V_map = res.comp V_I from rfl, LinearMap.range_comp,
        (Submodule.equivMapOfInjective res hres_inj V_I.range).finrank_eq.symm]
    rw [hV_I_eq, hV_I_nz.2]
  have hVI_ker_dim : finrank K V_I.ker = 3 := by
    have hd := V_I.finrank_range_add_finrank_ker
    rw [Module.finrank_matrix, finrank_self, Fintype.card_fin] at hd
    omega
  have hker_eq : K_B = V_I.ker :=
    Submodule.eq_of_le_of_finrank_eq (hKB_le.trans (Submodule.eq_of_le_of_finrank_eq hVI_ker (by omega)).ge) (by omega)
  intro i hi
  ext r
  have hmem : vecMulVec l_C (Pi.single r (1 : K)) ∈ V_I.ker := hker_eq ▸ Submodule.subset_span ⟨Pi.single r 1, rfl⟩
  have ht0 := congrFun (LinearMap.mem_ker.mp hmem) ⟨i, hi⟩
  change trace (alg.V i * vecMulVec l_C (Pi.single r (1 : K))) = 0 at ht0
  rw [trace_mul_vecMulVec_ce_w64] at ht0
  simpa [dotProduct, Pi.single_apply] using ht0

lemma cross_eight_nonorth_and_z_support_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (hm8 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard = 8)
    (hu1 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => alg.V l.1 0))) = 1)
    (hv1 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => fun r => alg.W l.1 r 0))) = 1) :
    let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
    let J : Set I := I_setᶜ
    ∃ l_B l_C : Fin 3 → K, l_B ≠ 0 ∧ l_C ≠ 0 ∧ l_B ⬝ᵥ l_C ≠ 0 ∧
      (∀ l : J, alg.V l.1 0 ∈ Submodule.span K ({l_B} : Set (Fin 3 → K))) ∧
      (∀ l : J, (fun r => alg.W l.1 r 0) ∈ Submodule.span K ({l_C} : Set (Fin 3 → K))) ∧
      (∀ i ∈ I_set, alg.V i *ᵥ l_C = 0 ∧ l_B ᵥ* alg.W i = 0) := by
  classical
  intro I_set J
  obtain ⟨l_B, hlB_ne, hlB_mem⟩ := span_one_pick_gen_w64 _ hu1
  obtain ⟨l_C, hlC_ne, hlC_mem⟩ := span_one_pick_gen_w64 _ hv1
  have hβ_in : ∀ l : J, alg.V l.1 0 ∈ Submodule.span K ({l_B} : Set (Fin 3 → K)) :=
    fun l => hlB_mem _ (Submodule.subset_span ⟨l, rfl⟩)
  have hγ_in : ∀ l : J, (fun r => alg.W l.1 r 0) ∈ Submodule.span K ({l_C} : Set (Fin 3 → K)) :=
    fun l => hlC_mem _ (Submodule.subset_span ⟨l, rfl⟩)
  have hV_kill := cross_eight_one_sided_z_kill_w64 alg hm8 l_B l_C hlB_ne hlC_ne hβ_in hγ_in
  have hW_kill : ∀ i ∈ I_set, l_B ᵥ* alg.W i = 0 := by
    let algR := alg.reflect
    have hI_eq : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0} = I_set := by
      ext i; simp only [Set.mem_setOf_eq, algR, ExactAlgorithm.reflect, Coefficients.reflect, Matrix.transpose_apply]
      exact ⟨fun h r c hr hc => h c r hc hr, fun h r c hr hc => h c r hc hr⟩
    have hm8R : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}.ncard = 8 := hI_eq ▸ hm8
    have hβR : ∀ l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}ᶜ : Set I),
        algR.V l.1 0 ∈ Submodule.span K ({l_C} : Set (Fin 3 → K)) := fun l =>
      hγ_in ⟨l.1, by simpa [J, hI_eq] using l.2⟩
    have hγR : ∀ l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}ᶜ : Set I),
        (fun r => algR.W l.1 r 0) ∈ Submodule.span K ({l_B} : Set (Fin 3 → K)) := fun l =>
      hβ_in ⟨l.1, by simpa [J, hI_eq] using l.2⟩
    have hVR := cross_eight_one_sided_z_kill_w64 algR hm8R l_C l_B hlC_ne hlB_ne hβR hγR
    intro i hi
    have hiR : i ∈ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0} := hI_eq ▸ hi
    have hv0 := hVR i hiR
    ext c; change (∑ r, l_B r * alg.W i r c) = 0
    have h1 := congrFun hv0 c
    simpa [algR, ExactAlgorithm.reflect, Coefficients.reflect, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h1
  have hlBC_ne : l_B ⬝ᵥ l_C ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := exists_dotProduct_eq_one l_C hlC_ne
    let z3 : Fin 3 → K := ![0, 1, 0]
    let zc3 : Fin 3 → K := ![0, 1, 0]
    have ht := alg.trace_identity (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3)
      (vecMulVec l_C (Pi.single (0 : Fin 3) (1 : K))) (vecMulVec zc3 c)
    have hlhs : trace (vecMulVec zc3 c * vecMulVec l_C (Pi.single (0 : Fin 3) (1 : K)) *
        vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply,
        Fin.sum_univ_three, z3, zc3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Fin.zero_ne_one, (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
        ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul]
      simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hc
    have hrhs0 : (∑ i : I, trace (alg.U i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) *
        trace (alg.V i * vecMulVec l_C (Pi.single (0 : Fin 3) (1 : K))) *
        trace (alg.W i * vecMulVec zc3 c)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hV0 : trace (alg.V i * vecMulVec l_C (Pi.single (0 : Fin 3) (1 : K))) = 0 := by
          rw [trace_mul_vecMulVec_ce_w64]
          by_cases hi : i ∈ I_set
          · rw [hV_kill i hi, dotProduct_zero]
          · have hβ_eq : Pi.single (0 : Fin 3) (1 : K) ⬝ᵥ (alg.V i *ᵥ l_C) = alg.V i 0 ⬝ᵥ l_C := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            rw [hβ_eq]
            obtain ⟨b_s, hb_s⟩ := Submodule.mem_span_singleton.mp (hβ_in ⟨i, hi⟩)
            rw [← hb_s, smul_dotProduct, smul_eq_mul, h0, mul_zero]
        rw [hV0, mul_zero, zero_mul]
    rw [hlhs, hrhs0] at ht
    exact one_ne_zero ht
  exact ⟨l_B, l_C, hlB_ne, hlC_ne, hlBC_ne, hβ_in, hγ_in, fun i hi => ⟨hV_kill i hi, hW_kill i hi⟩⟩

theorem cross_eight_norm_z_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (hm8 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard = 8)
    (hu1 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => alg.V l.1 0))) = 1)
    (hv1 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => fun r => alg.W l.1 r 0))) = 1) :
    ∃ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg'.U i r c = 0}
      I_set.ncard = 8 ∧
      (∀ i ∈ I_set, (∀ r : Fin 3, alg'.V i r 2 = 0) ∧ (∀ c : Fin 3, alg'.W i 2 c = 0)) ∧
      (∀ j ∈ I_setᶜ, (∀ c : Fin 2, alg'.V j 0 c.castSucc = 0) ∧ (∀ r : Fin 2, alg'.W j r.castSucc 0 = 0)) := by
  classical
  obtain ⟨l_B, l_C, hlB_ne, hlC_ne, hlBC_ne, hβ_in, hγ_in, hkill⟩ :=
    cross_eight_nonorth_and_z_support_w64 alg hl hm8 hu1 hv1
  let Z0 := coordinateHyperplane l_B
  have hZ02 : finrank K Z0 = 2 := by
    have h := finrank_coordinateHyperplane_add_one l_B hlB_ne
    change finrank K Z0 + 1 = Fintype.card (Fin 3) at h
    rw [Fintype.card_fin] at h; omega
  let bZ0 := Module.finBasisOfFinrankEq K Z0 hZ02
  let z₀ := (bZ0 0).1; let z₁ := (bZ0 1).1
  let z₂ := (l_B ⬝ᵥ l_C)⁻¹ • l_C
  have hz₂_dot : l_B ⬝ᵥ z₂ = 1 := by simp [z₂, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hlBC_ne]
  have hz₀_dot : l_B ⬝ᵥ z₀ = 0 := LinearMap.mem_ker.mp (bZ0 0).2
  have hz₁_dot : l_B ⬝ᵥ z₁ = 0 := LinearMap.mem_ker.mp (bZ0 1).2
  have hli01 : LinearIndependent K ![z₀, z₁] := by
    convert LinearIndependent.map' bZ0.linearIndependent Z0.subtype (Submodule.ker_subtype Z0)
    ext k; fin_cases k <;> rfl
  have hli3 : LinearIndependent K ![z₀, z₁, z₂] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    have h2_dot : l_B ⬝ᵥ (∑ k : Fin 3, f k • ![z₀, z₁, z₂] k) = f 2 := by
      rw [Fin.sum_univ_three]
      change l_B ⬝ᵥ (f 0 • z₀ + f 1 • z₁ + f 2 • z₂) = f 2
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hz₀_dot, hz₁_dot, hz₂_dot, mul_zero, zero_add, mul_one]
    have hf2 : f 2 = 0 := by rw [hf, dotProduct_zero] at h2_dot; exact h2_dot.symm
    have h01_sum : f 0 • z₀ + f 1 • z₁ = 0 := by
      have hs := hf; simp only [Fin.sum_univ_three, hf2, zero_smul, add_zero] at hs; exact hs
    have h01 := LinearIndependent.pair_iff.mp hli01 (f 0) (f 1) h01_sum
    intro k; fin_cases k <;> [exact h01.1; exact h01.2; exact hf2]
  let M_cols : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun r c => ![z₀, z₁, z₂] c r)
  have hM_inj : Function.Injective M_cols.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv' : ∑ c : Fin 3, v c • ![z₀, z₁, z₂] c = 0 := by
      rw [← show M_cols *ᵥ v = ∑ c : Fin 3, v c • ![z₀, z₁, z₂] c from by
        ext r; simp [M_cols, Matrix.mulVec, dotProduct, mul_comm]]
      exact LinearMap.mem_ker.mp hv
    ext c; exact Fintype.linearIndependent_iff.mp hli3 v hv' c
  let eM := LinearEquiv.ofBijective M_cols.mulVecLin ⟨hM_inj, LinearMap.injective_iff_surjective.mp hM_inj⟩
  let M_unit : (Matrix (Fin 3) (Fin 3) K)ˣ :=
    ⟨M_cols, eM.symm.toLinearMap.toMatrix',
      by apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact LinearMap.ext eM.apply_symm_apply,
      by apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact LinearMap.ext eM.symm_apply_apply⟩
  let PZ := M_unit⁻¹
  let alg' := zConjAlgW64 alg PZ
  have hPZ_inv : (↑(PZ⁻¹) : Matrix (Fin 3) (Fin 3) K) = M_cols := rfl
  have hM_mul_e2 : M_cols *ᵥ Pi.single (2 : Fin 3) (1 : K) = z₂ := by
    ext r; simp [M_cols, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.sum_univ_three]
  have hPZ_row2 : ∀ c : Fin 3, (↑PZ : Matrix (Fin 3) (Fin 3) K) 2 c = l_B c := by
    have hvec : l_B ᵥ* (↑(PZ⁻¹) : Matrix (Fin 3) (Fin 3) K) = (Pi.single (2 : Fin 3) (1 : K) : Fin 3 → K) := by
      ext k; fin_cases k
      · change l_B ⬝ᵥ z₀ = (Pi.single (2 : Fin 3) (1 : K) : Fin 3 → K) 0
        rw [Pi.single_eq_of_ne (by decide), hz₀_dot]
      · change l_B ⬝ᵥ z₁ = (Pi.single (2 : Fin 3) (1 : K) : Fin 3 → K) 1
        rw [Pi.single_eq_of_ne (by decide), hz₁_dot]
      · change l_B ⬝ᵥ z₂ = (Pi.single (2 : Fin 3) (1 : K) : Fin 3 → K) 2
        rw [Pi.single_eq_same, hz₂_dot]
    have h2 := congrArg (fun v => v ᵥ* (↑PZ : Matrix (Fin 3) (Fin 3) K)) hvec
    rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] at h2
    intro c; have hc := congrFun h2 c
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hc.symm
  have hPZ_z2 : (↑PZ : Matrix (Fin 3) (Fin 3) K) *ᵥ z₂ = Pi.single (2 : Fin 3) (1 : K) := by
    rw [← hM_mul_e2, ← hPZ_inv, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  refine ⟨alg', hm8, fun i hi => ⟨fun r => ?_, fun c => ?_⟩, fun j hj => ⟨fun c => ?_, fun r => ?_⟩⟩
  · change (alg.V i * M_cols) r 2 = 0
    have heq : (alg.V i * M_cols) r 2 = ((alg.V i) *ᵥ z₂) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, M_cols]
    rw [heq]; change (alg.V i *ᵥ ((l_B ⬝ᵥ l_C)⁻¹ • l_C)) r = 0
    rw [Matrix.mulVec_smul, (hkill i hi).1, smul_zero, Pi.zero_apply]
  · change ((↑PZ : Matrix (Fin 3) (Fin 3) K) * alg.W i) 2 c = 0
    simp only [Matrix.mul_apply, hPZ_row2]
    exact congrFun (hkill i hi).2 c
  · change (alg.V j * M_cols) 0 c.castSucc = 0
    obtain ⟨b_s, hb_s⟩ := Submodule.mem_span_singleton.mp (hβ_in ⟨j, hj⟩)
    have hrow : (alg.V j * M_cols) 0 c.castSucc = (b_s • l_B) ⬝ᵥ ![z₀, z₁, z₂] c.castSucc := by
      simp only [Matrix.mul_apply, dotProduct, M_cols, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun hb_s k; change b_s * l_B k = alg.V j 0 k at hk; rw [Pi.smul_apply, smul_eq_mul, hk]
    rw [hrow, smul_dotProduct, smul_eq_mul]
    fin_cases c <;> simp [hz₀_dot, hz₁_dot]
  · change ((↑PZ : Matrix (Fin 3) (Fin 3) K) * alg.W j) r.castSucc 0 = 0
    obtain ⟨c_s, hc_s⟩ := Submodule.mem_span_singleton.mp (hγ_in ⟨j, hj⟩)
    have hmul : ((↑PZ : Matrix (Fin 3) (Fin 3) K) * alg.W j) r.castSucc 0 =
        ((↑PZ : Matrix (Fin 3) (Fin 3) K) *ᵥ (fun s => alg.W j s 0)) r.castSucc := rfl
    rw [hmul, ← hc_s, Matrix.mulVec_smul, show l_C = (l_B ⬝ᵥ l_C) • z₂ from by
      simp [z₂, smul_smul, mul_inv_cancel₀ hlBC_ne], Matrix.mulVec_smul, hPZ_z2]
    fin_cases r <;> simp [Pi.single_apply]

end CrossEightAuxW64

end MMRank.ExactAlgorithm

