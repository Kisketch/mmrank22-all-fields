import Cap.WP1A_CrossPrereq
import MMRank.TwoByTwoLengthBound

set_option autoImplicit false




set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section CrossCapacityBudgetsW64

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private lemma trace_mul_vecMulVec_cb_w64 {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q K) (y : Q → K) (x : P → K) :
    trace (M * vecMulVec y x) = x ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma trace_vecMulVec_mul_cb_w64 {P Q : Type*} [Fintype P] [Fintype Q]
    (a : P → K) (b : Q → K) (M : Matrix Q P K) :
    trace (vecMulVec a b * M) = b ⬝ᵥ (M *ᵥ a) := by
  rw [trace_mul_comm, trace_mul_vecMulVec_cb_w64]

private def tripleConjCbW64 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (PX PY PZ : (Matrix (Fin 3) (Fin 3) K)ˣ) :
    ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I where
  U i := (↑PX : Matrix (Fin 3) (Fin 3) K) * alg.U i * (↑(PY⁻¹) : Matrix (Fin 3) (Fin 3) K)
  V i := (↑PY : Matrix (Fin 3) (Fin 3) K) * alg.V i * (↑(PZ⁻¹) : Matrix (Fin 3) (Fin 3) K)
  W i := (↑PZ : Matrix (Fin 3) (Fin 3) K) * alg.W i * (↑(PX⁻¹) : Matrix (Fin 3) (Fin 3) K)
  exact_formula A B := by
    let PXm : Matrix (Fin 3) (Fin 3) K := ↑PX; let PXim : Matrix (Fin 3) (Fin 3) K := ↑(PX⁻¹)
    let PYm : Matrix (Fin 3) (Fin 3) K := ↑PY; let PYim : Matrix (Fin 3) (Fin 3) K := ↑(PY⁻¹)
    let PZm : Matrix (Fin 3) (Fin 3) K := ↑PZ; let PZim : Matrix (Fin 3) (Fin 3) K := ↑(PZ⁻¹)
    have hU : ∀ i, trace ((PXm * alg.U i * PYim) * A) = trace (alg.U i * (PYim * A * PXm)) := fun i => by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm PXm]; simp only [Matrix.mul_assoc]
    have hV : ∀ i, trace ((PYm * alg.V i * PZim) * B) = trace (alg.V i * (PZim * B * PYm)) := fun i => by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm PYm]; simp only [Matrix.mul_assoc]
    have he := alg.exact_formula (PYim * A * PXm) (PZim * B * PYm)
    change (PZim * B * PYm) * (PYim * A * PXm) = ∑ i, _ • alg.W i at he
    have hlhs : PZm * ((PZim * B * PYm) * (PYim * A * PXm)) * PXim = B * A := by
      have hX : PXm * PXim = 1 := by simp [PXm, PXim, ← Units.val_mul]
      have hY : PYm * PYim = 1 := by simp [PYm, PYim, ← Units.val_mul]
      have hZ : PZm * PZim = 1 := by simp [PZm, PZim, ← Units.val_mul]
      calc PZm * ((PZim * B * PYm) * (PYim * A * PXm)) * PXim
          = ((PZm * PZim) * B * (PYm * PYim) * A) * (PXm * PXim) := by simp only [Matrix.mul_assoc]
        _ = B * A := by rw [hZ, hY, hX, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    have hrhs := congrArg (fun M => PZm * M * PXim) he
    rw [hlhs, Matrix.mul_sum, Matrix.sum_mul] at hrhs; rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul]; rw [← hU i, ← hV i]

private lemma unit_with_first_col_w64 (v₀ : Fin 3 → K) (hv₀ : v₀ ≠ 0) :
    ∃ M : (Matrix (Fin 3) (Fin 3) K)ˣ, (↑M : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 (1 : K) = v₀ := by
  have hex1 : ∃ v₁ : Fin 3 → K, v₁ ∉ Submodule.span K ({v₀} : Set (Fin 3 → K)) :=
    extend_vec_outside_span_w62 (Submodule.span K {v₀}) ((finrank_span_singleton hv₀).trans_le (by decide))
  obtain ⟨v₁, hv₁⟩ := hex1
  have hli01 : LinearIndependent K ![v₀, v₁] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    by_cases hb : b = 0
    · rw [hb, zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.mp hab).resolve_right hv₀, hb⟩
    · exfalso; apply hv₁; rw [Submodule.mem_span_singleton]; refine ⟨-(b⁻¹) * a, ?_⟩
      have h1 : b • v₁ = -(a • v₀) := eq_neg_of_add_eq_zero_right hab
      calc (-(b⁻¹) * a) • v₀ = b⁻¹ • (-(a • v₀)) := by rw [neg_mul, neg_smul, smul_neg, smul_smul]
        _ = b⁻¹ • (b • v₁) := by rw [← h1]
        _ = v₁ := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
  obtain ⟨M, hM0, _⟩ := exists_unit_cols_from_pair_w62 v₀ v₁ hli01
  refine ⟨M, ?_⟩; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, congrFun hM0 i]

lemma mem_crossSubspace_e0_iff_w64 (M : Matrix (Fin 3) (Fin 3) K) :
    M ∈ crossSubspace (Pi.single 0 (1 : K)) (Pi.single 0 (1 : K)) ↔
      ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → M r c = 0 := by
  constructor
  · rintro ⟨f, g, rfl⟩ r c hr hc; simp [vecMulVec, Pi.single_apply, hr, hc]
  · intro h
    refine ⟨fun c => M 0 c, fun r => if r = 0 then 0 else M r 0, Matrix.ext fun r c => ?_⟩
    by_cases hr : r = 0 <;> by_cases hc : c = 0 <;> simp [vecMulVec, Pi.single_apply, hr, hc]
    exact h r c hr hc

theorem cross_capacity_norm_unit_w64 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (x₀ z₁ : Fin 3 → K) (hx₀ : x₀ ≠ 0) (hz₁ : z₁ ≠ 0) :
    ∃ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      {i : I | alg.W i ∈ crossSubspace x₀ z₁} =
        {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg'.U i r c = 0} := by
  obtain ⟨MX, hMX⟩ := unit_with_first_col_w64 z₁ hz₁
  obtain ⟨MY, hMY⟩ := unit_with_first_col_w64 x₀ hx₀
  let PY : (Matrix (Fin 3) (Fin 3) K)ˣ :=
    ⟨(↑MY : Matrix (Fin 3) (Fin 3) K).transpose, (↑(MY⁻¹) : Matrix (Fin 3) (Fin 3) K).transpose,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  let alg' := tripleConjCbW64 alg.rotate.rotate (MX⁻¹) PY 1
  refine ⟨alg', Set.ext fun i => ?_⟩
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, ← mem_crossSubspace_e0_iff_w64]
  change alg.W i ∈ crossSubspace x₀ z₁ ↔
    (↑(MX⁻¹) : Matrix (Fin 3) (Fin 3) K) * alg.W i * (↑(PY⁻¹) : Matrix (Fin 3) (Fin 3) K) ∈
      crossSubspace (Pi.single 0 (1 : K)) (Pi.single 0 (1 : K))
  have he0_X : (↑(MX⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ z₁ = Pi.single 0 (1 : K) := by
    have h := congrArg (fun v => (↑(MX⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMX
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h; exact h.symm
  have he0_Y : x₀ ᵥ* (↑(PY⁻¹) : Matrix (Fin 3) (Fin 3) K) = Pi.single 0 (1 : K) := by
    have h := congrArg (fun v => (↑(MY⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMY
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h
    ext c; change (∑ r, x₀ r * (↑(MY⁻¹) : Matrix (Fin 3) (Fin 3) K).transpose r c) = _
    rw [h]; simp [Matrix.transpose_apply, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hmul : ∀ (A B : Matrix (Fin 3) (Fin 3) K) (p q : Fin 3 → K),
      A * vecMulVec p q * B = vecMulVec (A *ᵥ p) (q ᵥ* B) := fun A B p q => by
    ext r c
    calc (A * vecMulVec p q * B) r c
        = ∑ l : Fin 3, (∑ k : Fin 3, A r k * (p k * q l)) * B l c := by
          simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply]
      _ = ∑ k : Fin 3, ∑ l : Fin 3, (A r k * p k) * (q l * B l c) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = (vecMulVec (A *ᵥ p) (q ᵥ* B)) r c := by
          simp only [vecMulVec, Matrix.of_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
  constructor
  · rintro ⟨f, g, hW⟩
    refine ⟨f ᵥ* (↑(PY⁻¹) : Matrix (Fin 3) (Fin 3) K), (↑(MX⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ g, ?_⟩
    rw [hW, Matrix.mul_add, Matrix.add_mul, hmul, hmul, he0_X, he0_Y]
  · rintro ⟨f', g', hW'⟩
    have hinv : alg.W i = (↑MX : Matrix (Fin 3) (Fin 3) K) * ((↑(MX⁻¹) : Matrix (Fin 3) (Fin 3) K) * alg.W i *
        (↑(PY⁻¹) : Matrix (Fin 3) (Fin 3) K)) * (↑PY : Matrix (Fin 3) (Fin 3) K) := by
      simp only [Matrix.mul_assoc]; rw [Units.inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [hinv, hW', Matrix.mul_add, Matrix.add_mul, hmul, hmul, hMX]
    refine ⟨f' ᵥ* (↑PY : Matrix (Fin 3) (Fin 3) K), (↑MX : Matrix (Fin 3) (Fin 3) K) *ᵥ g', ?_⟩
    have hx_eq : (Pi.single 0 (1 : K) : Fin 3 → K) ᵥ* (↑PY : Matrix (Fin 3) (Fin 3) K) = x₀ := by
      have h := congrArg (fun v => v ᵥ* (↑PY : Matrix (Fin 3) (Fin 3) K)) he0_Y.symm
      rwa [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] at h
    rw [hx_eq]

lemma pick_span_basis_subset_w64 {J V : Type*} [Fintype J] [AddCommGroup V] [Module K V] (v : J → V) :
    ∀ k ≤ finrank K (Submodule.span K (Set.range v)),
      ∃ S : Finset J, S.card = k ∧ LinearIndependent K (fun j : S => v j.1) := by
  intro k; induction k with
  | zero => intro _; refine ⟨∅, rfl, linearIndependent_empty_type⟩
  | succ k ih =>
    intro hle
    obtain ⟨S, hcard, hli⟩ := ih (Nat.le_of_succ_le hle)
    have hlt : Submodule.span K (Set.range (fun j : S => v j.1)) < Submodule.span K (Set.range v) := by
      apply lt_of_le_of_ne (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, rfl⟩))
      intro heq
      have hd := finrank_span_eq_card hli
      rw [Fintype.card_coe, hcard, heq] at hd; omega
    obtain ⟨w, hw_mem, hw_not⟩ := SetLike.exists_of_lt hlt
    have hex : ∃ j₀ : J, v j₀ ∉ Submodule.span K (Set.range (fun j : S => v j.1)) := by
      by_contra! hall
      apply hw_not
      have hsp : Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (fun j : S => v j.1)) :=
        Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hall j)
      exact hsp hw_mem
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_not : j₀ ∉ S := fun hm => hj₀ (Submodule.subset_span ⟨⟨j₀, hm⟩, rfl⟩)
    refine ⟨insert j₀ S, Finset.card_insert_of_notMem hj₀_not ▸ hcard ▸ rfl, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro f hf ⟨j, hj⟩
    have hf_split : f ⟨j₀, Finset.mem_insert_self _ _⟩ • v j₀ +
        ∑ i : S, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • v i.1 = 0 := by
      rw [← hf]
      have hs := Finset.add_sum_erase Finset.univ
        (fun x : (insert j₀ S : Finset J) => f x • v x.1) (Finset.mem_univ ⟨j₀, Finset.mem_insert_self _ _⟩)
      rw [← hs]; congr 1
      exact Finset.sum_bij (fun i _ => ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => hj₀_not (by have heq : i.1 = j₀ := congrArg Subtype.val h; exact heq ▸ i.2), Finset.mem_univ _⟩)
        (fun x y _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun y hy => ⟨⟨y.1, (Finset.mem_insert.mp y.2).resolve_left fun h =>
          (Finset.mem_erase.mp hy).1 (Subtype.ext h)⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ => rfl
    have hfz0 : f ⟨j₀, Finset.mem_insert_self _ _⟩ = 0 := by
      by_contra hnz; apply hj₀
      have h1 : v j₀ = -((f ⟨j₀, Finset.mem_insert_self _ _⟩)⁻¹ •
          ∑ i : S, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • v i.1) := by
        have := eq_neg_of_add_eq_zero_left hf_split
        have := congrArg (fun z => (f ⟨j₀, Finset.mem_insert_self _ _⟩)⁻¹ • z) this
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_neg] at this
      rw [h1]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    rw [hfz0, zero_smul, zero_add] at hf_split
    have hrest := Fintype.linearIndependent_iff.mp hli (fun i : S => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hf_split
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact hfz0
    · exact hrest ⟨j, hjS⟩

lemma dual_basis_for_subset_w64 {J : Type*} [Fintype J] (v : J → Fin 3 → K)
    (S : Finset J) (hli : LinearIndependent K (fun j : S => v j.1)) :
    ∃ b : S → (Fin 3 → K), ∀ q p : S, v q.1 ⬝ᵥ b p = if q = p then 1 else 0 := by
  let V_S := Submodule.span K (Set.range (fun j : S => v j.1))
  let bV : Basis S K V_S := Basis.span hli
  obtain ⟨W, hcpl⟩ := Submodule.exists_isCompl V_S
  let proj := V_S.projectionOnto W hcpl
  refine ⟨fun p c => bV.coord p (proj (Pi.single c (1 : K))), fun q p => ?_⟩
  have hv_sum : v q.1 = ∑ c : Fin 3, v q.1 c • Pi.single c (1 : K) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : v q.1 ⬝ᵥ (fun c => bV.coord p (proj (Pi.single c (1 : K)))) = bV.coord p (proj (v q.1)) := by
    conv_rhs => rw [hv_sum, map_sum, map_sum]
    rw [dotProduct]; exact Finset.sum_congr rfl fun c _ => by rw [map_smul, map_smul, smul_eq_mul]
  rw [h1]
  have hmem : v q.1 ∈ V_S := Submodule.subset_span ⟨q, rfl⟩
  have hpj : proj (v q.1) = ⟨v q.1, hmem⟩ := V_S.projectionOnto_apply_left hcpl ⟨v q.1, hmem⟩
  rw [hpj, ← Basis.span_apply hli q, bV.coord_apply, bV.repr_self, Finsupp.single_apply] <;> simp [eq_comm]

lemma cross_uv_substitution_le_ten_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21) :
    let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
    let J : Set I := I_setᶜ
    let β : J → (Fin 3 → K) := fun l => alg.V l.1 0
    let γ : J → (Fin 3 → K) := fun l => fun r => alg.W l.1 r 0
    11 + finrank K (Submodule.span K (Set.range β)) + finrank K (Submodule.span K (Set.range γ)) ≤
      21 - I_set.ncard := by
  classical
  intro I_set J β γ
  let u := finrank K (Submodule.span K (Set.range β))
  let v := finrank K (Submodule.span K (Set.range γ))
  obtain ⟨J_B, hJB_card, hJB_li⟩ := pick_span_basis_subset_w64 β u le_rfl
  obtain ⟨b_dual, hb_dual⟩ := dual_basis_for_subset_w64 β J_B hJB_li
  let A_in : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 3) (Fin 3) K := fun A2 =>
    Matrix.of fun r c => if hr : r = 0 then 0 else if hc : c = 0 then 0 else A2 ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
  have hU_kill : ∀ i ∈ I_set, ∀ A2, trace (alg.U i * A_in A2) = 0 := fun i hi A2 => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_in, Matrix.of_apply]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = 0 <;> by_cases hr : r = 0 <;> simp [hc, hr]
    exact Or.inl (hi r c hr hc)
  have hrel0 : ∀ A2 : Matrix (Fin 2) (Fin 2) K, ∀ b c : Fin 3 → K,
      (∑ l : J, (trace (alg.U l.1 * A_in A2) * (β l ⬝ᵥ b)) * (γ l ⬝ᵥ c)) = 0 := fun A2 b c => by
    have h0 := alg.trace_identity (A_in A2) (vecMulVec b (Pi.single 0 (1 : K))) (vecMulVec (Pi.single 0 (1 : K)) c)
    have hlhs : vecMulVec (Pi.single 0 (1 : K)) c * vecMulVec b (Pi.single 0 (1 : K)) * A_in A2 = 0 := by
      have hBA : vecMulVec b (Pi.single 0 (1 : K)) * A_in A2 = 0 := by
        ext r s; simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, A_in, Matrix.zero_apply]
        rw [Finset.sum_eq_zero]; intro k _; by_cases hk : k = 0 <;> simp [hk]
      rw [Matrix.mul_assoc, hBA, Matrix.mul_zero]
    rw [hlhs, Matrix.trace_zero] at h0
    have h0_not : (∑ i ∈ Finset.univ.filter (fun i : I => i ∉ J),
        trace (alg.U i * A_in A2) * trace (alg.V i * vecMulVec b (Pi.single 0 (1 : K))) *
          trace (alg.W i * vecMulVec (Pi.single 0 (1 : K)) c)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiI : i ∈ I_set := not_not.mp (Finset.mem_filter.mp hi).2
        rw [hU_kill i hiI A2, zero_mul, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J), h0_not, add_zero] at h0
    refine (Finset.sum_bij (fun l _ => l.1) (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun l _ => by
        have hV : trace (alg.V l.1 * vecMulVec b (Pi.single 0 (1 : K))) = β l ⬝ᵥ b := by
          rw [trace_mul_vecMulVec_cb_w64]; simp [β, dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_mul, Finset.mul_sum]
        have hW : trace (alg.W l.1 * vecMulVec (Pi.single 0 (1 : K)) c) = γ l ⬝ᵥ c := by
          rw [trace_mul_vecMulVec_cb_w64, dotProduct_comm]; simp [γ, dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [hV, hW]).trans h0.symm
  have hγ_rest : Submodule.span K (Set.range γ) =
      Submodule.span K (Set.range (fun l : {l : J // l ∉ J_B} => γ l.1)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact Submodule.subset_span ⟨l.1, rfl⟩))
    rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩
    by_cases hqB : q ∈ J_B
    · have hex_rc : ∃ r c : Fin 3, r ≠ 0 ∧ c ≠ 0 ∧ alg.U q.1 r c ≠ 0 := by
        by_contra! hall; exact q.2 hall
      obtain ⟨r, c, hr, hc, hrc⟩ := hex_rc
      let A2 : Matrix (Fin 2) (Fin 2) K := Matrix.single ⟨c.1 - 1, by omega⟩ ⟨r.1 - 1, by omega⟩ 1
      have htr_q : trace (alg.U q.1 * A_in A2) = alg.U q.1 r c := by
        fin_cases r <;> fin_cases c <;> first
          | exact absurd rfl hr
          | exact absurd rfl hc
          | simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_in, A2, Matrix.of_apply,
              Matrix.single_apply, Fin.sum_univ_three]
      have h_eq : γ q = -∑ l : {l : J // l ∉ J_B},
          ((alg.U q.1 r c)⁻¹ * (trace (alg.U l.1.1 * A_in A2) * (β l.1 ⬝ᵥ b_dual ⟨q, hqB⟩))) • γ l.1 := by
        ext k
        have hk := hrel0 A2 (b_dual ⟨q, hqB⟩) (Pi.single k 1)
        have hsum_B : ∑ l ∈ J_B, (trace (alg.U l.1 * A_in A2) * (β l ⬝ᵥ b_dual ⟨q, hqB⟩)) * (γ l ⬝ᵥ Pi.single k (1 : K)) =
            alg.U q.1 r c * γ q k := by
          rw [Finset.sum_eq_single q]; · rw [hb_dual ⟨q, hqB⟩ ⟨q, hqB⟩, if_pos rfl, htr_q]; simp [dotProduct, Pi.single_apply]
          · intro l hl hql; rw [hb_dual ⟨l, hl⟩ ⟨q, hqB⟩, if_neg (fun h => hql (congrArg Subtype.val h))]; simp
          · intro hm; exact False.elim (hm hqB)
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : J => l ∈ J_B),
          Finset.filter_mem_eq_inter, Finset.univ_inter, hsum_B] at hk
        have h1 := eq_neg_of_add_eq_zero_left hk
        have h2 := congrArg ((alg.U q.1 r c)⁻¹ * ·) h1
        rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul, mul_neg, Finset.mul_sum] at h2
        rw [h2, Pi.neg_apply, Finset.sum_apply]; congr 1
        exact (Finset.sum_bij (fun l _ => l.1) (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          fun l _ => by simp [dotProduct, Pi.single_apply, smul_eq_mul]; ring).symm
      rw [h_eq]; exact Submodule.neg_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    · exact Submodule.subset_span ⟨⟨q, hqB⟩, rfl⟩
  let J_rest := {l : J // l ∉ J_B}
  obtain ⟨J_C_sub, hJC_card, hJC_li⟩ := pick_span_basis_subset_w64 (fun l : J_rest => γ l.1) v
    (by rw [← hγ_rest])
  obtain ⟨c_dual, hc_dual⟩ := dual_basis_for_subset_w64 (fun l : J_rest => γ l.1) J_C_sub hJC_li
  let J_C : Finset J := J_C_sub.image Subtype.val
  have hJC_disj : Disjoint J_B J_C := Finset.disjoint_right.mpr fun l hl => by
    rcases Finset.mem_image.mp hl with ⟨l', _, rfl⟩; exact l'.2
  have hJC_card_eq : J_C.card = v := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hJC_card]
  let J_rem := {l : J // l ∉ J_B ∧ l ∉ J_C}
  let e_inc : Fin 2 → Fin 3 := Fin.succ
  let B_emb : Matrix (Fin 3) (Fin 2) K →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun B2 => Matrix.of fun r k =>
        if k = 0 then (-∑ q : J_B, (∑ r' : Fin 3, ∑ j : Fin 2, alg.V q.1.1 j.succ r' * B2 r' j) • b_dual q) r
        else B2 r ⟨k.1 - 1, by omega⟩
      map_add' := fun B₁ B₂ => by
        ext r k; by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, Matrix.of_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          simp_rw [add_mul]; rw [Finset.sum_add_distrib]; ring
        · simp [hk]
      map_smul' := fun s B₂ => by
        ext r k; by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, Matrix.of_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.smul_apply, RingHom.id_apply]
          rw [mul_neg, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun q _ => by
            rw [← mul_assoc s]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        · simp [hk] }
  have hB_kill_JB : ∀ (q : J_B) (B2 : Matrix (Fin 3) (Fin 2) K), trace (alg.V q.1.1 * B_emb B2) = 0 := fun q B2 => by
    have hsplit : trace (alg.V q.1.1 * B_emb B2) =
        (∑ r : Fin 3, alg.V q.1.1 0 r * (B_emb B2) r 0) +
        (∑ r' : Fin 3, ∑ j : Fin 2, alg.V q.1.1 j.succ r' * B2 r' j) := by
      have hk1 : ∀ r : Fin 3, (B_emb B2) r 1 = B2 r 0 := fun r => by simp [B_emb]
      have hk2 : ∀ r : Fin 3, (B_emb B2) r 2 = B2 r 1 := fun r => by simp [B_emb]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hk1, hk2,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    have hdot : (∑ r : Fin 3, alg.V q.1.1 0 r * (B_emb B2) r 0) =
        -(∑ r' : Fin 3, ∑ j : Fin 2, alg.V q.1.1 j.succ r' * B2 r' j) := by
      have h1 : ∀ r : Fin 3, (B_emb B2) r 0 =
          -∑ q' : J_B, (∑ r' : Fin 3, ∑ j : Fin 2, alg.V q'.1.1 j.succ r' * B2 r' j) * b_dual q' r := fun r => by
        simp [B_emb]
      simp_rw [h1, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hqb : ∀ q' : J_B, (∑ r : Fin 3, alg.V q.1.1 0 r *
          ((∑ r' : Fin 3, ∑ j : Fin 2, alg.V q'.1.1 j.succ r' * B2 r' j) * b_dual q' r)) =
          (∑ r' : Fin 3, ∑ j : Fin 2, alg.V q'.1.1 j.succ r' * B2 r' j) * (β q.1 ⬝ᵥ b_dual q') := fun q' => by
        rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by change _ = _ * (alg.V q.1.1 0 r * b_dual q' r); ring
      simp_rw [hqb, hb_dual q]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hqq'; simp [Ne.symm hqq']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsplit, hdot, neg_add_cancel]
  let π_W : Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 2) K :=
    { toFun := fun M => Matrix.of fun r j =>
        M r j.succ - ∑ q : J_C_sub, (∑ s : Fin 3, M s 0 * c_dual q s) * alg.W q.1.1.1 r j.succ
      map_add' := fun M₁ M₂ => by ext r j; simp [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun s M => by
        ext r j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, RingHom.id_apply]
        rw [mul_sub, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun q _ => by
          rw [← mul_assoc s]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring }
  have hW_kill_JC : ∀ (q : J_C_sub) (l : J), l = q.1.1 → π_W (alg.W l.1) = 0 := fun q l hlq => by
    subst hlq; ext r j
    change alg.W q.1.1.1 r j.succ - ∑ q' : J_C_sub, (∑ s : Fin 3, alg.W q.1.1.1 s 0 * c_dual q' s) * alg.W q'.1.1.1 r j.succ = 0
    have hsum : (∑ q' : J_C_sub, (∑ s : Fin 3, alg.W q.1.1.1 s 0 * c_dual q' s) * alg.W q'.1.1.1 r j.succ) =
        alg.W q.1.1.1 r j.succ := by
      have hc : ∀ q' : J_C_sub, (∑ s : Fin 3, alg.W q.1.1.1 s 0 * c_dual q' s) = if q = q' then 1 else 0 := fun q' => by
        by_cases hqq' : q = q' <;> simp only [hqq', ↓reduceIte]
        · simpa [γ, dotProduct, hqq'] using hc_dual q' q'
        · simpa [γ, dotProduct, hqq'] using hc_dual q q'
      simp_rw [hc]; rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hqq'; simp [Ne.symm hqq']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsum, sub_self]
  let U' : J_rem → Matrix (Fin 2) (Fin 2) K := fun l => Matrix.of fun j i => alg.U l.1.1 j.succ i.succ
  let V' : J_rem → Matrix (Fin 2) (Fin 3) K := fun l =>
    Matrix.of fun k r => (fun B2 : Matrix (Fin 3) (Fin 2) K => trace (alg.V l.1.1 * B_emb B2)) (Matrix.single r k 1)
  have hV'_tr : ∀ (l : J_rem) (B2 : Matrix (Fin 3) (Fin 2) K), trace (V' l * B2) = trace (alg.V l.1.1 * B_emb B2) := fun l B2 => by
    have hB2 : B2 = ∑ r : Fin 3, ∑ k : Fin 2, B2 r k • Matrix.single r k (1 : K) := by
      ext r₀ k₀; fin_cases r₀ <;> fin_cases k₀ <;>
        simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    conv_lhs => rw [hB2, Matrix.mul_sum]
    conv_rhs => rw [hB2, map_sum]
    simp only [Matrix.trace_sum, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_smul, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1; simp [V', Matrix.trace_mul_single]
  let W' : J_rem → Matrix (Fin 3) (Fin 2) K := fun l => π_W (alg.W l.1.1)
  let alg223 : ExactAlgorithm K (Fin 2) (Fin 2) (Fin 3) J_rem :=
    { U := U', V := V', W := W'
      exact_formula := fun A2 B2 => by
        have hBA_col0 : ∀ s : Fin 3, (B_emb B2 * A_in A2) s 0 = 0 := fun s => by
          simp only [Matrix.mul_apply, A_in, Matrix.of_apply]
          exact Finset.sum_eq_zero fun k _ => by simp
        have hBA_eq : π_W (B_emb B2 * A_in A2) = B2 * A2 := by
          ext r j
          change (B_emb B2 * A_in A2) r j.succ - ∑ q : J_C_sub, (∑ s : Fin 3, (B_emb B2 * A_in A2) s 0 * c_dual q s) * _ = (B2 * A2) r j
          have hz : (∑ q : J_C_sub, (∑ s : Fin 3, (B_emb B2 * A_in A2) s 0 * c_dual q s) * alg.W q.1.1.1 r j.succ) = 0 :=
            Finset.sum_eq_zero fun q _ => by rw [Finset.sum_eq_zero (fun s _ => by rw [hBA_col0 s, zero_mul]), zero_mul]
          rw [hz, sub_zero]; simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, B_emb, A_in, Matrix.of_apply]
          simp [Fin.succ_ne_zero]
        rw [← hBA_eq, alg.exact_formula (A_in A2) (B_emb B2)]; change π_W (∑ i : I, _) = _
        rw [map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J)]
        have h0_I : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
            π_W ((trace (alg.U i * A_in A2) * trace (alg.V i * B_emb B2)) • alg.W i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hiI : i ∈ I_set := not_not.mp (Finset.mem_filter.mp hi).2
            rw [hU_kill i hiI A2, zero_mul, zero_smul, map_zero]
        rw [h0_I, add_zero]
        have h_J : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ J),
            π_W ((trace (alg.U i * A_in A2) * trace (alg.V i * B_emb B2)) • alg.W i)) =
            ∑ l : J, (trace (alg.U l.1 * A_in A2) * trace (alg.V l.1 * B_emb B2)) • π_W (alg.W l.1) :=
          (Finset.sum_bij (fun l _ => l.1) (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
            fun l _ => (map_smul π_W _ _).symm).symm
        rw [h_J, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : J => l ∉ J_B ∧ l ∉ J_C)]
        have h0_JBJC : (∑ l ∈ Finset.univ.filter (fun l : J => ¬ (l ∉ J_B ∧ l ∉ J_C)),
            (trace (alg.U l.1 * A_in A2) * trace (alg.V l.1 * B_emb B2)) • π_W (alg.W l.1)) = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hnot := (Finset.mem_filter.mp hl).2; rw [not_and_or, not_not, not_not] at hnot
            rcases hnot with hlB | hlC
            · rw [hB_kill_JB ⟨l, hlB⟩ B2, mul_zero, zero_smul]
            · rcases Finset.mem_image.mp hlC with ⟨q, hq, hql⟩
              rw [hW_kill_JC ⟨q, hq⟩ l hql.symm, smul_zero]
        rw [h0_JBJC, add_zero]
        refine (Finset.sum_bij (fun l _ => l.1) (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          fun l _ => ?_).symm
        have hU' : trace (U' l * A2) = trace (alg.U l.1.1 * A_in A2) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, U', A_in, Matrix.of_apply,
            Fin.sum_univ_three, Fin.sum_univ_two]
          norm_num
        rw [hU', hV'_tr l B2] }
  have h11 := alg223.length_22n_ge_ceil
  have hcard_J : Fintype.card J = 21 - I_set.ncard := by
    have hs := I_set.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card, hl] at hs
    change I_set.ncard + J.ncard = 21 at hs
    rw [← Set.fintypeCard_eq_ncard J] at hs; omega
  have hcard_rem : Fintype.card J_rem + u + v = Fintype.card J := by
    have hdisj : Disjoint (Finset.univ.filter (fun l : J => l ∈ J_B)) (Finset.univ.filter (fun l : J => l ∈ J_C)) :=
      Finset.disjoint_left.mpr fun l h1 h2 => Finset.disjoint_left.mp hJC_disj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hJB_f : Finset.univ.filter (fun l : J => l ∈ J_B) = J_B := by ext l; simp
    have hJC_f : Finset.univ.filter (fun l : J => l ∈ J_C) = J_C := by ext l; simp
    have huni : J_B ∪ J_C ∪ Finset.univ.filter (fun l : J => l ∉ J_B ∧ l ∉ J_C) = Finset.univ := by
      ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : l ∈ J_B; left; left; exact h1; by_cases h2 : l ∈ J_C; left; right; exact h2; right; exact ⟨h1, h2⟩
    have hdisj2 : Disjoint (J_B ∪ J_C) (Finset.univ.filter (fun l : J => l ∉ J_B ∧ l ∉ J_C)) :=
      Finset.disjoint_left.mpr fun l h1 h2 => by
        rcases Finset.mem_union.mp h1 with hB | hC
        · exact (Finset.mem_filter.mp h2).2.1 hB
        · exact (Finset.mem_filter.mp h2).2.2 hC
    have hc := Finset.card_union_of_disjoint hdisj2
    have hc1 := Finset.card_union_of_disjoint hJC_disj
    rw [huni, Finset.card_univ, hc1, hJB_card, hJC_card_eq, ← Fintype.card_subtype] at hc
    change Fintype.card J = u + v + Fintype.card J_rem at hc; omega
  omega

private lemma cross_one_sided_gamma_zero_false_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (hm10 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard ≤ 10)
    (hu2 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => alg.V l.1 0))) ≤ 2)
    (hγ0 : ∀ l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I), (fun r => alg.W l.1 r 0) = 0) :
    False := by
  classical
  let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
  let J : Set I := I_setᶜ
  let β : J → (Fin 3 → K) := fun l => alg.V l.1 0
  let γ_I : I → (Fin 3 → K) := fun i r => alg.W i r 0
  let y_arm : I → (Fin 2 → K) := fun i j => alg.U i j.succ 0
  let I_nz := {i : I_set // γ_I i.1 ≠ 0}
  let V_map : Matrix (Fin 3) (Fin 3) K →ₗ[K] (I_nz → K) :=
    { toFun := fun B i => trace (alg.V i.1.1 * B)
      map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  have hV_inj : Function.Injective V_map := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro B hB
    ext r c
    have h0 := alg.trace_identity (vecMulVec (Pi.single c (1 : K)) (Pi.single (0 : Fin 3) (1 : K))) B
      (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (Pi.single r (1 : K)))
    have hlhs : trace (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (Pi.single r (1 : K)) * B *
        vecMulVec (Pi.single c (1 : K)) (Pi.single (0 : Fin 3) (1 : K))) = B r c := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three]
      fin_cases r <;> fin_cases c <;> simp
    rw [hlhs] at h0; rw [h0]; apply Finset.sum_eq_zero; intro i _
    by_cases hiI : i ∈ I_set
    · by_cases hi_nz : γ_I i ≠ 0
      · have hV0 := congrFun (LinearMap.mem_ker.mp hB) ⟨⟨i, hiI⟩, hi_nz⟩
        change trace (alg.V i * B) = 0 at hV0; rw [hV0, mul_zero, zero_mul]
      · push Not at hi_nz
        have hW0 : trace (alg.W i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (Pi.single r (1 : K))) = 0 := by
          rw [trace_mul_vecMulVec_cb_w64]
          have heq : (alg.W i *ᵥ Pi.single (0 : Fin 3) (1 : K)) = γ_I i := by
            ext s; simp [γ_I, Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [heq, hi_nz, dotProduct_zero]
        rw [hW0, mul_zero]
    · have hj : i ∈ J := hiI
      have hW0 : trace (alg.W i * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) (Pi.single r (1 : K))) = 0 := by
        rw [trace_mul_vecMulVec_cb_w64]
        have heq : (alg.W i *ᵥ Pi.single (0 : Fin 3) (1 : K)) = (fun s => alg.W i s 0) := by
          ext s; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [heq, hγ0 ⟨i, hj⟩, dotProduct_zero]
      rw [hW0, mul_zero]
  let evalW : (I_nz → K) →ₗ[K] (Matrix (Fin 3) (Fin 3) K →ₗ[K] K) :=
    { toFun := fun w =>
        { toFun := fun B => ∑ i : I_nz, w i * V_map B i
          map_add' := fun B₁ B₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun s B => by simp [map_smul, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hev_surj : Function.Surjective evalW := fun φ => by
    let eV := LinearEquiv.ofInjective V_map hV_inj
    obtain ⟨W_c, hcpl⟩ := Submodule.exists_isCompl V_map.range
    let ψ : (I_nz → K) →ₗ[K] K := (φ.comp eV.symm.toLinearMap).comp (V_map.range.projectionOnto W_c hcpl)
    refine ⟨fun i => ψ (Pi.single i 1), LinearMap.ext fun B => ?_⟩
    have hsum : V_map B = ∑ i : I_nz, V_map B i • Pi.single i (1 : K) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro hm; exact False.elim (hm (Finset.mem_univ i))
    change ∑ i : I_nz, ψ (Pi.single i 1) * V_map B i = φ B
    have hv_rng : V_map B ∈ V_map.range := LinearMap.mem_range.mpr ⟨B, rfl⟩
    have hpr : (V_map.range.projectionOnto W_c hcpl) (⟨V_map B, hv_rng⟩ : V_map.range) = ⟨V_map B, hv_rng⟩ :=
      Submodule.projectionOnto_apply_left hcpl ⟨V_map B, hv_rng⟩
    calc ∑ i : I_nz, ψ (Pi.single i 1) * V_map B i = ∑ i : I_nz, V_map B i * ψ (Pi.single i 1) := by
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ψ (V_map B) := by
          conv_rhs => rw [hsum, map_sum]
          exact (Finset.sum_congr rfl fun _ _ => map_smul ψ _ _).symm
      _ = φ (eV.symm ((V_map.range.projectionOnto W_c hcpl) (⟨V_map B, hv_rng⟩ : V_map.range))) := rfl
      _ = φ (eV.symm (eV B)) := by rw [hpr]; rfl
      _ = φ B := congrArg φ (eV.symm_apply_apply B)
  have hpC_ge9 : 9 ≤ Fintype.card I_nz := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hV_inj
    rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one, Module.finrank_fintype_fun_eq_card] at h1
    omega
  have hev_ker_dim : finrank K evalW.ker = Fintype.card I_nz - 9 := by
    have hd := evalW.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one, Module.finrank_fintype_fun_eq_card] at hd
    omega
  have hf_in_ker : ∀ (z : Fin 2 → K) (c : Fin 3 → K),
      (fun i : I_nz => (y_arm i.1.1 ⬝ᵥ z) * (γ_I i.1.1 ⬝ᵥ c)) ∈ evalW.ker := fun z c => by
    rw [LinearMap.mem_ker]; apply LinearMap.ext; intro B
    let z3 : Fin 3 → K := fun k => if hk : k = 0 then 0 else z ⟨k.1 - 1, by omega⟩
    have h0 := alg.trace_identity (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) B (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) c)
    have hlhs : trace (vecMulVec (Pi.single (0 : Fin 3) (1 : K)) c * B * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3) = 0 := by
      have hAC : vecMulVec (Pi.single (0 : Fin 3) (1 : K)) z3 * vecMulVec (Pi.single (0 : Fin 3) (1 : K)) c = 0 := by
        ext r s; simp [Matrix.mul_apply, vecMulVec, Pi.single_apply, Fin.sum_univ_three, z3]
      rw [trace_mul_comm, ← Matrix.mul_assoc, hAC, Matrix.zero_mul, Matrix.trace_zero]
    rw [hlhs] at h0
    have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ (i ∈ I_set ∧ γ_I i ≠ 0)),
        trace (alg.U i * vecMulVec (Pi.single 0 (1 : K)) z3) * trace (alg.V i * B) *
          trace (alg.W i * vecMulVec (Pi.single 0 (1 : K)) c)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot := (Finset.mem_filter.mp hi).2; rw [not_and_or, not_not] at hnot
        have hW0 : trace (alg.W i * vecMulVec (Pi.single 0 (1 : K)) c) = 0 := by
          rw [trace_mul_vecMulVec_cb_w64]
          have heq : (alg.W i *ᵥ Pi.single (0 : Fin 3) (1 : K)) = γ_I i := by
            ext s; simp [γ_I, Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [heq]
          rcases hnot with hiJ | hi0
          · rw [show γ_I i = 0 from hγ0 ⟨i, hiJ⟩, dotProduct_zero]
          · rw [hi0, dotProduct_zero]
        rw [hW0, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_set ∧ γ_I i ≠ 0), h_not, add_zero] at h0
    change (∑ i : I_nz, ((y_arm i.1.1 ⬝ᵥ z) * (γ_I i.1.1 ⬝ᵥ c)) * V_map B i) = 0
    refine (Finset.sum_bij (fun i _ => i.1.1)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.1.2, i.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun x hx => ⟨⟨⟨x, (Finset.mem_filter.mp hx).2.1⟩, (Finset.mem_filter.mp hx).2.2⟩, Finset.mem_univ _, rfl⟩)
      fun i _ => by
        have hU : trace (alg.U i.1.1 * vecMulVec (Pi.single 0 (1 : K)) z3) = y_arm i.1.1 ⬝ᵥ z := by
          rw [trace_mul_vecMulVec_cb_w64]
          simp only [z3, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three, Fin.sum_univ_two]
          simp [y_arm]; ring
        have hW : trace (alg.W i.1.1 * vecMulVec (Pi.single 0 (1 : K)) c) = γ_I i.1.1 ⬝ᵥ c := by
          rw [trace_mul_vecMulVec_cb_w64, dotProduct_comm]; simp [γ_I, dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [hU, hW]; dsimp only [V_map, LinearMap.coe_mk, AddHom.coe_mk]; ring).trans h0.symm
  let Y_nz := Submodule.span K (Set.range (fun i : I_nz => y_arm i.1.1))
  have hY_nz_le : finrank K Y_nz ≤ Fintype.card I_nz - 9 := by
    by_cases h0 : finrank K Y_nz = 0
    · omega
    · by_cases h1 : finrank K Y_nz = 1
      · have hne : Y_nz ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at h1; omega
        obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have h0_nz : ∃ i₀ : I_nz, y_arm i₀.1.1 ≠ 0 := by
          by_contra! hz
          apply hy₀_ne
          have hbot : Y_nz ≤ ⊥ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [hz i])
          exact (Submodule.mem_bot K).mp (hbot hy₀_mem)
        obtain ⟨i₀, hi₀_ne⟩ := h0_nz
        obtain ⟨z₀, hz₀⟩ := exists_dotProduct_eq_one (y_arm i₀.1.1) hi₀_ne
        obtain ⟨c₀, hc₀⟩ := exists_dotProduct_eq_one (γ_I i₀.1.1) i₀.2
        have hne_f : (fun i : I_nz => (y_arm i.1.1 ⬝ᵥ z₀) * (γ_I i.1.1 ⬝ᵥ c₀)) ≠ 0 := fun hz => by
          have hi0 := congrFun hz i₀
          rw [dotProduct_comm (y_arm i₀.1.1), hz₀, dotProduct_comm (γ_I i₀.1.1), hc₀, one_mul] at hi0
          exact one_ne_zero hi0
        have hker_ne : evalW.ker ≠ ⊥ := fun hb => by
          have hm : (fun i : I_nz => (y_arm i.1.1 ⬝ᵥ z₀) * (γ_I i.1.1 ⬝ᵥ c₀)) ∈ (⊥ : Submodule K (I_nz → K)) :=
            hb ▸ hf_in_ker z₀ c₀
          exact hne_f ((Submodule.mem_bot K).mp hm)
        have hker0 : finrank K evalW.ker ≠ 0 := fun hz => hker_ne (Submodule.finrank_eq_zero.mp hz)
        omega
      · have h2 : finrank K Y_nz = 2 := by
          have := (Submodule.finrank_le Y_nz).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]); omega
        obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : I_nz, y_arm i₀.1.1 ≠ 0 := by
          by_contra! hz
          have hbot : Y_nz ≤ ⊥ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [hz i])
          have hd := (Submodule.finrank_mono hbot).trans (by rw [finrank_bot]); omega
        have hex1 : ∃ i₁ : I_nz, y_arm i₁.1.1 ∉ Submodule.span K {y_arm i₀.1.1} := by
          by_contra! hle
          have hsp : Y_nz ≤ Submodule.span K {y_arm i₀.1.1} :=
            Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hle i)
          have hd := (Submodule.finrank_mono hsp).trans (finrank_span_singleton hi₀_ne).le
          omega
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
        let bY : Basis (Fin 2) K (Fin 2 → K) := Basis.mk hli (le_of_eq hsp_top.symm)
        let z : Fin 2 → (Fin 2 → K) := fun k j => bY.coord k (Pi.single j 1)
        have hz_dot : ∀ q k : Fin 2, (![y_arm i₀.1.1, y_arm i₁.1.1] q) ⬝ᵥ z k = if q = k then 1 else 0 := fun q k => by
          have hs : (![y_arm i₀.1.1, y_arm i₁.1.1] q) = ∑ j : Fin 2, (![y_arm i₀.1.1, y_arm i₁.1.1] q) j • Pi.single j (1 : K) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          have h1 : (![y_arm i₀.1.1, y_arm i₁.1.1] q) ⬝ᵥ z k = bY.coord k (![y_arm i₀.1.1, y_arm i₁.1.1] q) := by
            conv_rhs => rw [hs, map_sum]
            rw [dotProduct]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
          rw [h1, ← Basis.mk_apply hli (le_of_eq hsp_top.symm) q, bY.coord_apply, bY.repr_self, Finsupp.single_apply] <;> simp [eq_comm]
        obtain ⟨c₀, hc₀⟩ := exists_dotProduct_eq_one (γ_I i₀.1.1) i₀.2
        obtain ⟨c₁, hc₁⟩ := exists_dotProduct_eq_one (γ_I i₁.1.1) i₁.2
        let f₀ : evalW.ker := ⟨_, hf_in_ker (z 0) c₀⟩
        let f₁ : evalW.ker := ⟨_, hf_in_ker (z 1) c₁⟩
        have hli_f : LinearIndependent K ![f₀, f₁] := by
          rw [LinearIndependent.pair_iff]; intro a b hab
          have hi0 := congrArg (fun x : evalW.ker => x.1 i₀) hab
          have hi1 := congrArg (fun x : evalW.ker => x.1 i₁) hab
          simp only [f₀, f₁, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            ZeroMemClass.coe_zero, Pi.zero_apply] at hi0 hi1
          have hz00 := hz_dot 0 0; have hz01 := hz_dot 0 1; have hz10 := hz_dot 1 0; have hz11 := hz_dot 1 1
          dsimp at hz00 hz01 hz10 hz11
          have hc1' : γ_I i₁.1.1 ⬝ᵥ c₁ = 1 := (dotProduct_comm _ _).trans hc₁
          rw [hz00, hz01, dotProduct_comm (γ_I i₀.1.1), hc₀] at hi0
          rw [hz10, hz11, hc1'] at hi1
          simp at hi0 hi1; exact ⟨hi0, hi1⟩
        have hle' := (Submodule.finrank_le (Submodule.span K (Set.range ![f₀, f₁]))).trans'
          (by rw [finrank_span_eq_card hli_f, Fintype.card_fin])
        have hI_nz_le : Fintype.card I_nz ≤ I_set.ncard := by
          rw [← Set.fintypeCard_eq_ncard I_set]; exact Fintype.card_subtype_le _
        omega
  let Y_all := Submodule.span K (Set.range (fun i : I_set => y_arm i.1))
  have hY_all_le : finrank K Y_all ≤ I_set.ncard - 9 := by
    let I_z := {i : I_set // γ_I i.1 = 0}
    have hsp_eq : Y_all = Y_nz ⊔ Submodule.span K (Set.range (fun i : I_z => y_arm i.1.1)) := by
      refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.1, rfl⟩))
        (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.1, rfl⟩)))
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      by_cases hnz : γ_I i.1 = 0
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, hnz⟩, rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hnz⟩, rfl⟩)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq Y_nz (Submodule.span K (Set.range (fun i : I_z => y_arm i.1.1)))
    have hIz_le : finrank K (Submodule.span K (Set.range (fun i : I_z => y_arm i.1.1))) ≤ Fintype.card I_z :=
      finrank_range_le_card _
    have hcard_sum : Fintype.card I_nz + Fintype.card I_z = I_set.ncard := by
      have hcs := Fintype.card_subtype_compl (fun i : I_set => γ_I i.1 = 0)
      have hIz_card_le : Fintype.card I_z ≤ Fintype.card I_set := Fintype.card_subtype_le _
      have hInz_eq : Fintype.card I_nz = Fintype.card {i : I_set // ¬ γ_I i.1 = 0} := by
        convert rfl
      rw [← Set.fintypeCard_eq_ncard I_set]
      dsimp only [I_z] at hcs hIz_card_le ⊢; omega
    calc finrank K Y_all
        = finrank K ↥(Y_nz ⊔ Submodule.span K (Set.range (fun i : I_z => y_arm i.1.1))) := by rw [hsp_eq]
      _ ≤ finrank K Y_nz + finrank K (Submodule.span K (Set.range (fun i : I_z => y_arm i.1.1))) := by omega
      _ ≤ (Fintype.card I_nz - 9) + Fintype.card I_z := Nat.add_le_add hY_nz_le hIz_le
      _ = I_set.ncard - 9 := by have := hpC_ge9; omega
  have hO_pos : 0 < finrank K (coordinateOrthogonal (Submodule.span K (Set.range β))) := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin]
    have hu2' : finrank K (Submodule.span K (Set.range β)) ≤ 2 := hu2; omega
  obtain ⟨b_z, hb_z_mem, hb_z_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal (Submodule.span K (Set.range β)) ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hO_pos; omega)
  obtain ⟨c_0, hc_0⟩ := exists_dotProduct_eq_one b_z hb_z_ne
  have hY_ge2 : 2 ≤ finrank K Y_all := by
    let mapY : Y_all →ₗ[K] (Fin 2 → K) := Y_all.subtype
    have hsurj : (⊤ : Submodule K (Fin 2 → K)) ≤ Y_all := by
      intro z_c _
      have hex_f : ∀ z : Fin 2 → K, z ⬝ᵥ z_c = ∑ i : I_set, (y_arm i.1 ⬝ᵥ z) *
          (trace (alg.V i.1 * vecMulVec b_z (Pi.single 0 (1 : K))) *
            trace (alg.W i.1 * vecMulVec (fun k => if hk : k = 0 then 0 else z_c ⟨k.1 - 1, by omega⟩) c_0)) := fun z => by
        let z3 : Fin 3 → K := fun k => if hk : k = 0 then 0 else z ⟨k.1 - 1, by omega⟩
        let zc3 : Fin 3 → K := fun k => if hk : k = 0 then 0 else z_c ⟨k.1 - 1, by omega⟩
        have h0 := alg.trace_identity (vecMulVec (Pi.single 0 (1 : K)) z3) (vecMulVec b_z (Pi.single 0 (1 : K))) (vecMulVec zc3 c_0)
        have hlhs : trace (vecMulVec zc3 c_0 * vecMulVec b_z (Pi.single 0 (1 : K)) * vecMulVec (Pi.single 0 (1 : K)) z3) = z ⬝ᵥ z_c := by
          have hz0 : z3 0 = 0 := rfl; have hz1 : z3 1 = z 0 := rfl; have hz2 : z3 2 = z 1 := rfl
          have hzc0 : zc3 0 = 0 := rfl; have hzc1 : zc3 1 = z_c 0 := rfl; have hzc2 : zc3 2 = z_c 1 := rfl
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply,
            Fin.sum_univ_three, hz0, hz1, hz2, hzc0, hzc1, hzc2, Fin.zero_ne_one, (by decide : (0 : Fin 3) ≠ 2),
            (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0), ↓reduceIte,
            zero_mul, mul_zero, add_zero, zero_add, dotProduct, Fin.sum_univ_two]
          have hc0' : c_0 0 * b_z 0 + c_0 1 * b_z 1 + c_0 2 * b_z 2 = 1 := by
            simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hc_0
          calc _ = (c_0 0 * b_z 0 + c_0 1 * b_z 1 + c_0 2 * b_z 2) * (z 0 * z_c 0 + z 1 * z_c 1) := by ring
            _ = z 0 * z_c 0 + z 1 * z_c 1 := by rw [hc0', one_mul]
        rw [hlhs] at h0; rw [h0]
        have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ I_set),
            trace (alg.U i * vecMulVec (Pi.single 0 (1 : K)) z3) * trace (alg.V i * vecMulVec b_z (Pi.single 0 (1 : K))) *
              trace (alg.W i * vecMulVec zc3 c_0)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hiJ : i ∈ J := (Finset.mem_filter.mp hi).2
            have hV0 : trace (alg.V i * vecMulVec b_z (Pi.single 0 (1 : K))) = 0 := by
              rw [trace_mul_vecMulVec_cb_w64]
              have hv : Pi.single (0 : Fin 3) (1 : K) ⬝ᵥ (alg.V i *ᵥ b_z) = β ⟨i, hiJ⟩ ⬝ᵥ b_z := by
                simp [β, dotProduct, Matrix.mulVec, Pi.single_apply]
              rw [hv]; exact hb_z_mem _ (Submodule.subset_span ⟨⟨i, hiJ⟩, rfl⟩)
            rw [hV0, mul_zero, zero_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_set), h_not, add_zero]
        exact (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          fun i _ => by
            have hU : trace (alg.U i.1 * vecMulVec (Pi.single 0 (1 : K)) z3) = y_arm i.1 ⬝ᵥ z := by
              rw [trace_mul_vecMulVec_cb_w64]
              simp only [z3, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three, Fin.sum_univ_two]
              simp [y_arm]; ring
            rw [hU]; ring).symm
      by_contra hnot
      have h_orth : ∀ z ∈ coordinateOrthogonal Y_all, z ⬝ᵥ z_c = 0 := fun z hz => by
        rw [hex_f z]; exact Finset.sum_eq_zero fun i _ => by
          have hz_i : y_arm i.1 ⬝ᵥ z = 0 := hz _ (Submodule.subset_span ⟨i, rfl⟩)
          rw [hz_i, zero_mul]
      have hY_le2 : finrank K Y_all ≤ 2 :=
        (Submodule.finrank_le Y_all).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
      have hdbl : Y_all = coordinateOrthogonal (coordinateOrthogonal Y_all) :=
        Submodule.eq_of_le_of_finrank_eq
          (fun v hv w hw => by change w ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hw v hv)
          (by rw [finrank_coordinateOrthogonal, finrank_coordinateOrthogonal, Fintype.card_fin]; omega)
      exact hnot (hdbl ▸ fun z hz => h_orth z hz)
    have h2 := Submodule.finrank_mono hsurj
    rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
  have hI_ge9 : 9 ≤ I_set.ncard := by
    have h1 : 9 ≤ Fintype.card I_nz := hpC_ge9
    have h2 : Fintype.card I_nz ≤ I_set.ncard := by
      rw [← Set.fintypeCard_eq_ncard I_set]; exact Fintype.card_subtype_le _
    omega
  have hm10' : I_set.ncard ≤ 10 := hm10
  omega

lemma cross_one_sided_zero_impossible_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (hm10 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard ≤ 10) :
    let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
    let J : Set I := I_setᶜ
    let u := finrank K (Submodule.span K (Set.range (fun l : J => alg.V l.1 0)))
    let v := finrank K (Submodule.span K (Set.range (fun l : J => fun r => alg.W l.1 r 0)))
    (u ≤ 2 → v = 0 → False) ∧ (v ≤ 2 → u = 0 → False) := by
  intro I_set J u v
  constructor
  · intro hu2 hv0
    apply cross_one_sided_gamma_zero_false_w64 alg hl hm10 hu2
    intro l
    have hm : (fun r => alg.W l.1 r 0) ∈ Submodule.span K (Set.range (fun l : J => fun r => alg.W l.1 r 0)) :=
      Submodule.subset_span ⟨l, rfl⟩
    have hbot : Submodule.span K (Set.range (fun l : J => fun r => alg.W l.1 r 0)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hv0
    rwa [hbot, Submodule.mem_bot] at hm
  · intro hv2 hu0
    let algR := alg.reflect
    have hI_eq : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0} = I_set := by
      ext i; simp only [Set.mem_setOf_eq, algR, ExactAlgorithm.reflect, Coefficients.reflect, Matrix.transpose_apply]
      exact ⟨fun h r c hr hc => h c r hc hr, fun h r c hr hc => h c r hc hr⟩
    have hm10_R : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}.ncard ≤ 10 := hI_eq ▸ hm10
    have hβ_eq : (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}ᶜ : Set I) => algR.V l.1 0) =
        (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}ᶜ : Set I) => fun r => alg.W l.1 r 0) := by
      ext l r; rfl
    have hu2_R : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}ᶜ : Set I) => algR.V l.1 0))) ≤ 2 := by
      rw [hβ_eq]
      have hsp_eq : Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}ᶜ : Set I) => fun r => alg.W l.1 r 0)) =
          Submodule.span K (Set.range (fun l : J => fun r => alg.W l.1 r 0)) := by
        congr 1; ext M; simp only [Set.mem_range]; constructor <;> rintro ⟨l, rfl⟩
        · exact ⟨⟨l.1, by simpa [J, hI_eq] using l.2⟩, rfl⟩
        · exact ⟨⟨l.1, by simpa [J, hI_eq] using l.2⟩, rfl⟩
      rw [hsp_eq]; exact hv2
    apply cross_one_sided_gamma_zero_false_w64 algR hl hm10_R hu2_R
    intro l
    have hlJ : l.1 ∈ J := by simpa [J, hI_eq] using l.2
    have hm : alg.V l.1 0 ∈ Submodule.span K (Set.range (fun l' : J => alg.V l'.1 0)) :=
      Submodule.subset_span ⟨⟨l.1, hlJ⟩, rfl⟩
    have hbot : Submodule.span K (Set.range (fun l' : J => alg.V l'.1 0)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hu0
    rw [hbot, Submodule.mem_bot] at hm
    ext r; change alg.V l.1 0 r = 0; exact congrFun hm r

end CrossCapacityBudgetsW64

end MMRank.ExactAlgorithm


