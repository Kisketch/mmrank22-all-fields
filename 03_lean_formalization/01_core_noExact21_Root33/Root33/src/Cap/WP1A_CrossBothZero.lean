import Cap.WP1A_CrossBudgets

set_option autoImplicit false




set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section CrossBothZeroW64

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private noncomputable def crossRankBoundW64 (U : Matrix (Fin 3) (Fin 3) K) : ℕ :=
  if (∀ c : Fin 2, U 0 c.succ = 0) ∨ (∀ r : Fin 2, U r.succ 0 = 0) then 1 else 2

private lemma finrank_iSup_le_sum_finrank_cb_w64
    {V T : Type*} [AddCommGroup V] [Module K V] [Fintype T]
    (Q_g : T → Submodule K V) [∀ t : T, Module.Finite K (Q_g t)] :
    finrank K ↥(⨆ t : T, Q_g t) ≤ ∑ t : T, finrank K (Q_g t) := by
  let sSum : (∀ t : T, Q_g t) →ₗ[K] V :=
    { toFun := fun y => ∑ t : T, (y t : V)
      map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum] }
  have hrng : (⨆ t : T, Q_g t) ≤ sSum.range := iSup_le fun t v hv =>
    ⟨fun s => if hs : s = t then ⟨v, hs ▸ hv⟩ else 0, by
      simp only [sSum, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst; simp [hst]
      · intro hm; exact False.elim (hm (Finset.mem_univ t))⟩
  have h1 := (Submodule.finrank_mono hrng).trans (LinearMap.finrank_range_le sSum)
  rwa [Module.finrank_pi_fintype] at h1

private lemma cross_flattening_rank_le_w64 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (Q : Set I)
    (hI_sub : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ ⊆ Q) :
    let D_B := Submodule.span K (Set.range (fun q : Q => alg.V q.1 0))
    let D_C := Submodule.span K (Set.range (fun q : Q => fun r => alg.W q.1 r 0))
    let s := finrank K D_B
    let t := finrank K D_C
    2 * (3 - s) + 2 * (3 - t) + (3 - s - t) ≤
      ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q), crossRankBoundW64 (alg.U i) := by
  classical
  intro D_B D_C s t
  let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
  let U_B := coordinateOrthogonal D_B
  let U_C := coordinateOrthogonal D_C
  have hs_le3 : s ≤ 3 := (Submodule.finrank_le D_B).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have ht_le3 : t ≤ 3 := (Submodule.finrank_le D_C).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have hUB_dim : finrank K U_B = 3 - s := by
    have := finrank_coordinateOrthogonal D_B; rw [Fintype.card_fin] at this; omega
  have hUC_dim : finrank K U_C = 3 - t := by
    have := finrank_coordinateOrthogonal D_C; rw [Fintype.card_fin] at this; omega
  have hDB_dbl : D_B = coordinateOrthogonal U_B :=
    Submodule.eq_of_le_of_finrank_eq
      (fun v hv w hw => by change w ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hw v hv)
      (by rw [finrank_coordinateOrthogonal, Fintype.card_fin, hUB_dim]; omega)
  let W_int := U_C ⊓ D_B
  obtain ⟨W_B, hWB_cpl⟩ := Submodule.exists_isCompl D_B
  have hWB_dim : finrank K W_B = 3 - s := by
    have hs := Submodule.finrank_add_eq_of_isCompl hWB_cpl
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hs; omega
  obtain ⟨S_C_sub, hSC_cpl⟩ := Submodule.exists_isCompl (W_int.comap U_C.subtype)
  let S_C : Submodule K (Fin 3 → K) := S_C_sub.map U_C.subtype
  have hSC_le : S_C ≤ U_C := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hSC_inf : S_C ⊓ D_B = ⊥ := by
    rw [eq_bot_iff]; rintro v ⟨⟨u, huS, rfl⟩, hvDB⟩
    have hu_int : u ∈ W_int.comap U_C.subtype := ⟨u.2, hvDB⟩
    have hu0 : u = 0 := (Submodule.mem_bot K).mp (hSC_cpl.disjoint.le_bot ⟨hu_int, huS⟩)
    simp [hu0]
  have hSC_dim : 3 - s - t ≤ finrank K S_C := by
    have hs := Submodule.finrank_add_eq_of_isCompl hSC_cpl
    have hcomap_le : finrank K (W_int.comap U_C.subtype) ≤ s := by
      have hsub : (W_int.comap U_C.subtype).map U_C.subtype ≤ D_B := by
        rintro _ ⟨u, hu, rfl⟩; exact hu.2
      have := Submodule.finrank_mono hsub
      rwa [Submodule.finrank_map_subtype_eq] at this
    have hSC_eq : finrank K S_C = finrank K S_C_sub := Submodule.finrank_map_subtype_eq U_C S_C_sub
    rw [hUC_dim] at hs; omega
  let M_flat : I → (Fin 3 × Fin 3 × Fin 3 → K) →ₗ[K] (Fin 3 × Fin 3 × Fin 3 → K) := fun i =>
    { toFun := fun y r => ∑ col : Fin 3 × Fin 3 × Fin 3,
        (alg.U i r.1 col.2.1 * alg.V i r.2.1 r.2.2 * alg.W i col.2.2 col.1) * y col
      map_add' := fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r' _ => funext fun _ => by
        simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hM_rank : ∀ i ∈ I_set, finrank K (M_flat i).range ≤ crossRankBoundW64 (alg.U i) := fun i hiI => by
    let ψ : (Fin 3 × Fin 3 × Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun y c' => ∑ a' : Fin 3, ∑ b' : Fin 3, alg.W i b' a' * y (a', c', b')
        map_add' := fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r' _ => funext fun _ => by
          simp [smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
    let L_U : (Fin 3 → K) →ₗ[K] (Fin 3 × Fin 3 × Fin 3 → K) :=
      { toFun := fun z r => alg.V i r.2.1 r.2.2 * z r.1
        map_add' := fun _ _ => funext fun _ => by simp [mul_add]
        map_smul' := fun r' _ => funext fun _ => by simp [smul_eq_mul]; ring }
    have hfac : ∀ y, M_flat i y = L_U (alg.U i *ᵥ ψ y) := fun y => funext fun ⟨a, c, b⟩ => by
      simp only [M_flat, L_U, ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
      calc ∑ a' : Fin 3, ∑ c' : Fin 3, ∑ b' : Fin 3,
              alg.U i a c' * alg.V i c b * alg.W i b' a' * y (a', c', b')
          = ∑ c' : Fin 3, ∑ a' : Fin 3, ∑ b' : Fin 3,
              alg.V i c b * (alg.U i a c' * (alg.W i b' a' * y (a', c', b'))) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c' _ =>
              Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
        _ = alg.V i c b * ∑ c' : Fin 3, alg.U i a c' * ∑ a' : Fin 3, ∑ b' : Fin 3,
              alg.W i b' a' * y (a', c', b') := by
            symm; simp only [Finset.mul_sum, mul_assoc]
    let R_U := (alg.U i).mulVecLin.range
    have hrng_le : (M_flat i).range ≤ R_U.map L_U := by
      rintro _ ⟨y, rfl⟩; rw [hfac y]; exact ⟨_, ⟨ψ y, rfl⟩, rfl⟩
    have hle_RU : finrank K (M_flat i).range ≤ finrank K R_U :=
      (Submodule.finrank_mono hrng_le).trans (Submodule.finrank_map_le _ _)
    have hRU_le : finrank K R_U ≤ crossRankBoundW64 (alg.U i) := by
      let col0 : Fin 3 → K := fun a => alg.U i a 0
      let e0 : Fin 3 → K := Pi.single (0 : Fin 3) (1 : K)
      have hmem2 : ∀ z : Fin 3 → K, alg.U i *ᵥ z ∈ Submodule.span K ({col0, e0} : Set (Fin 3 → K)) := fun z => by
        have heq : alg.U i *ᵥ z = z 0 • col0 + (∑ c' : Fin 2, alg.U i 0 c'.succ * z c'.succ) • e0 := by
          ext a; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, col0, e0, Pi.single_apply, Fin.sum_univ_two]
          fin_cases a
          · simp; ring
          · simp [hiI 1 1 (by decide) (by decide), hiI 1 2 (by decide) (by decide)]; ring
          · simp [hiI 2 1 (by decide) (by decide), hiI 2 2 (by decide) (by decide)]; ring
        rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      by_cases hc : (∀ c : Fin 2, alg.U i 0 c.succ = 0) ∨ (∀ r : Fin 2, alg.U i r.succ 0 = 0)
      · rw [crossRankBoundW64, if_pos hc]
        rcases hc with hrow | hcol
        · have hle1 : R_U ≤ Submodule.span K {col0} := by
            rintro _ ⟨z, rfl⟩
            have heq : alg.U i *ᵥ z = z 0 • col0 := by
              have h01 : alg.U i 0 1 = 0 := hrow 0
              have h02 : alg.U i 0 2 = 0 := hrow 1
              ext a; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, col0]
              fin_cases a
              · simp [h01, h02]; ring
              · simp [hiI 1 1 (by decide) (by decide), hiI 1 2 (by decide) (by decide)]; ring
              · simp [hiI 2 1 (by decide) (by decide), hiI 2 2 (by decide) (by decide)]; ring
            change alg.U i *ᵥ z ∈ Submodule.span K {col0}
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          exact (Submodule.finrank_mono hle1).trans (finrank_span_le_card _ |>.trans (by simp))
        · have hle1 : R_U ≤ Submodule.span K {e0} := by
            rintro _ ⟨z, rfl⟩
            have h10 : alg.U i 1 0 = 0 := hcol 0
            have h20 : alg.U i 2 0 = 0 := hcol 1
            have hcol0 : col0 = alg.U i 0 0 • e0 := by
              ext a; fin_cases a <;> simp [col0, e0, h10, h20]
            have heq : alg.U i *ᵥ z = (z 0 * alg.U i 0 0 + ∑ c' : Fin 2, alg.U i 0 c'.succ * z c'.succ) • e0 := by
              ext a; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
                e0, Pi.single_apply, Fin.sum_univ_two]
              fin_cases a
              · simp; ring
              · simp [h10, hiI 1 1 (by decide) (by decide), hiI 1 2 (by decide) (by decide)]
              · simp [h20, hiI 2 1 (by decide) (by decide), hiI 2 2 (by decide) (by decide)]
            change alg.U i *ᵥ z ∈ Submodule.span K {e0}
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          exact (Submodule.finrank_mono hle1).trans (finrank_span_le_card _ |>.trans (by simp))
      · rw [crossRankBoundW64, if_neg hc]
        have hle2 : R_U ≤ Submodule.span K ({col0, e0} : Set (Fin 3 → K)) := by
          rintro _ ⟨z, rfl⟩; exact hmem2 z
        exact (Submodule.finrank_mono hle2).trans
          ((finrank_span_le_card _).trans (by
            simpa using (Finset.card_insert_le col0 ({e0} : Finset (Fin 3 → K))).trans (by simp)))
    exact hle_RU.trans hRU_le
  let M_rem : (Fin 3 × Fin 3 × Fin 3 → K) →ₗ[K] (Fin 3 × Fin 3 × Fin 3 → K) :=
    ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q), M_flat i
  have hM_tot : ∀ y r, (∑ i : I, M_flat i y r) = y r := fun y ⟨a, c, b⟩ => by
    simp only [M_flat, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum_y : ∑ i : I, ∑ col : Fin 3 × Fin 3 × Fin 3,
          (alg.U i a col.2.1 * alg.V i c b * alg.W i col.2.2 col.1) * y col =
        ∑ col : Fin 3 × Fin 3 × Fin 3,
          (∑ i : I, alg.U i a col.2.1 * alg.V i c b * alg.W i col.2.2 col.1) * y col := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]
    rw [hsum_y]
    have hdelta : ∀ col : Fin 3 × Fin 3 × Fin 3,
        (∑ i : I, alg.U i a col.2.1 * alg.V i c b * alg.W i col.2.2 col.1) =
          if col = (a, c, b) then 1 else 0 := fun ⟨a', c', b'⟩ => by
      have hid := alg.trace_identity (Matrix.single c' a 1) (Matrix.single b c 1) (Matrix.single a' b' 1)
      have hlhs : trace (Matrix.single a' b' (1 : K) * Matrix.single b c 1 * Matrix.single c' a 1) =
          if (a', c', b') = (a, c, b) then 1 else 0 := by
        dsimp only [Matrix.trace, Matrix.diag]
        simp only [Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single a']
        · rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single b]
            · by_cases h1 : b' = b <;> by_cases h2 : c' = c <;> by_cases h3 : a' = a <;>
                simp [h1, h2, h3, Prod.ext_iff, Ne.symm]
            · intro k _ hkb; simp [Ne.symm hkb]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · intro y _ hyc; rw [Finset.sum_eq_zero (fun k _ => by simp [Ne.symm hyc]), zero_mul]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro x _ hxa; apply Finset.sum_eq_zero; intro y _; rw [Finset.sum_eq_zero (fun k _ => by simp [Ne.symm hxa]), zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hlhs] at hid; rw [hid]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.trace_mul_single]
    simp_rw [hdelta]; rw [Finset.sum_eq_single (a, c, b)]
    · simp
    · intro col _ hne; simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  let Col : Submodule K (Fin 3 × Fin 3 × Fin 3 → K) :=
    { carrier := {y |
        (∀ c' : Fin 2, (fun b' => y (0, c'.succ, b')) ∈ U_C) ∧
        ((fun b' => y (0, 0, b')) ∈ S_C) ∧
        (∀ a' : Fin 2, (fun b' => y (a'.succ, 0, b')) ∈ W_B) ∧
        (∀ a' : Fin 2, ∀ c' : Fin 2, ∀ b' : Fin 3, y (a'.succ, c'.succ, b') = 0)}
      zero_mem' := ⟨fun _ => U_C.zero_mem, S_C.zero_mem, fun _ => W_B.zero_mem, fun _ _ _ => rfl⟩
      add_mem' := fun {a b} ha hb => ⟨
        fun c' => U_C.add_mem (ha.1 c') (hb.1 c'), S_C.add_mem ha.2.1 hb.2.1,
        fun a' => W_B.add_mem (ha.2.2.1 a') (hb.2.2.1 a'),
        fun a' c' b' => by simp [ha.2.2.2 a' c' b', hb.2.2.2 a' c' b']⟩
      smul_mem' := fun s {a} ha => ⟨
        fun c' => U_C.smul_mem s (ha.1 c'), S_C.smul_mem s ha.2.1,
        fun a' => W_B.smul_mem s (ha.2.2.1 a'),
        fun a' c' b' => by simp [ha.2.2.2 a' c' b']⟩ }
  have hCol_dim : 2 * (3 - s) + 2 * (3 - t) + (3 - s - t) ≤ finrank K Col := by
    let emb : ((Fin 2 → U_C) × S_C × (Fin 2 → W_B)) →ₗ[K] Col :=
      { toFun := fun ⟨y1, y2, y3⟩ =>
          ⟨fun ⟨a', c', b'⟩ =>
            if ha : a' = 0 then if hc : c' = 0 then y2.1 b' else (y1 ⟨c'.1 - 1, by omega⟩).1 b'
            else if hc : c' = 0 then (y3 ⟨a'.1 - 1, by omega⟩).1 b' else 0,
          ⟨fun c' => by convert (y1 c').2 using 1; ext b'; simp [Fin.succ_ne_zero],
           by convert y2.2 using 1; ext b'; simp,
           fun a' => by convert (y3 a').2 using 1; ext b'; simp [Fin.succ_ne_zero],
           fun a' c' b' => by simp [Fin.succ_ne_zero]⟩⟩
        map_add' := fun _ _ => Subtype.ext (funext fun ⟨a', c', b'⟩ => by
          by_cases ha : a' = 0 <;> by_cases hc : c' = 0 <;> simp [ha, hc])
        map_smul' := fun r _ => Subtype.ext (funext fun ⟨a', c', b'⟩ => by
          by_cases ha : a' = 0 <;> by_cases hc : c' = 0 <;> simp [ha, hc]) }
    have hemb_inj : Function.Injective emb := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ heq => by
      have h0 : ∀ a' c' b', (emb (a1, a2, a3)).1 (a', c', b') = (emb (b1, b2, b3)).1 (a', c', b') :=
        fun a' c' b' => congrFun (congrArg Subtype.val heq) (a', c', b')
      refine Prod.ext (funext fun c' => Subtype.ext (funext fun b' => ?_))
        (Prod.ext (Subtype.ext (funext fun b' => ?_)) (funext fun a' => Subtype.ext (funext fun b' => ?_)))
      · have h := h0 0 c'.succ b'; simpa [emb, Fin.succ_ne_zero] using h
      · have h := h0 0 0 b'; simpa [emb] using h
      · have h := h0 a'.succ 0 b'; simpa [emb, Fin.succ_ne_zero] using h
    have hd := LinearMap.finrank_le_finrank_of_injective hemb_inj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hUC_dim, hWB_dim] at hd
    omega
  have hQ_c0 : ∀ (q : Q) (y : Fin 3 × Fin 3 × Fin 3 → K) (a : Fin 3) (u : Fin 3 → K),
      u ∈ U_B → (∑ b : Fin 3, u b * M_flat q.1 y (a, 0, b)) = 0 := fun q y a u huB => by
    simp only [M_flat, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro col _
    have hdot : (∑ b : Fin 3, u b * (alg.U q.1 a col.2.1 * alg.V q.1 0 b * alg.W q.1 col.2.2 col.1 * y col)) =
        (alg.U q.1 a col.2.1 * alg.W q.1 col.2.2 col.1 * y col) * (alg.V q.1 0 ⬝ᵥ u) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    have h0 : alg.V q.1 0 ⬝ᵥ u = 0 := huB _ (Submodule.subset_span ⟨q, rfl⟩)
    exact hdot.trans (by rw [h0, mul_zero])
  have hM_inj : Function.Injective (M_rem.comp Col.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨y, hyC⟩ hker
    have hy0 : M_rem y = 0 := LinearMap.mem_ker.mp hker
    have hkill_pair : ∀ (a : Fin 3) (u : Fin 3 → K), u ∈ U_B → u ⬝ᵥ (fun b => y (a, 0, b)) = 0 := fun a u huB => by
      have htot : (∑ b : Fin 3, u b * ∑ i : I, M_flat i y (a, 0, b)) = ∑ b : Fin 3, u b * y (a, 0, b) :=
        Finset.sum_congr rfl (fun b _ => congrArg (u b * ·) (hM_tot y (a, 0, b)))
      have hsum_rem : (∑ b : Fin 3, u b * M_rem y (a, 0, b)) = 0 := by simp [hy0]
      have hsum_Q : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ Q), ∑ b : Fin 3, u b * M_flat i y (a, 0, b)) = 0 :=
        Finset.sum_eq_zero fun i hi => hQ_c0 ⟨i, (Finset.mem_filter.mp hi).2⟩ y a u huB
      have hsplit : (∑ i : I, ∑ b : Fin 3, u b * M_flat i y (a, 0, b)) =
          (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ Q), ∑ b : Fin 3, u b * M_flat i y (a, 0, b)) +
          (∑ b : Fin 3, u b * M_rem y (a, 0, b)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ Q)]; congr 1
        simp only [M_rem, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      have hdot_eq : (∑ b : Fin 3, u b * y (a, 0, b)) = u ⬝ᵥ (fun b => y (a, 0, b)) := rfl
      rw [← hdot_eq, ← htot]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, hsplit, hsum_Q, hsum_rem, add_zero]
    have h_a_succ : ∀ a' : Fin 2, (fun b => y (a'.succ, 0, b)) = 0 := fun a' => by
      have hDB : (fun b => y (a'.succ, 0, b)) ∈ D_B := by
        rw [hDB_dbl]; intro u huB; exact hkill_pair a'.succ u huB
      exact (Submodule.mem_bot K).mp (hWB_cpl.disjoint.le_bot ⟨hDB, hyC.2.2.1 a'⟩)
    have h_a0 : (fun b => y (0, 0, b)) = 0 := by
      have hDB : (fun b => y (0, 0, b)) ∈ D_B := by
        rw [hDB_dbl]; intro u huB; exact hkill_pair 0 u huB
      exact (Submodule.mem_bot K).mp (hSC_inf.le ⟨hyC.2.1, hDB⟩)
    have h_c_succ : ∀ (c' : Fin 2) (b : Fin 3), y (0, c'.succ, b) = 0 := fun c' b => by
      have hQ0 : ∀ q : Q, M_flat q.1 y (0, c'.succ, b) = 0 := fun q => by
        simp only [M_flat, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro c'' _
        by_cases ha' : a' = 0
        · subst ha'; by_cases hc'' : c'' = 0
          · subst hc''; exact Finset.sum_eq_zero fun b' _ => by simp [congrFun h_a0 b']
          · have hc2 : c'' = 1 ∨ c'' = 2 := by fin_cases c'' <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
            have hdot : (∑ b' : Fin 3, (alg.U q.1 0 c'' * alg.V q.1 c'.succ b * alg.W q.1 b' 0) * y (0, c'', b')) =
                (alg.U q.1 0 c'' * alg.V q.1 c'.succ b) * ((fun b' => alg.W q.1 b' 0) ⬝ᵥ (fun b' => y (0, c'', b'))) := by
              rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun b' _ => by ring
            rcases hc2 with rfl | rfl
            · have hc1 : (fun b' => y (0, 1, b')) ∈ U_C := hyC.1 0
              have h0 : (fun b' => alg.W q.1 b' 0) ⬝ᵥ (fun b' => y (0, 1, b')) = 0 := hc1 _ (Submodule.subset_span ⟨q, rfl⟩)
              change (∑ b' : Fin 3, (alg.U q.1 0 1 * alg.V q.1 c'.succ b * alg.W q.1 b' 0) * y (0, 1, b')) = 0
              rw [hdot, h0, mul_zero]
            · have hc2' : (fun b' => y (0, 2, b')) ∈ U_C := hyC.1 1
              have h0 : (fun b' => alg.W q.1 b' 0) ⬝ᵥ (fun b' => y (0, 2, b')) = 0 := hc2' _ (Submodule.subset_span ⟨q, rfl⟩)
              change (∑ b' : Fin 3, (alg.U q.1 0 2 * alg.V q.1 c'.succ b * alg.W q.1 b' 0) * y (0, 2, b')) = 0
              rw [hdot, h0, mul_zero]
        · have ha2 : a' = 1 ∨ a' = 2 := by fin_cases a' <;> simp_all
          rcases ha2 with rfl | rfl <;> apply Finset.sum_eq_zero <;> intro b' _ <;>
            by_cases hc'' : c'' = 0
          · subst hc''; have h00 := congrFun (h_a_succ 0) b'; simp at h00; rw [h00, mul_zero]
          · have hc2 : c'' = 1 ∨ c'' = 2 := by fin_cases c'' <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
            rcases hc2 with rfl | rfl
            · have h0 := hyC.2.2.2 0 0 b'; simp at h0; rw [h0, mul_zero]
            · have h0 := hyC.2.2.2 0 1 b'; simp at h0; rw [h0, mul_zero]
          · subst hc''; have h00 := congrFun (h_a_succ 1) b'; simp at h00; rw [h00, mul_zero]
          · have hc2 : c'' = 1 ∨ c'' = 2 := by fin_cases c'' <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
            rcases hc2 with rfl | rfl
            · have h0 := hyC.2.2.2 1 0 b'; simp at h0; rw [h0, mul_zero]
            · have h0 := hyC.2.2.2 1 1 b'; simp at h0; rw [h0, mul_zero]
      have htot := hM_tot y (0, c'.succ, b)
      have hsum_Q : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ Q), M_flat i y (0, c'.succ, b)) = 0 :=
        Finset.sum_eq_zero fun i hi => hQ0 ⟨i, (Finset.mem_filter.mp hi).2⟩
      have hrem0 : M_rem y (0, c'.succ, b) = 0 := congrFun hy0 (0, c'.succ, b)
      have hsplit : (∑ i : I, M_flat i y (0, c'.succ, b)) =
          (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ Q), M_flat i y (0, c'.succ, b)) + M_rem y (0, c'.succ, b) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ Q)]
        simp only [M_rem, LinearMap.sum_apply, Finset.sum_apply]
      rw [← htot, hsplit, hsum_Q, hrem0, add_zero]
    apply Subtype.ext; funext ⟨a, c, b⟩
    by_cases ha : a = 0 <;> by_cases hc : c = 0
    · subst ha hc; exact congrFun h_a0 b
    · subst ha; have hc2 : c = 1 ∨ c = 2 := by fin_cases c <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
      rcases hc2 with rfl | rfl; exact h_c_succ 0 b; exact h_c_succ 1 b
    · subst hc; have ha2 : a = 1 ∨ a = 2 := by fin_cases a <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
      rcases ha2 with rfl | rfl; exact congrFun (h_a_succ 0) b; exact congrFun (h_a_succ 1) b
    · have ha2 : a = 1 ∨ a = 2 := by fin_cases a <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
      have hc2 : c = 1 ∨ c = 2 := by fin_cases c <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
      rcases ha2 with rfl | rfl <;> rcases hc2 with rfl | rfl
      · exact hyC.2.2.2 0 0 b
      · exact hyC.2.2.2 0 1 b
      · exact hyC.2.2.2 1 0 b
      · exact hyC.2.2.2 1 1 b
  have hle_rem : finrank K Col ≤ finrank K M_rem.range := by
    have h2 : (M_rem.comp Col.subtype).range ≤ M_rem.range := by rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
    rw [← (M_rem.comp Col.subtype).finrank_range_of_inj hM_inj]
    exact Submodule.finrank_mono h2
  have hrng_sum : finrank K M_rem.range ≤ ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q), finrank K (M_flat i).range := by
    have hle : M_rem.range ≤ ⨆ i : {i : I // i ∉ Q}, (M_flat i.1).range := by
      rintro _ ⟨y, rfl⟩; simp only [M_rem, LinearMap.sum_apply]
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q), M_flat i y) =
          ∑ i : {i : I // i ∉ Q}, M_flat i.1 y :=
        (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ => rfl).symm
      rw [h1]; exact Submodule.sum_mem _ fun i _ => le_iSup (fun j : {i : I // i ∉ Q} => (M_flat j.1).range) i ⟨y, rfl⟩
    have hsum := finrank_iSup_le_sum_finrank_cb_w64 (fun i : {i : I // i ∉ Q} => (M_flat i.1).range)
    have hbij : (∑ i : {i : I // i ∉ Q}, finrank K (M_flat i.1).range) =
        ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q), finrank K (M_flat i).range :=
      Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ => rfl
    exact (Submodule.finrank_mono hle).trans (hsum.trans hbij.le)
  have hsum_bound : (∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q), finrank K (M_flat i).range) ≤
      ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q), crossRankBoundW64 (alg.U i) :=
    Finset.sum_le_sum fun i hi => hM_rank i (by by_contra hn; exact (Finset.mem_filter.mp hi).2 (hI_sub hn))
  exact hCol_dim.trans (hle_rem.trans (hrng_sum.trans hsum_bound))

private lemma cross_Q2_DB_dim_le_one_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hm10 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard ≤ 10)
    (hu0 : ∀ l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I), alg.V l.1 0 = 0) :
    let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
    let Q₂ : Set I := I_setᶜ ∪ {i ∈ I_set | crossRankBoundW64 (alg.U i) = 2}
    finrank K (Submodule.span K (Set.range (fun q : Q₂ => alg.V q.1 0))) ≤ 1 := by
  classical
  intro I_set Q₂
  let x_arm : I → (Fin 2 → K) := fun i c => alg.U i 0 c.succ
  let I_nzB := {i : I_set // alg.V i.1 0 ≠ 0}
  let W_map : Matrix (Fin 3) (Fin 3) K →ₗ[K] (I_nzB → K) :=
    { toFun := fun C i => trace (alg.W i.1.1 * C)
      map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  have hW_inj : Function.Injective W_map := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro C hC; ext r c
    have h0 := alg.trace_identity (vecMulVec (Pi.single 0 (1 : K)) (Pi.single r (1 : K)))
      (vecMulVec (Pi.single c (1 : K)) (Pi.single 0 (1 : K))) C
    have hlhs : trace (C * vecMulVec (Pi.single c (1 : K)) (Pi.single 0 (1 : K)) *
        vecMulVec (Pi.single 0 (1 : K)) (Pi.single r (1 : K))) = C r c := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three]
      fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_three]
    rw [hlhs] at h0; rw [h0]; apply Finset.sum_eq_zero; intro i _
    by_cases hiI : i ∈ I_set
    · by_cases hi_nz : alg.V i 0 ≠ 0
      · have hW0 := congrFun (LinearMap.mem_ker.mp hC) ⟨⟨i, hiI⟩, hi_nz⟩
        change trace (alg.W i * C) = 0 at hW0; rw [hW0, mul_zero]
      · push Not at hi_nz
        have hV0 : trace (alg.V i * vecMulVec (Pi.single c (1 : K)) (Pi.single 0 (1 : K))) = 0 := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Pi.single_apply]
          change alg.V i 0 c = 0; exact congrFun hi_nz c
        rw [hV0, mul_zero, zero_mul]
    · have hV0 : trace (alg.V i * vecMulVec (Pi.single c (1 : K)) (Pi.single 0 (1 : K))) = 0 := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Pi.single_apply]
        exact congrFun (hu0 ⟨i, hiI⟩) c
      rw [hV0, mul_zero, zero_mul]
  let evalB : (I_nzB → K) →ₗ[K] (Matrix (Fin 3) (Fin 3) K →ₗ[K] K) :=
    { toFun := fun w =>
        { toFun := fun C => ∑ i : I_nzB, w i * W_map C i
          map_add' := fun _ _ => by simp [map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun s _ => by simp [map_smul, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hev_surj : Function.Surjective evalB := fun φ => by
    let eW := LinearEquiv.ofInjective W_map hW_inj
    obtain ⟨W_c, hcpl⟩ := Submodule.exists_isCompl W_map.range
    let ψ := (φ.comp eW.symm.toLinearMap).comp (W_map.range.projectionOnto W_c hcpl)
    refine ⟨fun i => ψ (Pi.single i 1), LinearMap.ext fun C => ?_⟩
    have hsum : W_map C = ∑ i : I_nzB, W_map C i • Pi.single i (1 : K) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro hm; exact False.elim (hm (Finset.mem_univ i))
    change ∑ i : I_nzB, ψ (Pi.single i 1) * W_map C i = φ C
    calc ∑ i : I_nzB, ψ (Pi.single i 1) * W_map C i
        = ∑ i : I_nzB, W_map C i • ψ (Pi.single i 1) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ i : I_nzB, ψ (W_map C i • Pi.single i 1) := Finset.sum_congr rfl fun _ _ => (map_smul ψ _ _).symm
      _ = ψ (∑ i : I_nzB, W_map C i • Pi.single i 1) := (map_sum ψ _ _).symm
      _ = ψ (W_map C) := by rw [← hsum]
      _ = φ (eW.symm (eW C)) := by
          have hpr := Submodule.projectionOnto_apply_left hcpl ⟨W_map C, LinearMap.mem_range.mpr ⟨C, rfl⟩⟩
          change φ (eW.symm ((W_map.range.projectionOnto W_c hcpl)
            (⟨W_map C, LinearMap.mem_range.mpr ⟨C, rfl⟩⟩ : W_map.range).1)) = _
          rw [hpr]; rfl
      _ = φ C := congrArg φ (eW.symm_apply_apply C)
  have hpB_le10 : Fintype.card I_nzB ≤ 10 := by
    have hle : Fintype.card I_nzB ≤ Fintype.card I_set := Fintype.card_subtype_le _
    rw [Set.fintypeCard_eq_ncard I_set] at hle; have hm' : I_set.ncard ≤ 10 := hm10; omega
  have hev_ker_le1 : finrank K evalB.ker ≤ 1 := by
    have hd := evalB.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one, Module.finrank_fintype_fun_eq_card] at hd
    omega
  have hf_in_ker : ∀ (x : Fin 2 → K) (b : Fin 3 → K),
      (fun i : I_nzB => (x_arm i.1.1 ⬝ᵥ x) * (alg.V i.1.1 0 ⬝ᵥ b)) ∈ evalB.ker := fun x b => by
    rw [LinearMap.mem_ker]; apply LinearMap.ext; intro C
    let x3 : Fin 3 → K := fun c => if hc : c = 0 then 0 else x ⟨c.1 - 1, by omega⟩
    have h0 := alg.trace_identity (vecMulVec x3 (Pi.single (0 : Fin 3) (1 : K))) (vecMulVec b (Pi.single (0 : Fin 3) (1 : K))) C
    have hlhs : C * vecMulVec b (Pi.single (0 : Fin 3) (1 : K)) * vecMulVec x3 (Pi.single (0 : Fin 3) (1 : K)) = 0 := by
      have hBA : vecMulVec b (Pi.single (0 : Fin 3) (1 : K)) * vecMulVec x3 (Pi.single (0 : Fin 3) (1 : K)) = 0 := by
        ext r s; simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Matrix.zero_apply]
        rw [Finset.sum_eq_zero]; intro k _; by_cases hk : k = 0
        · subst hk; simp [x3]
        · simp [hk]
      rw [Matrix.mul_assoc, hBA, Matrix.mul_zero]
    rw [hlhs, Matrix.trace_zero] at h0
    have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ (i ∈ I_set ∧ alg.V i 0 ≠ 0)),
        trace (alg.U i * vecMulVec x3 (Pi.single (0 : Fin 3) (1 : K))) * trace (alg.V i * vecMulVec b (Pi.single (0 : Fin 3) (1 : K))) *
          trace (alg.W i * C)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot := (Finset.mem_filter.mp hi).2; rw [not_and_or, not_not] at hnot
        have hV0 : trace (alg.V i * vecMulVec b (Pi.single (0 : Fin 3) (1 : K))) = 0 := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Pi.single_apply]
          change (alg.V i 0 ⬝ᵥ b) = 0
          rcases hnot with hiJ | hi0
          · rw [hu0 ⟨i, hiJ⟩, zero_dotProduct]
          · rw [hi0, zero_dotProduct]
        rw [hV0, mul_zero, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_set ∧ alg.V i 0 ≠ 0), h_not, add_zero] at h0
    simp only [evalB, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    change (∑ i : I_nzB, ((x_arm i.1.1 ⬝ᵥ x) * (alg.V i.1.1 0 ⬝ᵥ b)) * W_map C i) = 0
    refine (Finset.sum_bij (fun i _ => i.1.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.1.2, i.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun x' hx' => ⟨⟨⟨x', (Finset.mem_filter.mp hx').2.1⟩, (Finset.mem_filter.mp hx').2.2⟩, Finset.mem_univ _, rfl⟩)
      fun i _ => by
        have hU : trace (alg.U i.1.1 * vecMulVec x3 (Pi.single (0 : Fin 3) (1 : K))) = x_arm i.1.1 ⬝ᵥ x := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Pi.single_apply, Fin.sum_univ_three, Fin.sum_univ_two, x3, x_arm, dotProduct]
        have hV : trace (alg.V i.1.1 * vecMulVec b (Pi.single (0 : Fin 3) (1 : K))) = alg.V i.1.1 0 ⬝ᵥ b := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Pi.single_apply, dotProduct, mul_comm]
        rw [hU, hV]; rfl).trans h0.symm
  by_contra! hge2
  let D_B := Submodule.span K (Set.range (fun q : Q₂ => alg.V q.1 0))
  obtain ⟨q₀, hq₀_ne⟩ : ∃ q₀ : Q₂, alg.V q₀.1 0 ≠ 0 := by
    by_contra! hz; have hbot : D_B ≤ ⊥ := Submodule.span_le.mpr (by rintro _ ⟨q, rfl⟩; simp [hz q])
    have hdb0 := (Submodule.finrank_mono hbot).trans (by rw [finrank_bot])
    dsimp only [D_B] at hdb0; omega
  obtain ⟨q₁, hq₁_not⟩ : ∃ q₁ : Q₂, alg.V q₁.1 0 ∉ Submodule.span K {alg.V q₀.1 0} := by
    by_contra! hle
    have hle_sp : D_B ≤ Submodule.span K {alg.V q₀.1 0} := Submodule.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hle q)
    have hdb1 := (Submodule.finrank_mono hle_sp).trans (finrank_span_singleton hq₀_ne).le
    dsimp only [D_B] at hdb1; omega
  have hq₁_ne : alg.V q₁.1 0 ≠ 0 := fun h0 => hq₁_not (h0 ▸ Submodule.zero_mem _)
  have hq0_I2 : q₀.1 ∈ I_set ∧ crossRankBoundW64 (alg.U q₀.1) = 2 := by
    rcases q₀.2 with hJ | hI2; exact False.elim (hq₀_ne (hu0 ⟨q₀.1, hJ⟩)); exact hI2
  have hq1_I2 : q₁.1 ∈ I_set ∧ crossRankBoundW64 (alg.U q₁.1) = 2 := by
    rcases q₁.2 with hJ | hI2; exact False.elim (hq₁_ne (hu0 ⟨q₁.1, hJ⟩)); exact hI2
  have hx_ne : ∀ i, crossRankBoundW64 (alg.U i) = 2 → x_arm i ≠ 0 := fun i hi2 hz => by
    rw [crossRankBoundW64, if_pos (Or.inl fun c => by simpa [x_arm] using congrFun hz c)] at hi2
    omega
  let i₀ : I_nzB := ⟨⟨q₀.1, hq0_I2.1⟩, hq₀_ne⟩
  let i₁ : I_nzB := ⟨⟨q₁.1, hq1_I2.1⟩, hq₁_ne⟩
  obtain ⟨x₀, hx₀⟩ := exists_dotProduct_eq_one (x_arm q₀.1) (hx_ne q₀.1 hq0_I2.2)
  obtain ⟨x₁, hx₁⟩ := exists_dotProduct_eq_one (x_arm q₁.1) (hx_ne q₁.1 hq1_I2.2)
  have hli_β : LinearIndependent K ![alg.V q₀.1 0, alg.V q₁.1 0] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    by_cases hb : b = 0
    · rw [hb, zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.mp hab).resolve_right hq₀_ne, hb⟩
    · exfalso; apply hq₁_not; rw [Submodule.mem_span_singleton]; refine ⟨-(b⁻¹) * a, ?_⟩
      have h1 : b • alg.V q₁.1 0 = -(a • alg.V q₀.1 0) := eq_neg_of_add_eq_zero_right hab
      calc (-(b⁻¹) * a) • alg.V q₀.1 0 = b⁻¹ • (-(a • alg.V q₀.1 0)) := by rw [neg_mul, neg_smul, smul_neg, smul_smul]
        _ = b⁻¹ • (b • alg.V q₁.1 0) := by rw [← h1]
        _ = alg.V q₁.1 0 := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
  obtain ⟨b_dual, hb_dual⟩ := dual_basis_for_subset_w64 ![alg.V q₀.1 0, alg.V q₁.1 0]
    (Finset.univ : Finset (Fin 2)) (hli_β.comp Subtype.val Subtype.val_injective)
  let f₀ : evalB.ker := ⟨_, hf_in_ker x₀ (b_dual ⟨0, Finset.mem_univ _⟩)⟩
  let f₁ : evalB.ker := ⟨_, hf_in_ker x₁ (b_dual ⟨1, Finset.mem_univ _⟩)⟩
  have hli_f : LinearIndependent K ![f₀, f₁] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    have hi0 := congrArg (fun z : evalB.ker => z.1 i₀) hab
    have hi1 := congrArg (fun z : evalB.ker => z.1 i₁) hab
    simp only [f₀, f₁, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply] at hi0 hi1
    have h00 : alg.V q₀.1 0 ⬝ᵥ b_dual ⟨0, Finset.mem_univ _⟩ = 1 := by
      simpa using hb_dual ⟨0, Finset.mem_univ _⟩ ⟨0, Finset.mem_univ _⟩
    have h01 : alg.V q₀.1 0 ⬝ᵥ b_dual ⟨1, Finset.mem_univ _⟩ = 0 := by
      simpa using hb_dual ⟨0, Finset.mem_univ _⟩ ⟨1, Finset.mem_univ _⟩
    have h10 : alg.V q₁.1 0 ⬝ᵥ b_dual ⟨0, Finset.mem_univ _⟩ = 0 := by
      simpa using hb_dual ⟨1, Finset.mem_univ _⟩ ⟨0, Finset.mem_univ _⟩
    have h11 : alg.V q₁.1 0 ⬝ᵥ b_dual ⟨1, Finset.mem_univ _⟩ = 1 := by
      simpa using hb_dual ⟨1, Finset.mem_univ _⟩ ⟨1, Finset.mem_univ _⟩
    have hx0' : x_arm q₀.1 ⬝ᵥ x₀ = 1 := (dotProduct_comm _ _).trans hx₀
    have hx1' : x_arm q₁.1 ⬝ᵥ x₁ = 1 := (dotProduct_comm _ _).trans hx₁
    dsimp only [i₀, i₁] at hi0 hi1
    rw [h00, h01, hx0'] at hi0
    rw [h10, h11, hx1'] at hi1
    simp at hi0 hi1; exact ⟨hi0, hi1⟩
  have h2 := (Submodule.finrank_le (Submodule.span K (Set.range ![f₀, f₁]))).trans'
    (by rw [finrank_span_eq_card hli_f, Fintype.card_fin])
  omega

private lemma cross_both_zero_impossible_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (hm10 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard ≤ 10)
    (hu0 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => alg.V l.1 0))) = 0)
    (hv0 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => fun r => alg.W l.1 r 0))) = 0) :
    False := by
  classical
  let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
  let J : Set I := I_setᶜ
  have hβ0 : ∀ l : J, alg.V l.1 0 = 0 := fun l => by
    have hm : alg.V l.1 0 ∈ Submodule.span K (Set.range (fun l : J => alg.V l.1 0)) := Submodule.subset_span ⟨l, rfl⟩
    rw [Submodule.finrank_eq_zero.mp hu0, Submodule.mem_bot] at hm; exact hm
  have hγ0 : ∀ l : J, (fun r => alg.W l.1 r 0) = 0 := fun l => by
    have hm : (fun r => alg.W l.1 r 0) ∈ Submodule.span K (Set.range (fun l : J => fun r => alg.W l.1 r 0)) := Submodule.subset_span ⟨l, rfl⟩
    rw [Submodule.finrank_eq_zero.mp hv0, Submodule.mem_bot] at hm; exact hm
  let I2_fin := Finset.univ.filter (fun i : I => i ∈ I_set ∧ crossRankBoundW64 (alg.U i) = 2)
  let I1_fin := Finset.univ.filter (fun i : I => i ∈ I_set ∧ crossRankBoundW64 (alg.U i) ≠ 2)
  have hQ_J := cross_flattening_rank_le_w64 alg J subset_rfl
  dsimp only at hQ_J
  have hs0 : finrank K (Submodule.span K (Set.range (fun q : J => alg.V q.1 0))) = 0 := hu0
  have ht0 : finrank K (Submodule.span K (Set.range (fun q : J => fun r => alg.W q.1 r 0))) = 0 := hv0
  rw [hs0, ht0] at hQ_J
  have hsum_J : (∑ i ∈ Finset.univ.filter (fun i : I => i ∉ J), crossRankBoundW64 (alg.U i)) =
      I_set.ncard + I2_fin.card := by
    have hfilt_eq : Finset.univ.filter (fun i : I => i ∉ J) = Finset.univ.filter (fun i : I => i ∈ I_set) := by
      ext i; simp [J]
    rw [hfilt_eq]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i : I => i ∈ I_set))
      (fun i : I => crossRankBoundW64 (alg.U i) = 2) (fun i => crossRankBoundW64 (alg.U i))).symm
    rw [hsplit]
    have h2 : ∑ i ∈ (Finset.univ.filter (fun i : I => i ∈ I_set)).filter (fun i => crossRankBoundW64 (alg.U i) = 2),
        crossRankBoundW64 (alg.U i) = 2 * I2_fin.card := by
      have hsub : (Finset.univ.filter (fun i : I => i ∈ I_set)).filter (fun i => crossRankBoundW64 (alg.U i) = 2) = I2_fin := by
        ext i; simp [I2_fin]
      rw [hsub, Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.2, Finset.sum_const, smul_eq_mul]; ring
    have h1 : ∑ i ∈ (Finset.univ.filter (fun i : I => i ∈ I_set)).filter (fun i => ¬ crossRankBoundW64 (alg.U i) = 2),
        crossRankBoundW64 (alg.U i) = 1 * I1_fin.card := by
      have hsub : (Finset.univ.filter (fun i : I => i ∈ I_set)).filter (fun i => ¬ crossRankBoundW64 (alg.U i) = 2) = I1_fin := by
        ext i; simp [I1_fin]
      rw [hsub, Finset.sum_congr rfl fun i hi => by
        have h := (Finset.mem_filter.mp hi).2.2; unfold crossRankBoundW64 at h ⊢; split_ifs at h ⊢; rfl; contradiction,
        Finset.sum_const, smul_eq_mul]; ring
    have htot : I2_fin.card + I1_fin.card = I_set.ncard := by
      have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i : I => i ∈ I_set))
        (p := fun i => crossRankBoundW64 (alg.U i) = 2)
      have h_eq1 : (Finset.univ.filter (fun i : I => i ∈ I_set)).filter (fun i => crossRankBoundW64 (alg.U i) = 2) = I2_fin := by
        ext i; simp [I2_fin]
      have h_eq2 : (Finset.univ.filter (fun i : I => i ∈ I_set)).filter (fun i => ¬ crossRankBoundW64 (alg.U i) = 2) = I1_fin := by
        ext i; simp [I1_fin]
      have h_nc : I_set.ncard = (Finset.univ.filter (fun i : I => i ∈ I_set)).card := by
        rw [← Set.fintypeCard_eq_ncard I_set, Fintype.card_of_subtype (Finset.univ.filter (fun i : I => i ∈ I_set)) (fun i => by simp)]
      rw [h_eq1, h_eq2, ← h_nc] at hs; exact hs
    rw [h2, h1]; omega
  have h15 : 15 ≤ I_set.ncard + I2_fin.card := by
    have h15_pre : 15 ≤ 2 * (3 - 0) + 2 * (3 - 0) + (3 - 0 - 0) := by decide
    have h15_q : 15 ≤ ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ J), crossRankBoundW64 (alg.U i) :=
      h15_pre.trans (by convert hQ_J)
    rwa [hsum_J] at h15_q
  let Q₂ : Set I := J ∪ {i ∈ I_set | crossRankBoundW64 (alg.U i) = 2}
  have hs_le1 : finrank K (Submodule.span K (Set.range (fun q : Q₂ => alg.V q.1 0))) ≤ 1 :=
    cross_Q2_DB_dim_le_one_w64 alg hm10 hβ0
  have ht_le1 : finrank K (Submodule.span K (Set.range (fun q : Q₂ => fun r => alg.W q.1 r 0))) ≤ 1 := by
    let algR := alg.reflect
    have hI_eq : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0} = I_set := by
      ext i; simp [algR, ExactAlgorithm.reflect, Coefficients.reflect, Matrix.transpose_apply]
      exact ⟨fun h r c hr hc => h c r hc hr, fun h r c hr hc => h c r hc hr⟩
    have hm10_R : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}.ncard ≤ 10 := hI_eq ▸ hm10
    have hγ0_R : ∀ l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}ᶜ : Set I), algR.V l.1 0 = 0 := fun l => by
      have hlJ : l.1 ∈ J := by change l.1 ∉ I_set; rw [← hI_eq]; exact l.2
      exact hγ0 ⟨l.1, hlJ⟩
    have hR := cross_Q2_DB_dim_le_one_w64 algR hm10_R hγ0_R
    have hrb_eq : ∀ i, crossRankBoundW64 (algR.U i) = crossRankBoundW64 (alg.U i) := fun i => by
      simp only [crossRankBoundW64, algR, ExactAlgorithm.reflect, Coefficients.reflect, Matrix.transpose_apply, or_comm]
    let Q₂_R : Set I := ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0} : Set I)ᶜ ∪
      {i ∈ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0} | crossRankBoundW64 (algR.U i) = 2}
    have hQ_eq : Q₂_R = Q₂ := by ext i; simp [Q₂_R, Q₂, J, hI_eq, hrb_eq]
    have hsp_le : Submodule.span K (Set.range (fun q : Q₂ => fun r => alg.W q.1 r 0)) ≤
        Submodule.span K (Set.range (fun q : Q₂_R => algR.V q.1 0)) := by
      rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩
      exact Submodule.subset_span ⟨⟨q.1, hQ_eq.symm ▸ q.2⟩, rfl⟩
    exact (Submodule.finrank_mono hsp_le).trans hR
  have hQ_Q2 := cross_flattening_rank_le_w64 alg Q₂ Set.subset_union_left
  dsimp only at hQ_Q2
  have hsum_Q2 : (∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q₂), crossRankBoundW64 (alg.U i)) = I1_fin.card := by
    have hsub : Finset.univ.filter (fun i : I => i ∉ Q₂) = I1_fin := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, I1_fin, Q₂, J, Set.mem_union,
        Set.mem_compl_iff, not_or, not_not, Set.mem_setOf_eq, not_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
    rw [hsub, Finset.sum_congr rfl fun i hi => by
      have h := (Finset.mem_filter.mp hi).2.2; unfold crossRankBoundW64 at h ⊢; split_ifs at h ⊢; rfl; contradiction,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hI1_card : I1_fin.card + I2_fin.card = I_set.ncard := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i : I => i ∈ I_set))
      (p := fun i => crossRankBoundW64 (alg.U i) = 2)
    have h_eq1 : (Finset.univ.filter (fun i : I => i ∈ I_set)).filter (fun i => crossRankBoundW64 (alg.U i) = 2) = I2_fin := by
      ext i; simp [I2_fin]
    have h_eq2 : (Finset.univ.filter (fun i : I => i ∈ I_set)).filter (fun i => ¬ crossRankBoundW64 (alg.U i) = 2) = I1_fin := by
      ext i; simp [I1_fin]
    have h_nc : I_set.ncard = (Finset.univ.filter (fun i : I => i ∈ I_set)).card := by
      rw [← Set.fintypeCard_eq_ncard I_set, Fintype.card_of_subtype (Finset.univ.filter (fun i : I => i ∈ I_set)) (fun i => by simp)]
    rw [h_eq1, h_eq2, ← h_nc] at hs; omega
  have hI_le10 : I_set.ncard ≤ 10 := hm10
  have h9_le_I1 : 9 ≤ I1_fin.card := by
    have h9_le_lhs : 9 ≤ 2 * (3 - finrank K (Submodule.span K (Set.range (fun q : Q₂ => alg.V q.1 0)))) +
        2 * (3 - finrank K (Submodule.span K (Set.range (fun q : Q₂ => fun r => alg.W q.1 r 0)))) +
        (3 - finrank K (Submodule.span K (Set.range (fun q : Q₂ => alg.V q.1 0))) -
          finrank K (Submodule.span K (Set.range (fun q : Q₂ => fun r => alg.W q.1 r 0)))) := by omega
    have h9_sum : 9 ≤ ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ Q₂), crossRankBoundW64 (alg.U i) :=
      h9_le_lhs.trans (by convert hQ_Q2)
    rwa [hsum_Q2] at h9_sum
  omega

theorem cross_ge_eight_forces_eight_one_one_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (h8 : 8 ≤ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard) :
    let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
    let J : Set I := I_setᶜ
    I_set.ncard = 8 ∧
      finrank K (Submodule.span K (Set.range (fun l : J => alg.V l.1 0))) = 1 ∧
      finrank K (Submodule.span K (Set.range (fun l : J => fun r => alg.W l.1 r 0))) = 1 := by
  intro I_set J
  have huv := cross_uv_substitution_le_ten_w64 alg hl
  have h1s := cross_one_sided_zero_impossible_w64 alg hl
  dsimp only [I_set, J] at *
  have hm10 : {i : I | ∀ (r c : Fin 3), r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard ≤ 10 := by omega
  by_cases hu0 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => alg.V l.1 0))) = 0
  · by_cases hv0 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => fun r => alg.W l.1 r 0))) = 0
    · exact False.elim (cross_both_zero_impossible_w64 alg hl hm10 hu0 hv0)
    · exact False.elim ((h1s hm10).2 (by omega) hu0)
  · by_cases hv0 : finrank K (Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ : Set I) => fun r => alg.W l.1 r 0))) = 0
    · exact False.elim ((h1s hm10).1 (by omega) hv0)
    · exact ⟨by omega, by omega, by omega⟩

end CrossBothZeroW64

end MMRank.ExactAlgorithm

