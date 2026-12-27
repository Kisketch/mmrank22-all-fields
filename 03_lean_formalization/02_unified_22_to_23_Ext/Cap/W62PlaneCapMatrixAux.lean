import Cap.W61PlaneCapEightSixSevenSubcases
import MMRank.TwoByTwoLengthBound
import MMRank.ConductorLengthBounds

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

lemma compl_ncard_sub_three_w62 {α : Type*} [Fintype α] {S : Set α}
    (hS : S.ncard = 3) :
    Fintype.card (Sᶜ : Set α) = Fintype.card α - 3 := by
  have hc := S.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, hS, ← Set.fintypeCard_eq_ncard Sᶜ] at hc
  omega

section MatrixAuxW62

variable {K : Type uK} [Field K]

lemma three_by_two_matrix_rank_normal_form_w62 (H : Matrix (Fin 3) (Fin 2) K) (hH : H ≠ 0) :
    ∃ (R : (Matrix (Fin 3) (Fin 3) K)ˣ) (L : (Matrix (Fin 2) (Fin 2) K)ˣ),
      ((↑R : Matrix (Fin 3) (Fin 3) K) * H * (↑L : Matrix (Fin 2) (Fin 2) K) = Matrix.single 0 0 (1 : K)) ∨
      ((↑R : Matrix (Fin 3) (Fin 3) K) * H * (↑L : Matrix (Fin 2) (Fin 2) K) =
        Matrix.single 0 0 (1 : K) + Matrix.single 1 1 (1 : K)) := by
  let c₀ : Fin 3 → K := fun i => H i 0; let c₁ : Fin 3 → K := fun i => H i 1
  by_cases hli : LinearIndependent K ![c₀, c₁]
  · obtain ⟨U, hU0, hU1⟩ := exists_unit_cols_from_pair_w62 c₀ c₁ hli
    refine ⟨U⁻¹, 1, Or.inr ?_⟩
    have hmul : (↑U : Matrix (Fin 3) (Fin 3) K) * ((↑(U⁻¹) : Matrix (Fin 3) (Fin 3) K) * H * (↑(1 : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K)) =
        (↑U : Matrix (Fin 3) (Fin 3) K) * ((Matrix.single 0 0 (1 : K) : Matrix (Fin 3) (Fin 2) K) + Matrix.single 1 1 (1 : K)) := by
      simp only [Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      ext p q; fin_cases q
      · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.single_apply, Fin.sum_univ_three]
        have h0 : (↑U : Matrix (Fin 3) (Fin 3) K) p 0 = c₀ p := congrFun hU0 p
        rw [h0]; simp [c₀]
      · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.single_apply, Fin.sum_univ_three]
        have h1 : (↑U : Matrix (Fin 3) (Fin 3) K) p 1 = c₁ p := congrFun hU1 p
        rw [h1]; simp [c₁]
    simpa [← Matrix.mul_assoc] using congrArg (fun M => (↑(U⁻¹) : Matrix (Fin 3) (Fin 3) K) * M) hmul
  · have hex_dep : ∃ (L : (Matrix (Fin 2) (Fin 2) K)ˣ) (v₀ : Fin 3 → K),
        v₀ ≠ 0 ∧ (fun i => (H * (↑L : Matrix (Fin 2) (Fin 2) K)) i 0) = v₀ ∧
          (fun i => (H * (↑L : Matrix (Fin 2) (Fin 2) K)) i 1) = 0 := by
      by_cases hc0 : c₀ = 0
      · have hc1 : c₁ ≠ 0 := fun h1 => hH (Matrix.ext fun i j => by fin_cases j <;> [exact congrFun hc0 i; exact congrFun h1 i])
        let L : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨!![(0 : K), 1; 1, 0], !![(0 : K), 1; 1, 0],
          by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        exact ⟨L, c₁, hc1, by ext i; simp [L, Matrix.mul_apply, Fin.sum_univ_two, c₁],
          by ext i; have hi0 : H i 0 = 0 := congrFun hc0 i; simp [L, Matrix.mul_apply, Fin.sum_univ_two, hi0]⟩
      · have hc1_sp : c₁ ∈ Submodule.span K {c₀} := by
          by_contra hn; apply hli; rw [linearIndependent_fin2]
          refine ⟨fun h => by dsimp at h; exact hn (h ▸ Submodule.zero_mem _), fun a ha => ?_⟩
          dsimp at ha
          by_cases ha0 : a = 0
          · rw [ha0, zero_smul] at ha; exact hc0 ha.symm
          · exact hn (Submodule.mem_span_singleton.mpr ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩)
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hc1_sp
        let L : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨!![(1 : K), -a; 0, 1], !![(1 : K), a; 0, 1],
          by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        refine ⟨L, c₀, hc0, by ext i; simp [L, Matrix.mul_apply, Fin.sum_univ_two, c₀], ?_⟩
        ext i; have hai := congrFun ha i; change a * H i 0 = H i 1 at hai
        simp [L, Matrix.mul_apply, Fin.sum_univ_two, ← hai]; ring
    obtain ⟨L, v₀, hv0, hcol0, hcol1⟩ := hex_dep
    obtain ⟨v₁, hv₁⟩ := extend_vec_outside_span_w62 (Submodule.span K {v₀}) ((finrank_span_singleton hv0).le.trans (by decide))
    obtain ⟨U, hU0, _⟩ := exists_unit_cols_from_pair_w62 v₀ v₁ (by
      rw [linearIndependent_fin2]
      refine ⟨fun h => by dsimp at h; exact hv₁ (h ▸ Submodule.zero_mem _), fun c hc => ?_⟩
      dsimp at hc
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul] at hc; exact hv0 hc.symm
      · exact hv₁ (Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩))
    refine ⟨U⁻¹, L, Or.inl ?_⟩
    have hmul : (↑U : Matrix (Fin 3) (Fin 3) K) * ((↑(U⁻¹) : Matrix (Fin 3) (Fin 3) K) * H * (↑L : Matrix (Fin 2) (Fin 2) K)) =
        (↑U : Matrix (Fin 3) (Fin 3) K) * (Matrix.single 0 0 (1 : K) : Matrix (Fin 3) (Fin 2) K) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (↑U : Matrix (Fin 3) (Fin 3) K),
        Units.mul_inv, Matrix.one_mul]
      ext p q; fin_cases q <;> dsimp
      · have h0 : (↑U : Matrix (Fin 3) (Fin 3) K) p 0 = v₀ p := congrFun hU0 p
        have hc0' : (H * (↑L : Matrix (Fin 2) (Fin 2) K)) p 0 = v₀ p := congrFun hcol0 p
        rw [hc0']; simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
        rw [h0]; simp
      · have hc1' : (H * (↑L : Matrix (Fin 2) (Fin 2) K)) p 1 = 0 := congrFun hcol1 p
        rw [hc1']; simp [Matrix.mul_apply]
    simpa [← Matrix.mul_assoc] using congrArg (fun M => (↑(U⁻¹) : Matrix (Fin 3) (Fin 3) K) * M) hmul

lemma two_by_three_dependent_cols_common_image_w62
    (H₁ H₂ : Matrix (Fin 3) (Fin 2) K) (hli : LinearIndependent K ![H₁, H₂])
    (hdep : ∀ w : Fin 3 → K, ¬ LinearIndependent K ![w ᵥ* H₁, w ᵥ* H₂]) :
    ∃ (u₀ : Fin 2 → K) (v₁ v₂ : Fin 3 → K), u₀ ≠ 0 ∧ H₁ = vecMulVec v₁ u₀ ∧ H₂ = vecMulVec v₂ u₀ := by
  have hrk1 : ∀ (A B : Matrix (Fin 3) (Fin 2) K), LinearIndependent K ![A, B] →
      (∀ w : Fin 3 → K, ¬ LinearIndependent K ![w ᵥ* A, w ᵥ* B]) →
      ∃ (u : Fin 2 → K) (v : Fin 3 → K), u ≠ 0 ∧ v ≠ 0 ∧ A = vecMulVec v u := by
    intro A B hAB hdepAB
    let fA : (Fin 3 → K) →ₗ[K] (Fin 2 → K) := A.vecMulLinear
    by_cases hsurj : Function.Surjective fA
    · obtain ⟨w₀, hw₀⟩ := hsurj (Pi.single 0 1); obtain ⟨w₁, hw₁⟩ := hsurj (Pi.single 1 1)
      have hdim_ker : finrank K fA.ker = 1 := by
        have hd := fA.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hd; omega
      obtain ⟨z, hz_ker, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show fA.ker ≠ ⊥ from fun hz => by rw [hz, finrank_bot] at hdim_ker; omega)
      have hdp : ∀ w : Fin 3 → K, w ᵥ* A ≠ 0 → ∃ c : K, w ᵥ* B = c • (w ᵥ* A) := fun w hw => by
        by_contra! hno; apply hdepAB w; rw [linearIndependent_fin2]
        refine ⟨fun hb => hno 0 (by simpa using hb), fun c hc => ?_⟩
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hc; exact hw (by simpa using hc.symm)
        · exact hno c⁻¹ (by
            have h1 : c • (w ᵥ* B) = w ᵥ* A := by simpa using hc
            have h2 := congrArg (fun x => c⁻¹ • x) h1
            simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
            exact h2)
      obtain ⟨c₀, hc₀⟩ := hdp w₀ (by rw [show w₀ ᵥ* A = fA w₀ from rfl, hw₀]; intro hz; exact one_ne_zero (congrFun hz 0))
      obtain ⟨c₁, hc₁⟩ := hdp w₁ (by rw [show w₁ ᵥ* A = fA w₁ from rfl, hw₁]; intro hz; exact one_ne_zero (congrFun hz 1))
      obtain ⟨c₃, hc₃⟩ := hdp (w₀ + w₁) (by
        rw [Matrix.add_vecMul, show w₀ ᵥ* A = fA w₀ from rfl, show w₁ ᵥ* A = fA w₁ from rfl, hw₀, hw₁]
        intro hz; have hz0 := congrFun hz 0; simp at hz0)
      rw [Matrix.add_vecMul, Matrix.add_vecMul, hc₀, hc₁, show w₀ ᵥ* A = fA w₀ from rfl,
        show w₁ ᵥ* A = fA w₁ from rfl, hw₀, hw₁] at hc₃
      have hc_eq : c₁ = c₀ := (by simpa using congrFun hc₃ 1 : c₁ = c₃).trans (by simpa using congrFun hc₃ 0 : c₀ = c₃).symm
      obtain ⟨d₀, hd₀⟩ := hdp (w₀ + z) (by
        rw [Matrix.add_vecMul, show w₀ ᵥ* A = fA w₀ from rfl, hw₀, show z ᵥ* A = fA z from rfl, LinearMap.mem_ker.mp hz_ker, add_zero]
        intro hz; exact one_ne_zero (congrFun hz 0))
      rw [Matrix.add_vecMul, Matrix.add_vecMul, hc₀, show w₀ ᵥ* A = fA w₀ from rfl, hw₀,
        show z ᵥ* A = fA z from rfl, LinearMap.mem_ker.mp hz_ker, add_zero] at hd₀
      obtain ⟨d₁, hd₁⟩ := hdp (w₁ + z) (by
        rw [Matrix.add_vecMul, show w₁ ᵥ* A = fA w₁ from rfl, hw₁, show z ᵥ* A = fA z from rfl, LinearMap.mem_ker.mp hz_ker, add_zero]
        intro hz; exact one_ne_zero (congrFun hz 1))
      rw [Matrix.add_vecMul, Matrix.add_vecMul, hc₁, show w₁ ᵥ* A = fA w₁ from rfl, hw₁,
        show z ᵥ* A = fA z from rfl, LinearMap.mem_ker.mp hz_ker, add_zero] at hd₁
      have hzB_zero : z ᵥ* B = 0 := by
        ext s; fin_cases s
        · simpa [Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using congrFun hd₁ 0
        · simpa [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using congrFun hd₀ 1
      have hBeq : B = c₀ • A := by
        ext i j; let r := fA (Pi.single i 1); let w_rem := Pi.single i (1 : K) - r 0 • w₀ - r 1 • w₁
        have hker_rem : w_rem ∈ fA.ker := by rw [LinearMap.mem_ker]; simp only [w_rem, map_sub, map_smul, hw₀, hw₁]; ext s; fin_cases s <;> simp [r]
        obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp ((eq_span_singleton_of_mem_of_finrank_eq_one hdim_ker hz_ker hz_ne) ▸ hker_rem)
        have hpi : Pi.single i (1 : K) = r 0 • w₀ + r 1 • w₁ + α • z := by have := hα; simp only [w_rem] at this; rw [this]; abel
        have hBpi : (Pi.single i (1 : K) ᵥ* B) = c₀ • (Pi.single i (1 : K) ᵥ* A) := by
          rw [hpi, Matrix.add_vecMul, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
            hc₀, hc₁, hc_eq, hzB_zero, smul_zero, add_zero, Matrix.add_vecMul, Matrix.add_vecMul,
            Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, show z ᵥ* A = fA z from rfl,
            LinearMap.mem_ker.mp hz_ker, smul_zero, add_zero, smul_add, smul_comm c₀ (r 0), smul_comm c₀ (r 1)]
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun hBpi j
      exfalso; exact one_ne_zero (neg_eq_zero.mp ((LinearIndependent.pair_iff.mp hAB) c₀ (-1)
        (by rw [← hBeq, neg_one_smul, add_neg_cancel])).2)
    · have hAne : A ≠ 0 := hAB.ne_zero 0
      have hrng_lt : finrank K fA.range < 2 := by
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (fun ht => hsurj (LinearMap.range_eq_top.mp ht)))
        rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt; exact hlt
      have hrng_pos : 0 < finrank K fA.range := by
        by_contra! h0
        have hz : finrank K fA.range = 0 := by omega
        have hbot := Submodule.finrank_eq_zero.mp hz
        obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by by_contra! hz'; exact hAne (Matrix.ext hz')
        apply hij
        have h0' := congrFun (show fA (Pi.single i 1) = 0 from by rw [← Submodule.mem_bot (R := K), ← hbot]; exact ⟨Pi.single i 1, rfl⟩) j
        simpa [fA, Matrix.vecMul, dotProduct, Pi.single_apply] using h0'
      have hrng1 : finrank K fA.range = 1 := by omega
      obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show fA.range ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hrng1; omega)
      choose v hv using (fun i : Fin 3 => Submodule.mem_span_singleton.mp
        (by rw [← eq_span_singleton_of_mem_of_finrank_eq_one hrng1 hu_mem hu_ne]; exact ⟨Pi.single i 1, rfl⟩))
      have hv_ne : v ≠ 0 := fun hz => hAne (Matrix.ext fun i j => by
        have hi := congrFun (hv i) j
        simp only [fA, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hi
        change A i j = 0
        have hzi : v i = 0 := congrFun hz i
        rw [← hi, hzi, zero_mul])
      refine ⟨u, v, hu_ne, hv_ne, Matrix.ext fun i j => ?_⟩
      have hi := congrFun (hv i) j
      simp only [fA, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hi
      simpa [vecMulVec] using hi.symm
  obtain ⟨u₁, v₁, hu₁, hv₁, hH1⟩ := hrk1 H₁ H₂ hli hdep
  have hli_swap : LinearIndependent K ![H₂, H₁] := by
    rw [linearIndependent_fin2]; refine ⟨hli.ne_zero 0, fun c hc => ?_⟩
    dsimp at hc
    exact one_ne_zero (neg_eq_zero.mp ((LinearIndependent.pair_iff.mp hli) c (-1) (by rw [hc, neg_one_smul, add_neg_cancel])).2)
  obtain ⟨u₂, v₂, hu₂, hv₂, hH2⟩ := hrk1 H₂ H₁ hli_swap (fun w hw => hdep w (by
    rw [linearIndependent_fin2] at hw ⊢
    refine ⟨fun h1 => hw.2 0 (by dsimp at h1 ⊢; rw [zero_smul, h1.symm]), fun c hc => ?_⟩
    dsimp at hc
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at hc; exact hw.1 (by dsimp; exact hc.symm)
    · exact hw.2 c⁻¹ (by
        have h1 := congrArg (fun x => c⁻¹ • x) hc
        simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
        exact h1.symm)))
  have hu_dep : ¬ LinearIndependent K ![u₁, u₂] := fun huli => by
    have hex_w : ∃ w : Fin 3 → K, w ⬝ᵥ v₁ ≠ 0 ∧ w ⬝ᵥ v₂ ≠ 0 := by
      by_cases hv : v₂ ∈ Submodule.span K {v₁}
      · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
        have ha0 : a ≠ 0 := fun hz => hv₂ (by rw [hz, zero_smul] at ha; exact ha.symm)
        obtain ⟨w, hw⟩ := exists_dotProduct_eq_one v₁ hv₁
        exact ⟨w, by rw [hw]; exact one_ne_zero, by rw [← ha, dotProduct_smul, smul_eq_mul, hw, mul_one]; exact ha0⟩
      · have horth_eq : ∀ v : Fin 3 → K, v ≠ 0 → coordinateOrthogonal (coordinateHyperplane v) = Submodule.span K {v} := fun v hv0 =>
          (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (by intro u hu; rw [Set.mem_singleton_iff] at hu; rw [hu]; intro w hw; change w ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hw))
            (by have h1 := finrank_coordinateHyperplane_add_one v hv0; rw [finrank_coordinateOrthogonal, finrank_span_singleton hv0, Fintype.card_fin] at *; omega)).symm
        have hnot1 : ¬ (coordinateHyperplane v₂ ≤ coordinateHyperplane v₁) := fun hle => hv (by
          have hv1_mem : v₁ ∈ coordinateOrthogonal (coordinateHyperplane v₂) := fun w hw => by
            change w ⬝ᵥ v₁ = 0; rw [dotProduct_comm]; exact hle hw
          rw [horth_eq v₂ hv₂] at hv1_mem
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv1_mem
          have ha0 : a ≠ 0 := fun hz => hv₁ (by rw [hz, zero_smul] at ha; exact ha.symm)
          exact Submodule.mem_span_singleton.mpr ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩)
        have hnot2 : ¬ (coordinateHyperplane v₁ ≤ coordinateHyperplane v₂) := fun hle => hv (by
          have hv2_mem : v₂ ∈ coordinateOrthogonal (coordinateHyperplane v₁) := fun w hw => by
            change w ⬝ᵥ v₂ = 0; rw [dotProduct_comm]; exact hle hw
          rwa [horth_eq v₁ hv₁] at hv2_mem)
        obtain ⟨w₁, hw₁2, hw₁1⟩ := IsConcreteLE.not_le_iff_exists.mp hnot1
        obtain ⟨w₂, hw₂1, hw₂2⟩ := IsConcreteLE.not_le_iff_exists.mp hnot2
        refine ⟨w₁ + w₂, ?_, ?_⟩
        · change v₂ ⬝ᵥ w₁ = 0 at hw₁2; change v₁ ⬝ᵥ w₁ ≠ 0 at hw₁1; change v₁ ⬝ᵥ w₂ = 0 at hw₂1
          rw [add_dotProduct, dotProduct_comm w₁ v₁, dotProduct_comm w₂ v₁, hw₂1, add_zero]; exact hw₁1
        · change v₂ ⬝ᵥ w₁ = 0 at hw₁2; change v₂ ⬝ᵥ w₂ ≠ 0 at hw₂2
          rw [add_dotProduct, dotProduct_comm w₁ v₂, dotProduct_comm w₂ v₂, hw₁2, zero_add]; exact hw₂2
    obtain ⟨w, hw1, hw2⟩ := hex_w; apply hdep w
    have h1w : w ᵥ* H₁ = (w ⬝ᵥ v₁) • u₁ := by rw [hH1]; ext j; simp [Matrix.vecMul, vecMulVec, dotProduct, Finset.sum_mul, mul_assoc]
    have h2w : w ᵥ* H₂ = (w ⬝ᵥ v₂) • u₂ := by rw [hH2]; ext j; simp [Matrix.vecMul, vecMulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [h1w, h2w, linearIndependent_fin2]; refine ⟨smul_ne_zero hw2 hu₂, fun c hc => ?_⟩
    dsimp at hc
    exact hw1 (neg_eq_zero.mp ((LinearIndependent.pair_iff.mp huli (-(w ⬝ᵥ v₁)) (c * (w ⬝ᵥ v₂)) (by
      rw [← smul_smul, neg_smul, hc, neg_add_cancel])).1))
  have hu2_sp : u₂ ∈ Submodule.span K {u₁} := by
    by_contra hn; apply hu_dep; rw [linearIndependent_fin2]
    refine ⟨fun h => by dsimp at h; exact hn (h ▸ Submodule.zero_mem _), fun c hc => ?_⟩
    dsimp at hc
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at hc; exact hu₁ hc.symm
    · exact hn (Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu2_sp
  exact ⟨u₁, v₁, c • v₂, hu₁, hH1, by rw [hH2, ← hc]; ext i j; simp [vecMulVec, mul_assoc, mul_left_comm]⟩

lemma plane_twoByThree_dim_four_or_five_false_w62 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (L_F : Matrix (Fin 3) (Fin 2) K) (R_F : Matrix (Fin 2) (Fin 3) K)
    (T_bar : Submodule K (Matrix (Fin 2) (Fin 3) K))
    (hG_le : G.ncard ≤ 6 + finrank K T_bar)
    (hdim : finrank K T_bar = 5 ∨ finrank K T_bar = 4) (hge10 : 10 ≤ G.ncard)
    (hform : ∀ C_bar ∈ T_bar, ∀ (B : Matrix (Fin 3) (Fin 3) K) (A_bar : Matrix (Fin 3) (Fin 2) K),
      trace (C_bar * B * A_bar) = ∑ i : G,
        (trace ((R_F * alg.U i.1) * A_bar) * trace (alg.V i.1 * B)) * trace ((alg.W i.1 * L_F) * C_bar)) :
    False := by
  classical
  let pairH : Matrix (Fin 3) (Fin 2) K →ₗ[K] (T_bar →ₗ[K] K) := {
    toFun := fun H => { toFun := fun C => trace (H * C.1), map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add], map_smul' := fun _ _ => by simp }
    map_add' := fun _ _ => by ext C; simp [Matrix.add_mul, trace_add]
    map_smul' := fun _ _ => by ext C; simp }
  rcases hdim with h5 | h4
  · have hker_pos : 0 < finrank K pairH.ker := by
      have hd := pairH.finrank_range_add_finrank_ker
      have hr : finrank K pairH.range ≤ finrank K (Module.Dual K ↥T_bar) := Submodule.finrank_le _
      rw [Subspace.dual_finrank_eq, h5] at hr
      rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at hd
      omega
    obtain ⟨H, hHker, hHne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show pairH.ker ≠ ⊥ from fun hz => by rw [hz, finrank_bot] at hker_pos; omega)
    let annH : Submodule K (Matrix (Fin 2) (Fin 3) K) := {
      carrier := {C | trace (H * C) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by change trace (H * (a + b)) = 0; rw [Matrix.mul_add, trace_add, ha, hb, add_zero]
      smul_mem' := fun r {a} ha => by change trace (H * (r • a)) = 0; rw [Matrix.mul_smul, trace_smul, ha, smul_zero] }
    have hann_dim : finrank K annH = 5 := by
      let fH : Matrix (Fin 2) (Fin 3) K →ₗ[K] K := {
        toFun := fun C => trace (H * C)
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp }
      obtain ⟨p, q, hpq⟩ : ∃ p q, H p q ≠ 0 := by by_contra! hz; exact hHne (Matrix.ext hz)
      have hsurj : Function.Surjective fH := fun c => ⟨(c * (H p q)⁻¹) • Matrix.single q p (1 : K), by
        change trace (H * ((c * (H p q)⁻¹) • Matrix.single q p (1 : K))) = c
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.trace_mul_single, MulOpposite.op_one, one_smul, mul_assoc, inv_mul_cancel₀ hpq, mul_one]⟩
      have hd := fH.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self, Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at hd
      change 1 + finrank K annH = 2 * 3 * 1 at hd; omega
    have hT_eq_ann : T_bar = annH := Submodule.eq_of_le_of_finrank_eq
      (fun C hC => by change trace (H * C) = 0; exact congrArg (fun f : ↥T_bar →ₗ[K] K => f ⟨C, hC⟩) (LinearMap.mem_ker.mp hHker))
      (by omega)
    obtain ⟨R, L, hnorm⟩ := three_by_two_matrix_rank_normal_form_w62 H hHne
    let Rm : Matrix (Fin 3) (Fin 3) K := ↑R
    let Rmi : Matrix (Fin 3) (Fin 3) K := ↑(R⁻¹)
    let Lm : Matrix (Fin 2) (Fin 2) K := ↑L
    let Lmi : Matrix (Fin 2) (Fin 2) K := ↑(L⁻¹)
    have hRRi : Rm * Rmi = 1 := Units.mul_inv R
    have hLLi : Lm * Lmi = 1 := Units.mul_inv L
    have hLiL : Lmi * Lm = 1 := Units.inv_mul L
    have hform_norm : ∀ C' : Matrix (Fin 2) (Fin 3) K,
        trace ((Rm * H * Lm) * C') = 0 →
        ∀ (B : Matrix (Fin 3) (Fin 3) K) (A_bar : Matrix (Fin 3) (Fin 2) K),
          trace (C' * B * A_bar) = ∑ i : G,
            (trace ((Lmi * R_F * alg.U i.1) * A_bar) * trace ((alg.V i.1 * Rmi) * B)) *
              trace ((Rm * alg.W i.1 * L_F * Lm) * C') := by
      intro C' hC' B A_bar
      have htrT : Lm * C' * Rm ∈ T_bar := by
        rw [hT_eq_ann]; change trace (H * (Lm * C' * Rm)) = 0
        calc trace (H * (Lm * C' * Rm)) = trace ((H * Lm * C') * Rm) := by simp only [Matrix.mul_assoc]
          _ = trace (Rm * (H * Lm * C')) := trace_mul_comm _ _
          _ = trace ((Rm * H * Lm) * C') := by simp only [Matrix.mul_assoc]
          _ = 0 := hC'
      have ht := hform (Lm * C' * Rm) htrT (Rmi * B) (A_bar * Lmi)
      have htrL : trace ((Lm * C' * Rm) * (Rmi * B) * (A_bar * Lmi)) = trace (C' * B * A_bar) := by
        calc trace ((Lm * C' * Rm) * (Rmi * B) * (A_bar * Lmi))
            = trace (Lm * ((C' * (Rm * Rmi) * B * A_bar) * Lmi)) := by simp only [Matrix.mul_assoc]
          _ = trace (((C' * B * A_bar) * Lmi) * Lm) := by rw [hRRi, Matrix.mul_one, trace_mul_comm]
          _ = trace (C' * B * A_bar) := by rw [Matrix.mul_assoc, hLiL, Matrix.mul_one]
      rw [htrL] at ht; rw [ht]; refine Finset.sum_congr rfl (fun i _ => ?_)
      have hU : trace ((R_F * alg.U i.1) * (A_bar * Lmi)) = trace ((Lmi * R_F * alg.U i.1) * A_bar) := by
        calc trace ((R_F * alg.U i.1) * (A_bar * Lmi))
            = trace (((R_F * alg.U i.1) * A_bar) * Lmi) := by simp only [Matrix.mul_assoc]
          _ = trace (Lmi * ((R_F * alg.U i.1) * A_bar)) := trace_mul_comm _ _
          _ = trace ((Lmi * R_F * alg.U i.1) * A_bar) := by simp only [Matrix.mul_assoc]
      have hW : trace ((alg.W i.1 * L_F) * (Lm * C' * Rm)) = trace ((Rm * alg.W i.1 * L_F * Lm) * C') := by
        calc trace ((alg.W i.1 * L_F) * (Lm * C' * Rm)) = trace (((alg.W i.1 * L_F * Lm) * C') * Rm) := by simp only [Matrix.mul_assoc]
          _ = trace (Rm * ((alg.W i.1 * L_F * Lm) * C')) := trace_mul_comm _ _
          _ = trace ((Rm * alg.W i.1 * L_F * Lm) * C') := by simp only [Matrix.mul_assoc]
      rw [hU, ← Matrix.mul_assoc (alg.V i.1) Rmi B, hW]
    rcases hnorm with hnorm1 | hnorm2
    · let B_pair : (Matrix (Fin 2) (Fin 3) K × (Fin 3 → K)) →ₗ[K] Matrix (Fin 3) (Fin 3) K := {
        toFun := fun p => Matrix.of (fun r c => if r = 0 then p.2 c else p.1 ⟨r.1 - 1, by omega⟩ c)
        map_add' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp }
      let a_sub : G → (Matrix (Fin 2) (Fin 3) K × (Fin 3 → K)) →ₗ[K] K := fun i => {
        toFun := fun p => trace ((alg.V i.1 * Rmi) * B_pair p)
        map_add' := fun _ _ => by simp [map_add, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp [trace_smul] }
      obtain ⟨G_kill, L_sub, hGk_card, hGk_kill⟩ := MMRank.exists_linear_substitution a_sub (fun b₀ hb₀ => by
        ext c; have htr0 : trace ((Matrix.single 1 0 (1 : K) : Matrix (Fin 2) (Fin 3) K) * B_pair (0, b₀) * Matrix.single c 1 (1 : K)) = b₀ c := by
          simp [Matrix.trace, B_pair]
        rw [← htr0, hform_norm (Matrix.single 1 0 (1 : K)) (by rw [hnorm1]; simp) (B_pair (0, b₀)) (Matrix.single c 1 (1 : K))]
        exact Finset.sum_eq_zero (fun i _ => by rw [show trace ((alg.V i.1 * Rmi) * B_pair (0, b₀)) = 0 from hb₀ i, mul_zero, zero_mul]))
      let G' := (G_killᶜ : Set G)
      have hG'_card : Fintype.card G' = G.ncard - 3 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hGk_card
        rw [compl_ncard_sub_three_w62 hGk_card, Set.fintypeCard_eq_ncard]
      let E_col : Matrix (Fin 2) (Fin 3) K := Matrix.of (fun i j => if j.1 = i.1 + 1 then 1 else 0)
      choose U' hU' using fun i : G' => trace_repr_w62 {
        toFun := fun A_bar : Matrix (Fin 3) (Fin 2) K => trace ((Lmi * R_F * alg.U i.1.1) * A_bar)
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp }
      choose V' hV' using fun i : G' => trace_repr_w62 {
        toFun := fun b_rest : Matrix (Fin 2) (Fin 3) K => a_sub i.1 (b_rest, L_sub b_rest)
        map_add' := fun x y => by
          have hp : (x + y, L_sub (x + y)) = (x, L_sub x) + (y, L_sub y) := by rw [map_add]; rfl
          rw [hp, map_add]
        map_smul' := fun r x => by
          have hp : (r • x, L_sub (r • x)) = r • (x, L_sub x) := by rw [map_smul]; rfl
          rw [hp, map_smul]; rfl }
      choose W' hW' using fun i : G' => trace_repr_w62 {
        toFun := fun C22 : Matrix (Fin 2) (Fin 2) K => trace ((Rm * alg.W i.1.1 * L_F * Lm) * (C22 * E_col))
        map_add' := fun _ _ => by simp [Matrix.add_mul, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp [Matrix.smul_mul] }
      let alg232 : ExactAlgorithm K (Fin 2) (Fin 3) (Fin 2) G' := {
        U := U', V := V', W := W'
        exact_formula := (Coefficients.isExact_iff_traceIdentity _).mpr (fun A_bar B₀ C22 => by
          have hC0 : trace ((Rm * H * Lm) * (C22 * E_col)) = 0 := by
            change trace (((↑R : Matrix (Fin 3) (Fin 3) K) * H * (↑L : Matrix (Fin 2) (Fin 2) K)) * (C22 * E_col)) = 0
            rw [hnorm1]; simp [Matrix.trace, Matrix.mul_apply, E_col, Matrix.single_apply]
          have hEB : E_col * B_pair (B₀, L_sub B₀) = B₀ := by ext i c; fin_cases i <;> simp [E_col, B_pair, Matrix.mul_apply, Fin.sum_univ_three]
          have htr := hform_norm (C22 * E_col) hC0 (B_pair (B₀, L_sub B₀)) A_bar
          rw [Matrix.mul_assoc C22, hEB] at htr; rw [htr]; apply Finset.sum_congr_set G' _ _
          · intro i hx
            have hu := hU' ⟨i, hx⟩ A_bar; have hv := hV' ⟨i, hx⟩ B₀; have hw := hW' ⟨i, hx⟩ C22
            dsimp only [LinearMap.coe_mk] at hu hv hw
            rw [← hu, ← hv, ← hw]; rfl
          · intro i hi
            have hk : trace ((alg.V i * Rmi) * B_pair (B₀, L_sub B₀)) = 0 := hGk_kill i (Set.notMem_compl_iff.mp hi) B₀
            rw [hk, mul_zero, zero_mul]) }
      have hb := alg232.rotate.rotate.length_bound_two_by_two (by decide) (by decide)
      simp only [Fintype.card_fin, hG'_card] at hb; omega
    · let B_pair2 : (Matrix (Fin 2) (Fin 3) K × (Fin 3 → K)) →ₗ[K] Matrix (Fin 3) (Fin 3) K := {
        toFun := fun p => Matrix.of (fun r c => if hr : r.1 < 2 then p.1 ⟨r.1, hr⟩ c else p.2 c)
        map_add' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp }
      let a_sub : G → (Matrix (Fin 2) (Fin 3) K × (Fin 3 → K)) →ₗ[K] K := fun i => {
        toFun := fun p => trace ((alg.V i.1 * Rmi) * B_pair2 p)
        map_add' := fun _ _ => by simp [map_add, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp [trace_smul] }
      obtain ⟨G_kill, L_sub, hGk_card, hGk_kill⟩ := MMRank.exists_linear_substitution a_sub (fun b₂ hb₂ => by
        ext c; have htr0 : trace ((Matrix.single 0 2 (1 : K) : Matrix (Fin 2) (Fin 3) K) * B_pair2 (0, b₂) * Matrix.single c 0 (1 : K)) = b₂ c := by
          simp [Matrix.trace, B_pair2]
        rw [← htr0, hform_norm (Matrix.single 0 2 (1 : K)) (by rw [hnorm2]; simp [Matrix.trace_mul_single]) (B_pair2 (0, b₂)) (Matrix.single c 0 (1 : K))]
        exact Finset.sum_eq_zero (fun i _ => by rw [show trace ((alg.V i.1 * Rmi) * B_pair2 (0, b₂)) = 0 from hb₂ i, mul_zero, zero_mul]))
      let G' := (G_killᶜ : Set G)
      have hG'_card : Fintype.card G' = G.ncard - 3 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hGk_card
        rw [compl_ncard_sub_three_w62 hGk_card, Set.fintypeCard_eq_ncard]
      let E_inc : Matrix (Fin 2) (Fin 3) K := Matrix.of (fun i j => if i.1 = j.1 then 1 else 0)
      let t3 : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![Matrix.single 0 0 1 - Matrix.single 1 1 1, Matrix.single 1 0 1, Matrix.single 0 1 1]
      let M_of : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] Matrix (Fin 2) (Fin 3) K := {
        toFun := fun p => Matrix.of (fun r c => if r = 0 then p.1 c else p.2 c)
        map_add' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp }
      let a_in : G' → ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] K := fun i =>
        (a_sub i.1).comp (LinearMap.prod M_of (L_sub.comp M_of))
      let b_in : G' → ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] K := fun i => {
        toFun := fun q => trace ((Lmi * R_F * alg.U i.1.1) * pairCols q)
        map_add' := fun _ _ => by simp only [LinearMap.map_add, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp only [LinearMap.map_smul, Matrix.mul_smul, trace_smul]; rfl }
      have hb_lower := MMRank.partial_twoByTwo_nonsingular_lower a_in b_in
        (fun i k => trace ((Rm * alg.W i.1.1 * L_F * Lm) * (t3 k * E_inc))) (fun x y u v => by
        funext k; let B₀ : Matrix (Fin 2) (Fin 3) K := M_of (x, y)
        have hEB : E_inc * B_pair2 (B₀, L_sub B₀) = pairRows (x, y) := by
          ext r c; fin_cases r <;> simp [E_inc, B_pair2, B₀, M_of, Matrix.mul_apply, Fin.sum_univ_three]
        have hC0 : trace ((Rm * H * Lm) * (t3 k * E_inc)) = 0 := by
          change trace (((↑R : Matrix (Fin 3) (Fin 3) K) * H * (↑L : Matrix (Fin 2) (Fin 2) K)) * (t3 k * E_inc)) = 0
          rw [hnorm2]; fin_cases k <;> simp [t3, E_inc, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.single_apply]
        have htr := hform_norm (t3 k * E_inc) hC0 (B_pair2 (B₀, L_sub B₀)) (pairCols (u, v))
        rw [Matrix.mul_assoc (t3 k) E_inc, hEB, Matrix.mul_assoc (t3 k), pairRows_mul_pairCols] at htr
        have hlhs : trace (t3 k * !![x ⬝ᵥ u, x ⬝ᵥ v; y ⬝ᵥ u, y ⬝ᵥ v]) = ![x ⬝ᵥ u - y ⬝ᵥ v, x ⬝ᵥ v, y ⬝ᵥ u] k := by
          fin_cases k <;> simp [t3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, sub_eq_add_neg]
        rw [← hlhs, htr, Finset.sum_apply]; apply Finset.sum_congr_set G' _ _
        · intro i hx
          rw [show (a_in ⟨i, hx⟩) (x, y) = trace ((alg.V i * Rmi) * B_pair2 (B₀, L_sub B₀)) from rfl,
            show (b_in ⟨i, hx⟩) (u, v) = trace ((Lmi * R_F * alg.U i) * pairCols (u, v)) from rfl]
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        · intro i hi
          have hk : trace ((alg.V i * Rmi) * B_pair2 (B₀, L_sub B₀)) = 0 := hGk_kill i (Set.notMem_compl_iff.mp hi) B₀
          rw [hk, mul_zero, zero_mul])
      simp only [Fintype.card_fin, hG'_card] at hb_lower; omega
  · by_cases hex_surj : ∃ M : Matrix (Fin 3) (Fin 2) K, Function.Surjective (fun C : T_bar => C.1 * M)
    · obtain ⟨M, hM⟩ := hex_surj
      let fM : T_bar →ₗ[K] Matrix (Fin 2) (Fin 2) K := {
        toFun := fun C => C.1 * M
        map_add' := fun _ _ => by simp [Matrix.add_mul]
        map_smul' := fun _ _ => by simp }
      have hdim_eq : finrank K T_bar = finrank K (Matrix (Fin 2) (Fin 2) K) := by
        rw [h4, Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one]
      let eM := LinearEquiv.ofBijective fM ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hM, hM⟩
      choose W' hW' using fun i : G => trace_repr_w62 (({
        toFun := fun C : Matrix (Fin 2) (Fin 3) K => trace ((alg.W i.1 * L_F) * C)
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp } : Matrix (Fin 2) (Fin 3) K →ₗ[K] K).comp (T_bar.subtype.comp eM.symm.toLinearMap))
      choose U' hU' using fun i : G => trace_repr_w62 {
        toFun := fun A_bar : Matrix (Fin 3) (Fin 2) K => trace ((R_F * alg.U i.1) * A_bar)
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp }
      choose V' hV' using fun i : G => trace_repr_w62 {
        toFun := fun B₀ : Matrix (Fin 2) (Fin 3) K => trace (alg.V i.1 * (M * B₀))
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp }
      let alg232 : ExactAlgorithm K (Fin 2) (Fin 3) (Fin 2) G := {
        U := U', V := V', W := W'
        exact_formula := (Coefficients.isExact_iff_traceIdentity _).mpr (fun A_bar B₀ C22 => by
          have htr := hform (eM.symm C22).1 (eM.symm C22).2 (M * B₀) A_bar
          rw [← Matrix.mul_assoc (eM.symm C22).1 M B₀, show (eM.symm C22).1 * M = C22 from eM.apply_symm_apply C22] at htr
          rw [htr]; refine Finset.sum_congr rfl (fun i _ => ?_); rw [← hU' i A_bar, ← hV' i B₀, ← hW' i C22]; simp) }
      have hb := alg232.rotate.rotate.length_bound_two_by_two (by decide) (by decide)
      simp only [Fintype.card_fin, Set.fintypeCard_eq_ncard] at hb; omega
    · have hker_ge2 : 2 ≤ finrank K pairH.ker := by
        have hd := pairH.finrank_range_add_finrank_ker
        have hr : finrank K pairH.range ≤ finrank K (Module.Dual K ↥T_bar) := Submodule.finrank_le _
        rw [Subspace.dual_finrank_eq, h4] at hr
        rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at hd
        omega
      obtain ⟨Hvec, hHli⟩ := exists_linearIndependent_of_le_finrank hker_ge2
      let H₁ := (Hvec 0).1; let H₂ := (Hvec 1).1
      have hH_li : LinearIndependent K ![H₁, H₂] := by
        have heq : (![H₁, H₂] : Fin 2 → Matrix (Fin 3) (Fin 2) K) = fun k => (Hvec k).1 := by
          ext k i j; fin_cases k <;> rfl
        rw [heq]; exact hHli.map' pairH.ker.subtype (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
      have hT_ann : ∀ C ∈ T_bar, trace (H₁ * C) = 0 ∧ trace (H₂ * C) = 0 := fun C hC =>
        ⟨congrArg (fun f : ↥T_bar →ₗ[K] K => f ⟨C, hC⟩) (LinearMap.mem_ker.mp (Hvec 0).2),
         congrArg (fun f : ↥T_bar →ₗ[K] K => f ⟨C, hC⟩) (LinearMap.mem_ker.mp (Hvec 1).2)⟩
      let eval2 : Matrix (Fin 2) (Fin 3) K →ₗ[K] (Fin 2 → K) := {
        toFun := fun C => ![trace (H₁ * C), trace (H₂ * C)]
        map_add' := fun _ _ => by ext k; fin_cases k <;> simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by ext k; fin_cases k <;> simp }
      have heval2_surj : Function.Surjective eval2 := by
        rw [← LinearMap.range_eq_top]; by_contra hnt
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnt)
        rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
        have horth_pos : 0 < finrank K (coordinateOrthogonal eval2.range) := by rw [finrank_coordinateOrthogonal, Fintype.card_fin]; omega
        obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show coordinateOrthogonal eval2.range ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horth_pos; omega)
        have hcomb : α 0 • H₁ + α 1 • H₂ = 0 := Matrix.ext fun p q => by
          have hdot := hα_mem (eval2 (Matrix.single q p (1 : K))) ⟨Matrix.single q p (1 : K), rfl⟩
          change (eval2 (Matrix.single q p (1 : K))) ⬝ᵥ α = 0 at hdot
          simpa [eval2, dotProduct, Fin.sum_univ_two, Matrix.trace_mul_single, MulOpposite.op_one, mul_comm] using hdot
        exact hα_ne (funext fun k => by have := LinearIndependent.pair_iff.mp hH_li (α 0) (α 1) hcomb; fin_cases k <;> simp [this.1, this.2])
      have hT_eq_ann2 : T_bar = eval2.ker := by
        have hle : T_bar ≤ eval2.ker := fun C hC => by ext k; fin_cases k <;> [exact (hT_ann C hC).1; exact (hT_ann C hC).2]
        have hd := eval2.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr heval2_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
          Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at hd
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      have hdep : ∀ w : Fin 3 → K, ¬ LinearIndependent K ![w ᵥ* H₁, w ᵥ* H₂] := fun w hli_w => by
        have hw_ne : w ≠ 0 := fun hz => by simpa [hz] using hli_w.ne_zero 0
        have hw_dim : finrank K (coordinateHyperplane w) = 2 := by have hh := finrank_coordinateHyperplane_add_one w hw_ne; rw [Fintype.card_fin] at hh; omega
        let bW := Module.finBasisOfFinrankEq K (coordinateHyperplane w) hw_dim
        let M : Matrix (Fin 3) (Fin 2) K := Matrix.of (fun r c => (bW c).1 r)
        let fM : T_bar →ₗ[K] Matrix (Fin 2) (Fin 2) K := {
          toFun := fun C => C.1 * M
          map_add' := fun _ _ => by simp [Matrix.add_mul]
          map_smul' := fun _ _ => by simp }
        have hnot_inj : ¬ Function.Injective fM := fun hi => hex_surj ⟨M, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [h4, Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one])).mp hi)⟩
        obtain ⟨⟨C₀, hC₀_T⟩, hC₀_ker, hC₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show fM.ker ≠ ⊥ from fun hb => hnot_inj (LinearMap.ker_eq_bot.mp hb))
        have hC₀_row : ∀ p : Fin 2, C₀ p ∈ coordinateOrthogonal (coordinateHyperplane w) := fun p v hv => by
          have hCM : C₀ * M = 0 := LinearMap.mem_ker.mp hC₀_ker
          have hv_eq : v = ∑ j : Fin 2, bW.repr ⟨v, hv⟩ j • (bW j).1 := (congrArg Subtype.val (bW.sum_repr ⟨v, hv⟩)).symm
          change v ⬝ᵥ C₀ p = 0; rw [hv_eq, sum_dotProduct]; apply Finset.sum_eq_zero; intro j _
          have hj := congrFun (congrFun hCM p) j; simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.zero_apply] at hj
          rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, show C₀ p ⬝ᵥ (bW j).1 = 0 from hj, mul_zero]
        have horth_w : coordinateOrthogonal (coordinateHyperplane w) = Submodule.span K {w} := (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (by intro u hu; rw [Set.mem_singleton_iff] at hu; rw [hu]; intro v hv; change v ⬝ᵥ w = 0; rw [dotProduct_comm]; exact hv))
          (by rw [finrank_span_singleton hw_ne, finrank_coordinateOrthogonal, hw_dim, Fintype.card_fin])).symm
        choose f hf using fun p : Fin 2 => Submodule.mem_span_singleton.mp (horth_w ▸ hC₀_row p)
        have hf_ne : f ≠ 0 := fun hz => hC₀_ne (Subtype.ext (Matrix.ext fun p r => by
          change C₀ p r = 0; rw [← congrFun (hf p) r, congrFun hz p, Pi.zero_apply, zero_smul, Pi.zero_apply]))
        have htr_eq : ∀ H : Matrix (Fin 3) (Fin 2) K, trace (H * vecMulVec f w) = (w ᵥ* H) ⬝ᵥ f := fun H => by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct, Matrix.vecMul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun p _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun q _ => by ring))
        obtain ⟨h1, h2⟩ := hT_ann C₀ hC₀_T
        rw [show C₀ = vecMulVec f w from Matrix.ext fun p r => (congrFun (hf p) r).symm] at h1 h2
        rw [htr_eq] at h1; rw [htr_eq] at h2
        have h2d : Submodule.span K ({w ᵥ* H₁, w ᵥ* H₂} : Set (Fin 2 → K)) ≤ coordinateHyperplane f := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl) <;>
            [exact (by change f ⬝ᵥ (w ᵥ* H₁) = 0; rw [dotProduct_comm]; exact h1);
             exact (by change f ⬝ᵥ (w ᵥ* H₂) = 0; rw [dotProduct_comm]; exact h2)]
        have hdim2 := Submodule.finrank_mono h2d
        have hr : Set.range (![w ᵥ* H₁, w ᵥ* H₂] : Fin 2 → Fin 2 → K) = {w ᵥ* H₁, w ᵥ* H₂} := by ext v; simp [or_comm]
        rw [← hr, finrank_span_eq_card hli_w, Fintype.card_fin] at hdim2
        have hf_dim := finrank_coordinateHyperplane_add_one f hf_ne; rw [Fintype.card_fin] at hf_dim; omega
      obtain ⟨u₀, v₁, v₂, hu₀, hH1_eq, hH2_eq⟩ := two_by_three_dependent_cols_common_image_w62 H₁ H₂ hH_li hdep
      have hf0_dim : finrank K (coordinateHyperplane u₀) = 1 := by have hh := finrank_coordinateHyperplane_add_one u₀ hu₀; rw [Fintype.card_fin] at hh; omega
      obtain ⟨f₀, hf₀_mem, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show coordinateHyperplane u₀ ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hf0_dim; omega)
      obtain ⟨f₁, hf₁_dot⟩ := exists_dotProduct_eq_one u₀ hu₀
      have hf0_dot : f₀ ⬝ᵥ u₀ = 0 := by rw [dotProduct_comm]; exact hf₀_mem
      have hfz_mem : ∀ z : Fin 3 → K, vecMulVec f₀ z ∈ T_bar := fun z => by
        rw [hT_eq_ann2]; ext k
        have htr : ∀ v : Fin 3 → K, trace (vecMulVec v u₀ * vecMulVec f₀ z) = 0 := fun v => by
          have : trace (vecMulVec v u₀ * vecMulVec f₀ z) = (f₀ ⬝ᵥ u₀) * (v ⬝ᵥ z) := by
            simp [Matrix.trace, Matrix.mul_apply, vecMulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]; ring
          rw [this, hf0_dot, zero_mul]
        fin_cases k
        · change trace (H₁ * vecMulVec f₀ z) = 0; rw [hH1_eq]; exact htr v₁
        · change trace (H₂ * vecMulVec f₀ z) = 0; rw [hH2_eq]; exact htr v₂
      let span0 : Submodule K (Matrix (Fin 2) (Fin 3) K) := Submodule.span K (Set.range (fun z : Fin 3 → K => vecMulVec f₀ z))
      have hspan0_dim : finrank K span0 ≤ 3 := by
        let g : (Fin 3 → K) →ₗ[K] Matrix (Fin 2) (Fin 3) K := {
          toFun := fun z => vecMulVec f₀ z, map_add' := fun _ _ => by ext p q; simp [vecMulVec, mul_add], map_smul' := fun _ _ => by ext p q; simp [vecMulVec, mul_left_comm] }
        have hr : span0 ≤ g.range := Submodule.span_le.mpr (by rintro _ ⟨z, rfl⟩; exact ⟨z, rfl⟩)
        exact (Submodule.finrank_mono hr).trans (by have := g.finrank_range_le; rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this; exact this)
      have hnot_le : ¬ T_bar ≤ span0 := fun hle => by have := Submodule.finrank_mono hle; omega
      obtain ⟨C₁, hC₁_T, hC₁_not⟩ : ∃ C₁ ∈ T_bar, C₁ ∉ span0 := by
        by_contra! hall; exact hnot_le hall
      have hli_f : LinearIndependent K ![f₀, f₁] := by
        have hf₁_ne : f₁ ≠ 0 := fun hz => (one_ne_zero : (1 : K) ≠ 0) (by simp [hz] at hf₁_dot)
        rw [linearIndependent_fin2]; refine ⟨hf₁_ne, fun c hc => ?_⟩
        dsimp at hc
        have h0 := congrArg (fun v => v ⬝ᵥ u₀) hc
        rw [smul_dotProduct, smul_eq_mul, hf₁_dot, mul_one, hf0_dot] at h0
        exact hf₀_ne (by rw [← hc, h0, zero_smul])
      let M2 : Matrix (Fin 2) (Fin 2) K := Matrix.of (fun r c => ![f₀, f₁] c r)
      have hdet2 : M2.det ≠ 0 := fun hdz => by
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdz
        have h01 := LinearIndependent.pair_iff.mp hli_f (v 0) (v 1) (by
          ext r; simpa [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hv0 r)
        exact hv_ne (funext fun k => by fin_cases k <;> [exact h01.1; exact h01.2])
      let L2 : Matrix (Fin 2) (Fin 2) K := M2⁻¹
      have hL2M2 : L2 * M2 = 1 := Matrix.nonsing_inv_mul M2 (isUnit_iff_ne_zero.mpr hdet2)
      have hM2L2 : M2 * L2 = 1 := Matrix.mul_nonsing_inv M2 (isUnit_iff_ne_zero.mpr hdet2)
      let z_a : Fin 3 → K := fun j => (L2 * C₁) 0 j; let z₀ : Fin 3 → K := fun j => (L2 * C₁) 1 j
      have hC₁_decomp : C₁ = vecMulVec f₀ z_a + vecMulVec f₁ z₀ := by
        have h1 : M2 * (L2 * C₁) = C₁ := by rw [← Matrix.mul_assoc, hM2L2, Matrix.one_mul]
        rw [← h1]; ext p j; simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, z_a, z₀, M2]
      have hz₀_ne : z₀ ≠ 0 := fun hz => by
        have hz0 : vecMulVec f₁ (0 : Fin 3 → K) = 0 := by ext p q; simp [vecMulVec]
        apply hC₁_not; rw [hC₁_decomp, hz, hz0, add_zero]; exact Submodule.subset_span ⟨z_a, rfl⟩
      have hfz₀_mem : vecMulVec f₁ z₀ ∈ T_bar := by
        have := T_bar.sub_mem hC₁_T (hfz_mem z_a); rwa [hC₁_decomp, add_sub_cancel_left] at this
      let A_pair : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] Matrix (Fin 3) (Fin 2) K := {
        toFun := fun p => vecMulVec p.1 (fun k => L2 0 k) + vecMulVec p.2 (fun k => L2 1 k)
        map_add' := fun _ _ => by ext r c; simp [vecMulVec]; ring
        map_smul' := fun _ _ => by ext r c; simp [vecMulVec]; ring }
      have hAp_mul : ∀ p : (Fin 3 → K) × (Fin 3 → K), A_pair p *ᵥ f₀ = p.1 ∧ A_pair p *ᵥ f₁ = p.2 := fun p => by
        constructor <;> ext r
        · have h0 : (A_pair p *ᵥ f₀) r = p.1 r * (L2 * M2) 0 0 + p.2 r * (L2 * M2) 1 0 := by
            simp [A_pair, Matrix.mulVec, vecMulVec, dotProduct, Matrix.mul_apply, M2, Fin.sum_univ_two]; ring
          rw [h0, hL2M2]; simp
        · have h0 : (A_pair p *ᵥ f₁) r = p.1 r * (L2 * M2) 0 1 + p.2 r * (L2 * M2) 1 1 := by
            simp [A_pair, Matrix.mulVec, vecMulVec, dotProduct, Matrix.mul_apply, M2, Fin.sum_univ_two]; ring
          rw [h0, hL2M2]; simp
      let a_sub : G → ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] K := fun i => {
        toFun := fun p => trace ((R_F * alg.U i.1) * A_pair p)
        map_add' := fun _ _ => by simp [map_add, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp [map_smul, Matrix.mul_smul, trace_smul] }
      have htr_vec : ∀ (f : Fin 2 → K) (z : Fin 3 → K) (B : Matrix (Fin 3) (Fin 3) K) (A_bar : Matrix (Fin 3) (Fin 2) K),
          trace (vecMulVec f z * B * A_bar) = z ⬝ᵥ (B *ᵥ (A_bar *ᵥ f)) := fun f z B A_bar => by
        simp [Matrix.trace, Matrix.mul_apply, vecMulVec, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three]; ring
      obtain ⟨G_kill, L_sub, hGk_card, hGk_kill⟩ := MMRank.exists_linear_substitution a_sub (fun a₁ ha₁ => by
        obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hz₀_ne; ext c
        have htr := hform (vecMulVec f₁ z₀) hfz₀_mem (Matrix.single r₀ c (1 : K)) (A_pair (0, a₁))
        rw [htr_vec, (hAp_mul (0, a₁)).2] at htr
        have hlhs : z₀ ⬝ᵥ (Matrix.single r₀ c (1 : K) *ᵥ a₁) = z₀ r₀ * a₁ c := by
          rw [dotProduct]; simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
          rw [Finset.sum_eq_single r₀]
          · simp
          · intro r _ hr; simp [hr.symm]
          · intro h; exact False.elim (h (Finset.mem_univ r₀))
        rw [hlhs] at htr
        have hzr : z₀ r₀ * a₁ c = 0 := htr.trans (Finset.sum_eq_zero (fun i _ => by
          rw [show trace ((R_F * alg.U i.1) * A_pair (0, a₁)) = 0 from ha₁ i, zero_mul, zero_mul]))
        exact (mul_eq_zero.mp hzr).resolve_left hr₀)
      let G' := (G_killᶜ : Set G)
      have hG'_card : Fintype.card G' = G.ncard - 3 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hGk_card
        rw [compl_ncard_sub_three_w62 hGk_card, Set.fintypeCard_eq_ncard]
      let phiB : Matrix (Fin 3) (Fin 3) K →ₗ[K] (G' → K) := {
        toFun := fun B i => trace (alg.V i.1.1 * B), map_add' := fun _ _ => by ext i; simp [Matrix.mul_add, trace_add], map_smul' := fun _ _ => by ext i; simp }
      have hphiB_inj : Function.Injective phiB := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro B hBker; ext r c
        have htr := hform (vecMulVec f₀ (Pi.single r 1)) (hfz_mem (Pi.single r 1)) B (A_pair (Pi.single c 1, L_sub (Pi.single c 1)))
        rw [htr_vec, (hAp_mul _).1] at htr
        have hlhs : (Pi.single r (1 : K)) ⬝ᵥ (B *ᵥ Pi.single c 1) = B r c := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [hlhs] at htr; rw [htr]; apply Finset.sum_eq_zero; intro i _
        by_cases hi : i ∈ G_kill
        · rw [show trace ((R_F * alg.U i.1) * A_pair (Pi.single c 1, L_sub (Pi.single c 1))) = 0 from hGk_kill i hi (Pi.single c 1),
            zero_mul, zero_mul]
        · have hb := congrFun (LinearMap.mem_ker.mp hBker) ⟨i, hi⟩; change trace (alg.V i.1 * B) = 0 at hb; rw [hb, mul_zero, zero_mul]
      have hdim9 := LinearMap.finrank_le_finrank_of_injective hphiB_inj
      rw [Module.finrank_matrix, finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_one, hG'_card] at hdim9
      omega

end MatrixAuxW62

end MMRank.ExactAlgorithm
