import R21.EightCore
import R21.TwoAxisEnd
import MMRank.InvariantPointSpan
import MMRank.PointWordPhysical

set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure

def LineCapFourNative {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) : Prop :=
  ∀ p : Fin 3 → K, p ≠ 0 →
    {i : I | alg.U i ∈ fixedColumnSpace (Q := Fin 3) p}.ncard ≤ 4

theorem lineCapFourNative_of_length_twenty_one {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) :
    LineCapFourNative alg := by
  intro p hp
  let G : Set I := {i : I | alg.U i ∈ fixedColumnSpace (Q := Fin 3) p}
  have hspan : Submodule.span K (alg.U '' G) ≤ fixedColumnSpace (Q := Fin 3) p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hi
  exact (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl p hp G hspan).1


theorem pointWord_support_card_three_or_four
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (core : alg.NormalizedHyperplaneCore)
    (hline : LineCapFourNative alg)
    (C : Matrix (Fin 3) (Fin 3) K)
    (hC : IsPointWord (alg.toCoefficients.alphaOn core.F) (alg.toCoefficients.gamma C)) :
    ∃ p s : Fin 3 → K,
      p ≠ 0 ∧ s ≠ 0 ∧ C = vecMulVec p s ∧
      (∀ i ∈ {i : I | alg.toCoefficients.gamma C i ≠ 0},
        alg.U i ∈ fixedColumnSpace (Q := Fin 3) p) ∧
      ({i : I | alg.toCoefficients.gamma C i ≠ 0}.ncard = 3 ∨
        {i : I | alg.toCoefficients.gamma C i ≠ 0}.ncard = 4) := by
  obtain ⟨η, hη, hF, hgen⟩ := core.generic_column
  have h1' : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η) := by
    rw [← hF]; exact core.one_mem
  have hC' : IsPointWord (alg.toCoefficients.alphaOn (coordinateHyperplane η))
      (alg.toCoefficients.gamma C) := by
    rw [← hF]; exact hC
  obtain ⟨p, s, hp0, hs0, hCs, hu⟩ := alg.pointWord_test_factors η hη h1' C hC'
  let G : Set I := {i : I | alg.toCoefficients.gamma C i ≠ 0}
  have hG_zero : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec p s) i = 0 := by
    intro i hi
    rw [← hCs]
    exact not_ne_iff.mp hi
  have hspan : Submodule.span K (alg.U '' G) = fixedColumnSpace (Q := Fin 3) p :=
    alg.span_eq_fixedColumnSpace_of_column_generic η hη hgen G p s hs0 hG_zero
      (fun i hi => hu i hi)
  have hU_mem : ∀ i ∈ G, alg.U i ∈ fixedColumnSpace (Q := Fin 3) p := by
    intro i hi
    rw [← hspan]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hlo : 3 ≤ G.ncard := by
    have hcard := alg.card_le_of_gamma_supported_outer G p hp0 s hs0 hG_zero
    simpa using hcard
  have hsub : G ⊆ {i : I | alg.U i ∈ fixedColumnSpace (Q := Fin 3) p} := fun i hi => hU_mem i hi
  have hhi : G.ncard ≤ 4 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hline p hp0)
  exact ⟨p, s, hp0, hs0, hCs, hU_mem, by change G.ncard = 3 ∨ G.ncard = 4; omega⟩


theorem two_tests_same_column_must_be_collinear
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hline : LineCapFourNative alg)
    (p s1 s2 : Fin 3 → K) (hp : p ≠ 0)
    (hU1 : ∀ i : I, alg.toCoefficients.gamma (vecMulVec p s1) i ≠ 0 →
      alg.U i ∈ fixedColumnSpace (Q := Fin 3) p)
    (hU2 : ∀ i : I, alg.toCoefficients.gamma (vecMulVec p s2) i ≠ 0 →
      alg.U i ∈ fixedColumnSpace (Q := Fin 3) p) :
    ∃ c1 c2 : K, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ c1 • s1 + c2 • s2 = 0 := by
  classical
  by_contra hlin
  push_neg at hlin
  -- Extract a coordinate `r₀` where `p r₀ ≠ 0`
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin 3, p r0 ≠ 0 := by simpa [funext_iff] using hp
  let G : Set I := {i : I | alg.U i ∈ fixedColumnSpace (Q := Fin 3) p}
  have hGcard : G.ncard ≤ 4 := hline p hp
  -- For each `i ∈ G`, extract row vector `u i` with `alg.U i = vecMulVec p (u i)`
  have hu_ex : ∀ i : I, i ∈ G → ∃ u : Fin 3 → K, alg.U i = vecMulVec p u := by
    intro i hi
    obtain ⟨u, hu⟩ := hi
    exact ⟨u, hu.symm⟩
  let u : I → (Fin 3 → K) := fun i =>
    if hi : i ∈ G then Classical.choose (hu_ex i hi) else 0
  have hu_eq : ∀ i : I, i ∈ G → alg.U i = vecMulVec p (u i) := by
    intro i hi
    simp only [u, dif_pos hi]
    exact Classical.choose_spec (hu_ex i hi)
  -- Key factorization: for `k ∈ {0, 1}` (s₁ / s₂), `s_k ᵥ* B` is a linear combination of `β_i(B)` over `G`
  let sPair : Fin 2 → (Fin 3 → K) := ![s1, s2]
  have hfactor (k : Fin 2) (B : Matrix (Fin 3) (Fin 3) K) (m : Fin 3) :
      (sPair k ᵥ* B) m =
        ∑ i : G, (alg.toCoefficients.gamma (vecMulVec p (sPair k)) i.val * u i.val m) *
          trace (alg.V i.val * B) := by
    have hrot := alg.rotate.exact_formula B (vecMulVec p (sPair k))
    change vecMulVec p (sPair k) * B =
      ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma (vecMulVec p (sPair k)) i) • alg.U i at hrot
    have hsub_sum :
        ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma (vecMulVec p (sPair k)) i) • alg.U i =
        ∑ i : G, (trace (alg.V i.val * B) * alg.toCoefficients.gamma (vecMulVec p (sPair k)) i.val) •
          vecMulVec p (u i.val) := by
      have h1 :
          ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma (vecMulVec p (sPair k)) i) • alg.U i =
          ∑ i ∈ Finset.univ.filter (fun i : I => i ∈ G),
            (trace (alg.V i * B) * alg.toCoefficients.gamma (vecMulVec p (sPair k)) i) • alg.U i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hnotG : i ∉ G := by simpa using hi
        have hγ0 : alg.toCoefficients.gamma (vecMulVec p (sPair k)) i = 0 := by
          by_contra hne
          apply hnotG
          fin_cases k
          · exact hU1 i hne
          · exact hU2 i hne
        simp [hγ0]
      rw [h1]
      trans ∑ i : G, (trace (alg.V i.val * B) *
        alg.toCoefficients.gamma (vecMulVec p (sPair k)) i.val) • alg.U i.val
      · exact Finset.sum_subtype (Finset.univ.filter (fun i : I => i ∈ G)) (p := fun i : I => i ∈ G)
          (by intro i; simp)
          (fun i : I => (trace (alg.V i * B) *
            alg.toCoefficients.gamma (vecMulVec p (sPair k)) i) • alg.U i)
      · apply Finset.sum_congr rfl
        intro i _
        rw [hu_eq i.val i.property]
    rw [hsub_sum] at hrot
    have hentry := congrFun (congrFun hrot r0) m
    have hlhs : (vecMulVec p (sPair k) * B) r0 m = p r0 * (sPair k ᵥ* B) m := by
      simp [vecMulVec_mul, vecMulVec_apply]
    have hrhs :
        (∑ i : G, (trace (alg.V i.val * B) * alg.toCoefficients.gamma (vecMulVec p (sPair k)) i.val) •
          vecMulVec p (u i.val)) r0 m =
        p r0 * ∑ i : G, (alg.toCoefficients.gamma (vecMulVec p (sPair k)) i.val * u i.val m) *
          trace (alg.V i.val * B) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hlhs, hrhs] at hentry
    exact mul_left_cancel₀ hr0 hentry
  -- Linear map `Φ : M_3(K) → (Fin 2 × Fin 3 → K)` factors through `β_G : M_3(K) → (G → K)`
  let βG : Matrix (Fin 3) (Fin 3) K →ₗ[K] (G → K) :=
    { toFun := fun B i => trace (alg.V i.val * B)
      map_add' := fun B1 B2 => by ext i; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c B => by ext i; simp [Matrix.trace_smul] }
  let Ψ : (G → K) →ₗ[K] (Fin 2 × Fin 3 → K) :=
    { toFun := fun v km =>
        ∑ i : G, (alg.toCoefficients.gamma (vecMulVec p (sPair km.1)) i.val * u i.val km.2) * v i
      map_add' := fun v1 v2 => by
        ext km; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext km; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring }
  let Φ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 2 × Fin 3 → K) := Ψ.comp βG
  have hΦ_surj : Function.Surjective Φ := by
    -- Show `s₁, s₂` are linearly independent, so there exist `x₁, x₂` dual to `(s₁, s₂)`
    have hli : LinearIndependent K sPair := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • s1 + c 1 • s2 = 0 := by
        simpa [sPair, Fin.sum_univ_two] using hc
      by_contra hne
      push_neg at hne
      obtain ⟨j, hj⟩ := hne
      have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 := by fin_cases j <;> simp_all
      rcases hor with h0n | h1n
      · exact hlin (c 0) (c 1) (Or.inl h0n) h0
      · exact hlin (c 0) (c 1) (Or.inr h1n) h0
    -- Dual vectors via linear independence of `s₁, s₂`: choose `x_k` with `sPair j ⬝ᵥ x_k = δ_{jk}`
    have hdual : ∀ k : Fin 2, ∃ x : Fin 3 → K, ∀ j : Fin 2, sPair j ⬝ᵥ x = if j = k then 1 else 0 := by
      intro k
      let ev : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
        { toFun := fun x j => sPair j ⬝ᵥ x
          map_add' := fun x y => by ext j; simp [dotProduct_add]
          map_smul' := fun c x => by ext j; simp [dotProduct_smul] }
      have hev_surj : Function.Surjective ev := by
        rw [← LinearMap.range_eq_top]
        by_contra hne
        obtain ⟨α, hαne, hker⟩ := ev.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
        have hsum0 : α (Pi.single 0 1) • s1 + α (Pi.single 1 1) • s2 = 0 := by
          ext m
          have hmem : ev (Pi.single m 1) ∈ ev.range := ⟨Pi.single m 1, rfl⟩
          have hz : α (ev (Pi.single m 1)) = 0 := LinearMap.mem_ker.mp (hker hmem)
          have hexp : ev (Pi.single m 1) =
              (s1 m) • Pi.single 0 1 + (s2 m) • Pi.single 1 1 := by
            ext j; fin_cases j <;> simp [ev, sPair, dotProduct_single]
          rw [hexp, map_add, map_smul, map_smul] at hz
          simpa [smul_eq_mul, mul_comm] using hz
        have hαnz : α (Pi.single 0 1) ≠ 0 ∨ α (Pi.single 1 1) ≠ 0 := by
          by_contra hb
          push_neg at hb
          apply hαne
          apply LinearMap.ext; intro v
          have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
            ext j; fin_cases j <;> simp
          rw [hv, map_add, map_smul, map_smul, hb.1, hb.2]
          simp
        exact hlin (α (Pi.single 0 1)) (α (Pi.single 1 1)) hαnz hsum0
      obtain ⟨x, hx⟩ := hev_surj (Pi.single k 1)
      exact ⟨x, fun j => by simpa [ev, Pi.single_apply, eq_comm] using congrFun hx j⟩
    choose x hx using hdual
    intro w
    let B : Matrix (Fin 3) (Fin 3) K := ∑ k : Fin 2, vecMulVec (x k) (fun m => w (k, m))
    refine ⟨B, ?_⟩
    ext ⟨j, m⟩
    have hΦeq : Φ B (j, m) = (sPair j ᵥ* B) m := (hfactor j B m).symm
    rw [hΦeq]
    simp only [B, vecMul_sum, vecMul_vecMulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    calc
      ∑ k : Fin 2, (sPair j ⬝ᵥ x k) * w (k, m)
          = ∑ k : Fin 2, (if j = k then (1 : K) else 0) * w (k, m) := by
              apply Finset.sum_congr rfl; intro k _; rw [hx k j]
      _ = w (j, m) := by simp
  -- `6 = finrank (Fin 2 × Fin 3 → K) = finrank (range Φ) ≤ finrank (range Ψ) ≤ finrank (G → K) = G.ncard ≤ 4`
  have h6 : finrank K (Fin 2 × Fin 3 → K) = 6 := by
    rw [Module.finrank_fintype_fun_eq_card]; simp
  have hle_range : Φ.range ≤ Ψ.range := by
    rintro _ ⟨B, rfl⟩
    exact ⟨βG B, rfl⟩
  have htop : Φ.range = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
  have h6_le_G : 6 ≤ finrank K (G → K) := by
    calc
      6 = finrank K (Fin 2 × Fin 3 → K) := h6.symm
      _ = finrank K (⊤ : Submodule K (Fin 2 × Fin 3 → K)) := (finrank_top K _).symm
      _ = finrank K Φ.range := by rw [htop]
      _ ≤ finrank K Ψ.range := Submodule.finrank_mono hle_range
      _ ≤ finrank K (G → K) := LinearMap.finrank_range_le Ψ
  have hG_finrank : finrank K (G → K) = G.ncard := by
    rw [Module.finrank_fintype_fun_eq_card, Set.ncard_eq_toFinset_card']
    simp [Set.toFinset_card]
  omega

/-- Direct corollary: two `IsPointWord`s in `gamma.range` with the same physical column `p`
    must be scalar multiples of each other (`gamma C₂ ∈ K · gamma C₁`). -/
theorem pointWords_same_column_proportional
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (_core : alg.NormalizedHyperplaneCore)
    (hline : LineCapFourNative alg)
    (p s1 s2 : Fin 3 → K) (hp : p ≠ 0) (hs1 : s1 ≠ 0)
    (hU1 : ∀ i : I, alg.toCoefficients.gamma (vecMulVec p s1) i ≠ 0 →
      alg.U i ∈ fixedColumnSpace (Q := Fin 3) p)
    (hU2 : ∀ i : I, alg.toCoefficients.gamma (vecMulVec p s2) i ≠ 0 →
      alg.U i ∈ fixedColumnSpace (Q := Fin 3) p) :
    alg.toCoefficients.gamma (vecMulVec p s2) ∈
      Submodule.span K ({alg.toCoefficients.gamma (vecMulVec p s1)} : Set (I → K)) := by
  obtain ⟨c1, c2, hne, hsum⟩ :=
    two_tests_same_column_must_be_collinear alg hline p s1 s2 hp hU1 hU2
  have hc2 : c2 ≠ 0 := by
    intro h0
    have hc1 : c1 ≠ 0 := hne.resolve_right (not_not.mpr h0)
    rw [h0, zero_smul, add_zero] at hsum
    exact hs1 ((smul_eq_zero.mp hsum).resolve_left hc1)
  have hs2 : s2 = (-c2⁻¹ * c1) • s1 := by
    have h1 : c2 • s2 = -(c1 • s1) := eq_neg_of_add_eq_zero_right hsum
    calc
      s2 = c2⁻¹ • (c2 • s2) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
      _ = (-c2⁻¹ * c1) • s1 := by rw [h1, smul_neg, smul_smul, neg_mul, neg_smul]
  rw [Submodule.mem_span_singleton]
  refine ⟨-c2⁻¹ * c1, ?_⟩
  rw [← map_smul, hs2]
  congr 1
  ext r c
  simp [vecMulVec_apply, mul_assoc, mul_left_comm, mul_comm]


theorem support_pair_seven
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (p1 s1 p2 s2 : Fin 3 → K)
    (hp1 : p1 ≠ 0) (hs1 : s1 ≠ 0) (hp2 : p2 ≠ 0) (hs2 : s2 ≠ 0)
    (hli : ∀ c : K, p2 ≠ c • p1)
    (hU1 : ∀ i : I, alg.toCoefficients.gamma (vecMulVec p1 s1) i ≠ 0 →
      alg.U i ∈ fixedColumnSpace (Q := Fin 3) p1)
    (hU2 : ∀ i : I, alg.toCoefficients.gamma (vecMulVec p2 s2) i ≠ 0 →
      alg.U i ∈ fixedColumnSpace (Q := Fin 3) p2) :
    let G1 : Set I := {i : I | alg.toCoefficients.gamma (vecMulVec p1 s1) i ≠ 0}
    let G2 : Set I := {i : I | alg.toCoefficients.gamma (vecMulVec p2 s2) i ≠ 0}
    Disjoint G1 G2 ∧ G1.ncard + G2.ncard ≤ 7 := by
  intro G1 G2
  have hnz := alg.nonzeroTerms_of_length_twenty_one rfl rfl rfl hl
  have hdisj : Disjoint G1 G2 := by
    rw [Set.disjoint_left]
    intro i hi1 hi2
    obtain ⟨u1, hu1⟩ := hU1 i hi1
    obtain ⟨u2, hu2⟩ := hU2 i hi2
    have hUeq : vecMulVec p1 u1 = vecMulVec p2 u2 := hu1.trans hu2.symm
    have hUi0 : alg.U i = 0 := by
      rw [← hu1]
      by_cases hu1z : u1 = 0
      · ext r c; simp [hu1z, vecMulVec_apply]
      · obtain ⟨q0, hq0⟩ : ∃ q0 : Fin 3, u1 q0 ≠ 0 := by simpa [funext_iff] using hu1z
        have hcol : ∀ r : Fin 3, p1 r * u1 q0 = p2 r * u2 q0 := fun r =>
          by simpa [vecMulVec_apply] using congrFun (congrFun hUeq r) q0
        have hp_eq : p2 = (u1 q0 * (u2 q0)⁻¹) • p1 := by
          by_cases hu2z : u2 q0 = 0
          · have : p1 = 0 := by
              ext r
              have := hcol r
              rw [hu2z, mul_zero] at this
              exact (mul_eq_zero.mp this).resolve_right hq0
            exact absurd this hp1
          · ext r
            have := hcol r
            simp only [Pi.smul_apply, smul_eq_mul]
            field_simp [hu2z]
            linear_combination -this
        exact absurd hp_eq (hli (u1 q0 * (u2 q0)⁻¹))
    exact (hnz i).1 hUi0
  let F : Submodule K (Fin 3 → K) := Submodule.span K ({p1, p2} : Set (Fin 3 → K))
  have hF_dim : finrank K F = 2 := by
    have hp12_li : LinearIndependent K ![p1, p2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • p1 + c 1 • p2 = 0 := by simpa [Fin.sum_univ_two] using hc
      by_contra hne
      push_neg at hne
      have hc1 : c 1 ≠ 0 := by
        intro hz
        rw [hz, zero_smul, add_zero] at h0
        have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right hp1
        obtain ⟨j, hj⟩ := hne; fin_cases j <;> simp_all
      have heq : p2 = (-(c 1)⁻¹ * c 0) • p1 := by
        have := eq_neg_of_add_eq_zero_right h0
        calc
          p2 = (c 1)⁻¹ • (c 1 • p2) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
          _ = (-(c 1)⁻¹ * c 0) • p1 := by rw [this, smul_neg, smul_smul, neg_mul, neg_smul]
      exact hli (-(c 1)⁻¹ * c 0) heq
    have hrange : F = Submodule.span K (Set.range ![p1, p2]) := by
      have hset : ({p1, p2} : Set (Fin 3 → K)) = Set.range ![p1, p2] := by
        ext x
        constructor
        · intro hx
          rcases hx with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨j, rfl⟩
          fin_cases j
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ rfl
      exact congrArg (Submodule.span K) hset
    rw [hrange, finrank_span_eq_card hp12_li]; simp
  have hU_in_F (i : I) (hi : i ∈ G1 ∪ G2) :
      (alg.U i).transpose ∈ matricesInto (S := Fin 3) F := by
    apply (mem_matricesInto F (alg.U i).transpose).mpr
    rintro _ ⟨x, rfl⟩
    rcases hi with hi1 | hi2
    · obtain ⟨u1, hu1⟩ := hU1 i hi1
      have hmem : p1 ∈ F := Submodule.subset_span (by simp)
      have heq : (alg.U i).transpose.vecMulLinear x = (x ⬝ᵥ u1) • p1 := by
        ext r
        simp [← hu1, Matrix.vecMulLinear_apply, vecMul, dotProduct, vecMulVec_apply,
          Fin.sum_univ_three]
        ring
      rw [heq]; exact F.smul_mem _ hmem
    · obtain ⟨u2, hu2⟩ := hU2 i hi2
      have hmem : p2 ∈ F := Submodule.subset_span (by simp)
      have heq : (alg.U i).transpose.vecMulLinear x = (x ⬝ᵥ u2) • p2 := by
        ext r
        simp [← hu2, Matrix.vecMulLinear_apply, vecMul, dotProduct, vecMulVec_apply,
          Fin.sum_univ_three]
        ring
      rw [heq]; exact F.smul_mem _ hmem

  have hcap := ((plane_card_le_seven_unconditional alg hl).1 F hF_dim).1
  have hsum : (G1 ∪ G2).ncard ≤ 7 :=
    (Set.ncard_le_ncard (s := G1 ∪ G2) (t := {i : I | (alg.U i)ᵀ ∈ matricesInto (S := Fin 3) F}) (fun ⦃i⦄ hi => hU_in_F i hi) (Set.toFinite _)).trans hcap
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at hsum
  exact ⟨hdisj,hsum⟩

variable {K I : Type*} [Field K] [Fintype I]

theorem physical_point_word (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (core : alg.NormalizedHyperplaneCore)
    (w : I → K)
    (hw : w ∈ conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn core.F))
    (hpt : IsPointWord (alg.toCoefficients.alphaOn core.F) w) :
    ∃ p s : Fin 3 → K,
      p ≠ 0 ∧ s ≠ 0 ∧ alg.toCoefficients.gamma (vecMulVec p s) = w ∧
      (∀ i : I, w i ≠ 0 → alg.U i ∈ fixedColumnSpace (Q := Fin 3) p) ∧
      (3 ≤ {i : I | w i ≠ 0}.ncard ∧ {i : I | w i ≠ 0}.ncard ≤ 4) := by
  obtain ⟨C,hC⟩ := conductor_le_of_one_mem _ _ core.one_mem hw
  have hpc : IsPointWord (alg.toCoefficients.alphaOn core.F) (alg.toCoefficients.gamma C) := hC.symm ▸ hpt
  obtain ⟨p,s,hp,hs,he,hu,hsize⟩ := pointWord_support_card_three_or_four alg core
    (lineCapFourNative_of_length_twenty_one alg hl) C hpc
  rw [hC] at hu hsize
  exact ⟨p,s,hp,hs,by rw [← he,hC],hu,by omega,by omega⟩


def Test (alg : Alg21 K) (p s : ProfileCol K) : Prop :=
  p ≠ 0 ∧ s ≠ 0 ∧
  (∀ i, alg.toCoefficients.gamma (vecMulVec p s) i ≠ 0 →
    alg.U i ∈ fixedColumnSpace (Q := Fin 3) p) ∧
  3 ≤ {i | alg.toCoefficients.gamma (vecMulVec p s) i ≠ 0}.ncard ∧
  {i | alg.toCoefficients.gamma (vecMulVec p s) i ≠ 0}.ncard ≤ 4

def Two (alg : Alg21 K) : Prop :=
  ∃ p s q t : ProfileCol K, Test alg p s ∧ Test alg q t ∧ (∀ c : K, q ≠ c • p) ∧
    Disjoint {i | alg.toCoefficients.gamma (vecMulVec p s) i ≠ 0}
      {i | alg.toCoefficients.gamma (vecMulVec q t) i ≠ 0} ∧
    {i | alg.toCoefficients.gamma (vecMulVec p s) i ≠ 0}.ncard +
      {i | alg.toCoefficients.gamma (vecMulVec q t) i ≠ 0}.ncard ≤ 7

theorem point_pair (alg : Alg21 K) (core : alg.NormalizedHyperplaneCore)
    (w v : Fin 21 → K)
    (hw : w ∈ conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn core.F))
    (hv : v ∈ conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn core.F))
    (hpw : IsPointWord (alg.toCoefficients.alphaOn core.F) w)
    (hpv : IsPointWord (alg.toCoefficients.alphaOn core.F) v)
    (hind : v ∉ Submodule.span K {w}) : Two alg := by
  have hl : Fintype.card (Fin 21) = 21 := rfl
  obtain ⟨p,s,hp,hs,h1,hu,hc,hc'⟩ := physical_point_word alg hl core w hw hpw
  obtain ⟨q,t,hq,ht,h2,hvU,hf,hf'⟩ := physical_point_word alg hl core v hv hpv
  have hu' : ∀ i, alg.toCoefficients.gamma (vecMulVec p s) i ≠ 0 →
      alg.U i ∈ fixedColumnSpace (Q := Fin 3) p := by rw [h1];exact hu
  have hv' : ∀ i, alg.toCoefficients.gamma (vecMulVec q t) i ≠ 0 →
      alg.U i ∈ fixedColumnSpace (Q := Fin 3) q := by rw [h2];exact hvU
  have hli : ∀ c : K, q ≠ c • p := by
    intro c he
    have hcn : c ≠ 0 := by intro hz; rw [hz, zero_smul] at he;exact hq he
    have hmat : vecMulVec p (c • t) = vecMulVec q t := by
      rw [he]; ext i j; simp [vecMulVec_apply]; ring
    have hu2 : ∀ i, alg.toCoefficients.gamma (vecMulVec p (c • t)) i ≠ 0 →
        alg.U i ∈ fixedColumnSpace (Q := Fin 3) p := by
      intro i hi
      rw [hmat] at hi
      obtain ⟨r,hr⟩ := hv' i hi
      exact ⟨c • r, by rw [← hr,he];ext x y;simp [vecMulVec_apply]⟩
    have hp' := pointWords_same_column_proportional alg core
      (lineCapFourNative_of_length_twenty_one alg hl) p s (c • t) hp hs hu' hu2
    rw [hmat,h1,h2] at hp'
    exact hind hp'
  obtain ⟨hd,hcap⟩ := support_pair_seven alg hl p s q t hp hs hq ht hli hu' hv'

  refine ⟨p,s,q,t,⟨hp,hs,hu',?_⟩,⟨hq,ht,hv',?_⟩,hli,hd,hcap⟩
  · rw [h1];exact ⟨hc,hc'⟩
  · rw [h2];exact ⟨hf,hf'⟩

theorem equal_two (alg : Alg21 K) (core : alg.NormalizedHyperplaneCore) :
    let M := alg.toCoefficients.alphaOn core.F
    let D := conductor alg.toCoefficients.gamma.range M
    2 ≤ finrank K D → finrank K (M * D) = finrank K D → Two alg := by
  intro M D hd he
  have heq : M * D = D :=
    (Submodule.eq_of_le_of_finrank_eq (le_mul_of_one_mem M D core.one_mem) he.symm).symm
  obtain ⟨w,hw,hi⟩ := exists_linearIndependent_pointWords_of_invariant M D core.one_mem heq 2 hd
  refine point_pair alg core (w 0) (w 1) (hw 0).1 (hw 1).1 (hw 0).2 (hw 1).2 ?_
  intro hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have hsum : ∑ k : Fin 2, (![c,-1] k : K) • w k = 0 := by
    simp [Fin.sum_univ_two,hc]
  have hz := Fintype.linearIndependent_iff.mp hi _ hsum 1
  simpa using hz

#print axioms equal_two
end R21.Pure

