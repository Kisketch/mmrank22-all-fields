import R21.ActualPhysicalQuotientCharts
import MMRank.SupportedTestMass
set_option autoImplicit false


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- Four actual output labels and one protected label cannot contain all
    physical second-leg reads from a two-dimensional family. -/
theorem actual_automatic_independent_pair
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b s : Fin 3 → K) (G N : Finset I) (t : I)
    (hb : b ≠ 0) (hsb : s ⬝ᵥ b = 0) (hN : N.card ≤ 4)
    (hGpure : ∀ i ∈ G, ∃ x : Fin 3 → K, alg.V i = vecMulVec x s) :
    ∃ j ∉ G ∪ N, ∃ k ∉ G ∪ N, j ≠ k ∧ t ≠ j ∧ t ≠ k ∧
      LinearIndependent K ![alg.V j *ᵥ b, alg.V k *ᵥ b] := by
  classical
  by_contra hnone
  let w : I → (Fin 3 → K) := fun i => alg.V i *ᵥ b
  have hno : ∀ j ∉ G ∪ N, ∀ k ∉ G ∪ N, j ≠ k → t ≠ j → t ≠ k →
      ¬ LinearIndependent K ![w j, w k] := by
    intro j hj k hk hjk htj htk hli
    exact hnone ⟨j,hj,k,hk,hjk,htj,htk,hli⟩
  have hline : ∃ q : Fin 3 → K, ∀ i ∉ G ∪ N, t ≠ i → ∃ c : K, w i = c • q := by
    by_cases hex : ∃ j ∉ G ∪ N, t ≠ j ∧ w j ≠ 0
    · obtain ⟨j,hj,htj,hj0⟩ := hex
      refine ⟨w j, ?_⟩
      intro i hi hti
      by_cases hij : i = j
      · exact ⟨1, by simp [hij]⟩
      · have hn := hno i hi j hj hij hti htj
        rw [linearIndependent_fin2] at hn
        have hc : ∃ c : K, c • w j = w i := by
          by_contra hbad
          apply hn
          refine ⟨hj0, ?_⟩
          intro c hc
          exact hbad ⟨c,hc⟩
        obtain ⟨c,hc⟩ := hc
        exact ⟨c,hc.symm⟩
    · refine ⟨0, ?_⟩
      intro i hi hti
      have hw : w i = 0 := by
        by_contra h
        exact hex ⟨i,hi,hti,h⟩
      exact ⟨0, by simp [hw]⟩
  obtain ⟨q,hq⟩ := hline
  let l : (Fin 3 → K) →ₗ[K] K := {
    toFun := fun f => q ⬝ᵥ f
    map_add' := by intro x y; exact dotProduct_add q x y
    map_smul' := by intro c x; exact dotProduct_smul c q x }
  let L : Finset I := insert t N
  let P := alg.rotate.rotate.toCoefficients.supportedTestParameters b (L : Set I)
  have hker : l.ker ≤ P := by
    intro f hf
    apply (Coefficients.mem_supportedTestParameters _ _ _ _).mpr
    intro i hi
    have hiN : i ∉ N := by
      intro hm
      apply hi
      exact Finset.mem_insert_of_mem hm
    have hit : t ≠ i := by
      intro he
      subst i
      apply hi
      exact Finset.mem_insert_self _ _
    change trace (alg.V i * vecMulVec b f) = 0
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
    by_cases hiG : i ∈ G
    · obtain ⟨x,hx⟩ := hGpure i hiG
      simp [hx, Matrix.vecMulVec_mulVec, hsb]
    · have hiGN : i ∉ G ∪ N := by simp [hiG,hiN]
      obtain ⟨c,hc⟩ := hq i hiGN hit
      change w i ⬝ᵥ f = 0
      rw [hc, smul_dotProduct]
      have hqf : q ⬝ᵥ f = 0 := hf
      simp [hqf]
  have hdim : 2 ≤ finrank K l.ker := by
    have hh := l.finrank_range_add_finrank_ker
    have hb := Submodule.finrank_le l.range
    rw [Module.finrank_fintype_fun_eq_card] at hh
    simp only [Fintype.card_fin] at hh
    simp only [finrank_self] at hb
    omega
  have hP := Submodule.finrank_mono hker
  have hmass := alg.rotate.rotate.testParameter_mass_le_card b hb (L : Set I)
  have hL : L.card ≤ 5 := by
    have hh := Finset.card_insert_le t N
    change (insert t N).card ≤ 5
    omega
  rw [Set.ncard_coe_finset] at hmass
  change 3 * finrank K P ≤ L.card at hmass
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K : Type*} [Field K]

/-- Actual 21-term four-output-line contradiction, with independent deletion
    pairs constructed from the true multiplication tensor itself. -/
theorem exact21_four_physical_line_atoms_no_direction_budget
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) (Fin 21))
    (a b s : Fin 3 → K) (G N : Finset (Fin 21))
    (ha : a ≠ 0) (hb : b ≠ 0) (hsb : s ⬝ᵥ b = 0)
    (hGcard : G.card = 3) (hNcard : N.card = 4) (hGN : Disjoint G N)
    (hGfirst : ∀ i ∈ G, ∃ y : Fin 3 → K, alg.U i = vecMulVec a y)
    (hGsecond : ∀ i ∈ G, ∃ x : Fin 3 → K, alg.V i = vecMulVec x s)
    (hNthird : ∀ i ∈ N, ∃ y : Fin 3 → K, alg.W i = vecMulVec b y)
    (hrest : ∀ i ∉ G ∪ N, ∃ x y z : Fin 3 → K,
      alg.U i = vecMulVec x y + vecMulVec a z) : False := by
  classical
  obtain ⟨R,F,hRF,hRa⟩ := actual_three_to_two_quotient_chart a ha
  obtain ⟨D,E,hDE,hDb⟩ := actual_three_to_two_quotient_chart b hb
  obtain ⟨v,r,hsv,hread⟩ := exists_physical_axis_for_common_row D E s hDE
  let f : Fin 3 → K := fun _ => 1
  have hf : f ≠ 0 := by
    intro hh
    have h := congrFun hh 0
    simp [f] at h
  let H : Finset (Fin 21) := Finset.univ \ (G ∪ N)
  have hHcard : H.card ≤ 14 := by
    have hUnion : (G ∪ N).card = 7 := by rw [Finset.card_union_of_disjoint hGN, hGcard, hNcard]
    have hc := Finset.card_sdiff (s := G ∪ N) (t := Finset.univ)
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hc
    change H.card = 21 - (G ∪ N).card at hc
    omega
  have hGfirst' : ∀ i ∈ G, R * alg.U i = 0 := by
    intro i hi
    obtain ⟨y,hy⟩ := hGfirst i hi
    simp [hy, Matrix.mul_vecMulVec, hRa]
  have hGin : ∀ i ∈ G, alg.V i *ᵥ v = 0 := by
    intro i hi
    obtain ⟨x,hx⟩ := hGsecond i hi
    rw [hx, Matrix.vecMulVec_mulVec, hsv]
    simp
  have hNout : ∀ i ∈ N, D * alg.W i = 0 := by
    intro i hi
    obtain ⟨y,hy⟩ := hNthird i hi
    simp [hy, Matrix.mul_vecMulVec, hDb]
  have hHrank : ∀ i ∈ H, (R * alg.U i).rank ≤ 1 := by
    intro i hi
    have hiGN : i ∉ G ∪ N := by simpa [H] using hi
    obtain ⟨x,y,z,hu⟩ := hrest i hiGN
    rw [hu, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hRa]
    simp only [zero_vecMulVec, add_zero]
    exact rank_vecMulVec_le _ _
  have houtside : ∀ i ∉ H, i ∈ G ∨ D * alg.W i = 0 := by
    intro i hi
    have hiGN : i ∈ G ∪ N := by
      by_contra hn
      apply hi
      simp [H, hn]
    rcases Finset.mem_union.mp hiGN with hG | hN
    · exact Or.inl hG
    · exact Or.inr (hNout i hN)
  have hpairs : ∀ t ∈ H, t ∉ G → ∃ j ∈ H, ∃ k ∈ H,
      j ≠ k ∧ t ≠ j ∧ t ≠ k ∧
      LinearIndependent K ![alg.V j *ᵥ b, alg.V k *ᵥ b] := by
    intro t ht htG
    obtain ⟨j,hj,k,hk,hjk,htj,htk,hli⟩ := alg.actual_automatic_independent_pair
      b s G N t hb hsb (by omega) hGsecond
    have hjH : j ∈ H := by
      have h : j ∉ G ∧ j ∉ N := by simpa only [Finset.mem_union, not_or] using hj
      simp [H,h.1,h.2]
    have hkH : k ∈ H := by
      have h : k ∉ G ∧ k ∉ N := by simpa only [Finset.mem_union, not_or] using hk
      simp [H,h.1,h.2]
    exact ⟨j,hjH,k,hkH,hjk,htj,htk,hli⟩
  exact alg.fourteen_candidate_partition_physical_impossible R F D E a b v f r G H
    hRF hDE hDb hRa ha hf hread hGfirst' hGin hHcard hHrank houtside hpairs

end MMRank.ExactAlgorithm
