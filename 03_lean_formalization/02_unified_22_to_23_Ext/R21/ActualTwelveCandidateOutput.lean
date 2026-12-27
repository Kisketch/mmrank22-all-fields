import R21.ActualTwoLabelSection
set_option autoImplicit false


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- After two actual independent read cancellations, at most twelve remaining
    first-quotient rank-one candidates cannot have an external output. -/
theorem twelve_actual_candidates_output_in_retained_space
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (R : Matrix (Fin 2) (Fin 3) K) (F : Matrix (Fin 3) (Fin 2) K)
    (D : Matrix (Fin 2) (Fin 3) K) (E : Matrix (Fin 3) (Fin 2) K)
    (b : Fin 3 → K) (j k : I)
    (hRF : R * F = 1) (hDE : D * E = 1) (hDb : D *ᵥ b = 0)
    (hli : LinearIndependent K ![alg.V j *ᵥ b, alg.V k *ᵥ b])
    (T : Finset I) (hcard : T.card ≤ 12)
    (hrank : ∀ i ∈ T, (R * alg.U i).rank ≤ 1)
    (hcovered : ∀ i ∉ T, R * alg.U i = 0 ∨ i = j ∨ i = k ∨ D * alg.W i = 0) :
    ∀ t ∈ T, ((D * alg.W t) * F) * R = D * alg.W t := by
  classical
  intro t ht
  by_contra hout
  let T' := T.erase t
  have hz : ∀ i ∉ T', R * alg.U i = 0 ∨ i = j ∨ i = k ∨ i = t ∨ D * alg.W i = 0 := by
    intro i hi
    by_cases hit : i = t
    · exact Or.inr (Or.inr (Or.inr (Or.inl hit)))
    · have hiT : i ∉ T := by
        intro hm
        apply hi
        exact Finset.mem_erase.mpr ⟨hit, hm⟩
      rcases hcovered i hiT with hu | hj | hk | hw
      · exact Or.inl hu
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hw)))
  have hlow := alg.two_labels_external_output_retained_rank_sum R F D E b j k t
    hRF hDE hDb hli hout T' hz
  have hup : (∑ i ∈ T', (R * alg.U i).rank) ≤ T'.card := by
    calc
      _ ≤ ∑ _i ∈ T', 1 := by
        apply Finset.sum_le_sum
        intro i hi
        exact hrank i (Finset.mem_of_mem_erase hi)
      _ = T'.card := by simp
  have hc : T'.card + 1 = T.card := Finset.card_erase_add_one ht
  simp only [Fintype.card_fin] at hlow
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- A true rank-one test and a true second input cannot both be erased by
    complementary actual label classes. -/
theorem complementary_physical_axes_impossible
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (D : Matrix (Fin 2) (Fin 3) K) (a v f : Fin 3 → K) (r : Fin 2 → K)
    (ha : a ≠ 0) (hf : f ≠ 0) (hv : r ⬝ᵥ (D *ᵥ v) ≠ 0) (G : Finset I)
    (hout : ∀ i ∉ G, (D * alg.W i) *ᵥ a = 0)
    (hin : ∀ i ∈ G, alg.V i *ᵥ v = 0) : False := by
  classical
  let C := vecMulVec a (r ᵥ* D)
  let B := vecMulVec v f
  have hh := alg.rotate.exact_formula B C
  change C * B = ∑ i, (trace (alg.V i * B) * trace (alg.W i * C)) • alg.U i at hh
  have hsum : (∑ i, (trace (alg.V i * B) * trace (alg.W i * C)) • alg.U i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hg : i ∈ G
    · have hz : trace (alg.V i * B) = 0 := by
        rw [show alg.V i * B = vecMulVec (alg.V i *ᵥ v) f by simp [B, Matrix.mul_vecMulVec], hin i hg]
        simp
      simp [hz]
    · have hz : trace (alg.W i * C) = 0 := by
        rw [show alg.W i * C = vecMulVec (alg.W i *ᵥ a) (r ᵥ* D) by simp [C, Matrix.mul_vecMulVec],
          trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hout i hg]
        simp
      simp [hz]
  rw [hsum] at hh
  have hne : C * B ≠ 0 := by
    rw [show C * B = vecMulVec a (((r ᵥ* D) ⬝ᵥ v) • f) by
      simp [C, B, Matrix.vecMulVec_mul_vecMulVec]]
    apply Matrix.vecMulVec_ne_zero ha
    apply smul_ne_zero
    · rw [← Matrix.dotProduct_mulVec]
      exact hv
    · exact hf
  exact hne hh

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- Actual twelve-candidate deletion and actual complementary slices together
    exclude the configuration. The independent pair may vary with the label. -/
theorem twelve_candidate_physical_configuration_impossible
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (R : Matrix (Fin 2) (Fin 3) K) (F : Matrix (Fin 3) (Fin 2) K)
    (D : Matrix (Fin 2) (Fin 3) K) (E : Matrix (Fin 3) (Fin 2) K)
    (a b v f : Fin 3 → K) (r : Fin 2 → K) (G : Finset I)
    (hRF : R * F = 1) (hDE : D * E = 1) (hDb : D *ᵥ b = 0) (hRa : R *ᵥ a = 0)
    (ha : a ≠ 0) (hf : f ≠ 0) (hv : r ⬝ᵥ (D *ᵥ v) ≠ 0)
    (hin : ∀ i ∈ G, alg.V i *ᵥ v = 0)
    (hchoices : ∀ t ∉ G, ∃ (j k : I) (T : Finset I),
      t ∈ T ∧ T.card ≤ 12 ∧
      LinearIndependent K ![alg.V j *ᵥ b, alg.V k *ᵥ b] ∧
      (∀ i ∈ T, (R * alg.U i).rank ≤ 1) ∧
      (∀ i ∉ T, R * alg.U i = 0 ∨ i = j ∨ i = k ∨ D * alg.W i = 0)) : False := by
  classical
  apply alg.complementary_physical_axes_impossible D a v f r ha hf hv G _ hin
  intro t ht
  obtain ⟨j,k,T,htT,hcard,hli,hrank,hcovered⟩ := hchoices t ht
  have he := alg.twelve_actual_candidates_output_in_retained_space R F D E b j k
    hRF hDE hDb hli T hcard hrank hcovered t htT
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 3) K => M *ᵥ a) he
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRa] at hh
  simpa using hh.symm

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- A real fourteen-label rank-one class with an avoidable independent pair
    cannot coexist with the complementary actual zero-input/output classes. -/
theorem fourteen_candidate_partition_physical_impossible
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (R : Matrix (Fin 2) (Fin 3) K) (F : Matrix (Fin 3) (Fin 2) K)
    (D : Matrix (Fin 2) (Fin 3) K) (E : Matrix (Fin 3) (Fin 2) K)
    (a b v f : Fin 3 → K) (r : Fin 2 → K) (G H : Finset I)
    (hRF : R * F = 1) (hDE : D * E = 1) (hDb : D *ᵥ b = 0) (hRa : R *ᵥ a = 0)
    (ha : a ≠ 0) (hf : f ≠ 0) (hv : r ⬝ᵥ (D *ᵥ v) ≠ 0)
    (hGfirst : ∀ i ∈ G, R * alg.U i = 0)
    (hGin : ∀ i ∈ G, alg.V i *ᵥ v = 0)
    (hHcard : H.card ≤ 14) (hHrank : ∀ i ∈ H, (R * alg.U i).rank ≤ 1)
    (houtside : ∀ i ∉ H, i ∈ G ∨ D * alg.W i = 0)
    (hpairs : ∀ t ∈ H, t ∉ G → ∃ j ∈ H, ∃ k ∈ H,
      j ≠ k ∧ t ≠ j ∧ t ≠ k ∧
      LinearIndependent K ![alg.V j *ᵥ b, alg.V k *ᵥ b]) : False := by
  classical
  apply alg.complementary_physical_axes_impossible D a v f r ha hf hv G _ hGin
  intro t htG
  by_cases htH : t ∈ H
  · obtain ⟨j,hj,k,hk,hjk,htj,htk,hli⟩ := hpairs t htH htG
    let T := (H.erase j).erase k
    have htT : t ∈ T := by simp [T, htH, htj, htk]
    have hk' : k ∈ H.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk,hk⟩
    have hcj : (H.erase j).card + 1 = H.card := Finset.card_erase_add_one hj
    have hck : T.card + 1 = (H.erase j).card := Finset.card_erase_add_one hk'
    have hcard : T.card ≤ 12 := by omega
    have hrank : ∀ i ∈ T, (R * alg.U i).rank ≤ 1 := by
      intro i hi
      exact hHrank i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    have hcover : ∀ i ∉ T, R * alg.U i = 0 ∨ i = j ∨ i = k ∨ D * alg.W i = 0 := by
      intro i hi
      by_cases hij : i = j
      · exact Or.inr (Or.inl hij)
      by_cases hik : i = k
      · exact Or.inr (Or.inr (Or.inl hik))
      have hiH : i ∉ H := by
        intro hh
        apply hi
        simp [T, hh, hij, hik]
      rcases houtside i hiH with hG | hW
      · exact Or.inl (hGfirst i hG)
      · exact Or.inr (Or.inr (Or.inr hW))
    have he := alg.twelve_actual_candidates_output_in_retained_space R F D E b j k
      hRF hDE hDb hli T hcard hrank hcover t htT
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 3) K => M *ᵥ a) he
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRa] at hh
    simpa using hh.symm
  · rcases houtside t htH with hG | hW
    · exact (htG hG).elim
    · rw [hW, Matrix.zero_mulVec]

end MMRank.ExactAlgorithm
