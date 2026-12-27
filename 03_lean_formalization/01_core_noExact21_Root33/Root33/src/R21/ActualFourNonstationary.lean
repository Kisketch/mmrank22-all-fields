import R21.ActualTwelveCandidateOutput
set_option autoImplicit false


namespace MMRank
open Matrix Module
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

/-- Eight actual nonzero vectors, with at most three labels in each actual
    one-dimensional direction, contain an independent pair away from t. -/
theorem avoid_label_independent_pair_of_direction_budget
    (w : I → (Fin 3 → K)) (N : Finset I) (t : I)
    (hcard : 8 ≤ N.card) (hnonzero : ∀ i ∈ N, w i ≠ 0)
    (hline : ∀ j ∈ N, (N.filter (fun k => ∃ c : K, w k = c • w j)).card ≤ 3) :
    ∃ j ∈ N, ∃ k ∈ N, j ≠ k ∧ t ≠ j ∧ t ≠ k ∧ LinearIndependent K ![w j, w k] := by
  classical
  have herase : 7 ≤ (N.erase t).card := by
    by_cases ht : t ∈ N
    · have hh := Finset.card_erase_add_one ht
      omega
    · simp [Finset.erase_eq_of_notMem ht, hcard]
      omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (N.erase t).card)
  have hjN : j ∈ N := Finset.mem_of_mem_erase hj
  have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
  let bad := N.filter (fun k => ∃ c : K, w k = c • w j)
  have hb : bad.card ≤ 3 := hline j hjN
  obtain ⟨k,hk,hkb⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad) (t := N.erase t) (by omega)
  have hkN : k ∈ N := Finset.mem_of_mem_erase hk
  have hkt : k ≠ t := (Finset.mem_erase.mp hk).1
  have hkline : ¬ ∃ c : K, w k = c • w j := by
    intro hh
    apply hkb
    exact Finset.mem_filter.mpr ⟨hkN, hh⟩
  have hli : LinearIndependent K ![w k, w j] := by
    rw [linearIndependent_fin2]
    refine ⟨hnonzero j hjN, ?_⟩
    intro c hc
    exact hkline ⟨c, hc.symm⟩
  have hkj : k ≠ j := by
    intro he
    apply hkline
    exact ⟨1, by simpa [he]⟩
  exact ⟨k, hkN, j, hjN, hkj, Ne.symm hkt, Ne.symm hjt, hli⟩

end MMRank

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K : Type*} [Field K]

/-- Real length-21 four-output-zero partition with a direction-counted
    actual ordinary class is incompatible with the complementary physical test. -/
theorem exact21_four_nonstationary_partition_impossible
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) (Fin 21))
    (R : Matrix (Fin 2) (Fin 3) K) (F : Matrix (Fin 3) (Fin 2) K)
    (D : Matrix (Fin 2) (Fin 3) K) (E : Matrix (Fin 3) (Fin 2) K)
    (a b v f : Fin 3 → K) (r : Fin 2 → K) (G N O : Finset (Fin 21))
    (hRF : R * F = 1) (hDE : D * E = 1) (hDb : D *ᵥ b = 0) (hRa : R *ᵥ a = 0)
    (ha : a ≠ 0) (hf : f ≠ 0) (hv : r ⬝ᵥ (D *ᵥ v) ≠ 0)
    (hGcard : G.card = 3) (hNcard : N.card = 4) (hGN : Disjoint G N)
    (hGfirst : ∀ i ∈ G, R * alg.U i = 0)
    (hGin : ∀ i ∈ G, alg.V i *ᵥ v = 0)
    (hNout : ∀ i ∈ N, D * alg.W i = 0)
    (hrank : ∀ i ∉ G ∪ N, (R * alg.U i).rank ≤ 1)
    (hOsub : O ⊆ (Finset.univ \ (G ∪ N)))
    (hOcard : 8 ≤ O.card) (hOnonzero : ∀ i ∈ O, alg.V i *ᵥ b ≠ 0)
    (hOline : ∀ j ∈ O,
      (O.filter (fun k => ∃ c : K, alg.V k *ᵥ b = c • (alg.V j *ᵥ b))).card ≤ 3) : False := by
  classical
  let H : Finset (Fin 21) := Finset.univ \ (G ∪ N)
  have hHcard : H.card ≤ 14 := by
    have hUnion : (G ∪ N).card = 7 := by rw [Finset.card_union_of_disjoint hGN, hGcard, hNcard]
    have hcard := Finset.card_sdiff (s := G ∪ N) (t := Finset.univ)
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hcard
    change H.card ≤ 14
    change H.card = 21 - (G ∪ N).card at hcard
    omega
  have hHrank : ∀ i ∈ H, (R * alg.U i).rank ≤ 1 := by
    intro i hi
    apply hrank i
    simpa [H] using hi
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
    obtain ⟨j,hj,k,hk,hjk,htj,htk,hli⟩ :=
      avoid_label_independent_pair_of_direction_budget (fun i => alg.V i *ᵥ b) O t hOcard hOnonzero hOline
    exact ⟨j,hOsub hj,k,hOsub hk,hjk,htj,htk,hli⟩
  exact alg.fourteen_candidate_partition_physical_impossible R F D E a b v f r G H
    hRF hDE hDb hRa ha hf hv hGfirst hGin hHcard hHrank houtside hpairs

end MMRank.ExactAlgorithm

namespace MMRank
open Matrix Module
variable {K : Type*} [Field K]

/-- A surjective 2-by-3 quotient has a nonzero image on every
    scalar hyperplane, even if the scalar form is zero. -/
theorem exists_physical_axis_for_common_row
    (D : Matrix (Fin 2) (Fin 3) K) (E : Matrix (Fin 3) (Fin 2) K)
    (s : Fin 3 → K) (hDE : D * E = 1) :
    ∃ (v : Fin 3 → K) (r : Fin 2 → K), s ⬝ᵥ v = 0 ∧ r ⬝ᵥ (D *ᵥ v) ≠ 0 := by
  classical
  let g : (Fin 3 → K) →ₗ[K] (Fin 2 → K) := D.mulVecLin
  let l : (Fin 3 → K) →ₗ[K] K := {
    toFun := fun x => s ⬝ᵥ x
    map_add' := by intro x y; exact dotProduct_add s x y
    map_smul' := by intro c x; exact dotProduct_smul c s x }
  have hsurj : Function.Surjective g := by
    intro y
    refine ⟨E *ᵥ y, ?_⟩
    change D *ᵥ (E *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hDE, Matrix.one_mulVec]
  have hgker : finrank K g.ker = 1 := by
    have hh := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hh
    norm_num at hh
    omega
  have hlker : 2 ≤ finrank K l.ker := by
    have hh := l.finrank_range_add_finrank_ker
    have hb := Submodule.finrank_le l.range
    rw [Module.finrank_fintype_fun_eq_card] at hh
    simp only [Fintype.card_fin] at hh
    simp only [finrank_self] at hb
    omega
  have hnot : ¬ l.ker ≤ g.ker := by
    intro h
    have hm := Submodule.finrank_mono h
    omega
  obtain ⟨v,hvl,hvg⟩ := SetLike.not_le_iff_exists.mp hnot
  have hs : s ⬝ᵥ v = 0 := hvl
  have hDv : D *ᵥ v ≠ 0 := hvg
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hDv
  let r : Fin 2 → K := Pi.single i 1
  refine ⟨v,r,hs,?_⟩
  simpa [r, dotProduct, Pi.single_apply] using hi

end MMRank

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K : Type*} [Field K]

/-- Exact 21-label actual four-output-zero partition with common-row G1.
    The separating physical input and readout are constructed, not assumed. -/
theorem exact21_four_nonstationary_common_row_impossible
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) (Fin 21))
    (R : Matrix (Fin 2) (Fin 3) K) (F : Matrix (Fin 3) (Fin 2) K)
    (D : Matrix (Fin 2) (Fin 3) K) (E : Matrix (Fin 3) (Fin 2) K)
    (a b s : Fin 3 → K) (G N O : Finset (Fin 21))
    (hRF : R * F = 1) (hDE : D * E = 1) (hDb : D *ᵥ b = 0) (hRa : R *ᵥ a = 0)
    (ha : a ≠ 0) (hGcard : G.card = 3) (hNcard : N.card = 4) (hGN : Disjoint G N)
    (hGfirst : ∀ i ∈ G, R * alg.U i = 0)
    (hGpure : ∀ i ∈ G, ∃ x : Fin 3 → K, alg.V i = vecMulVec x s)
    (hNout : ∀ i ∈ N, D * alg.W i = 0)
    (hrank : ∀ i ∉ G ∪ N, (R * alg.U i).rank ≤ 1)
    (hOsub : O ⊆ (Finset.univ \ (G ∪ N)))
    (hOcard : 8 ≤ O.card) (hOnonzero : ∀ i ∈ O, alg.V i *ᵥ b ≠ 0)
    (hOline : ∀ j ∈ O,
      (O.filter (fun k => ∃ c : K, alg.V k *ᵥ b = c • (alg.V j *ᵥ b))).card ≤ 3) : False := by
  classical
  obtain ⟨v,r,hsv,hread⟩ := exists_physical_axis_for_common_row D E s hDE
  let f : Fin 3 → K := fun _ => 1
  have hf : f ≠ 0 := by
    intro hh
    have h := congrFun hh 0
    simp [f] at h
  have hGin : ∀ i ∈ G, alg.V i *ᵥ v = 0 := by
    intro i hi
    obtain ⟨x,hx⟩ := hGpure i hi
    rw [hx, Matrix.vecMulVec_mulVec, hsv]
    simp
  exact alg.exact21_four_nonstationary_partition_impossible R F D E a b v f r G N O
    hRF hDE hDb hRa ha hf hread hGcard hNcard hGN hGfirst hGin hNout hrank
    hOsub hOcard hOnonzero hOline

end MMRank.ExactAlgorithm
