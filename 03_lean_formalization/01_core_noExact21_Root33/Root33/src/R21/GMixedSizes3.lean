import R21.GMixSupport
import MMRank.CrossTestRelations
set_option autoImplicit false
open Matrix
open scoped Classical BigOperators
namespace D4R21

theorem seven_mix_sizes {K J : Type*} [Field K] [Fintype J]
    (V : J → Matrix (Fin 3) (Fin 3) K) (a b l : J → K)
    (h7 : Fintype.card J = 7) (hn : ∀ i, V i ≠ 0)
    (hs : ∀ i, l i ≠ 0 ↔ a i ≠ 0 ∧ b i ≠ 0)
    (hz : (∑ i, l i • V i) = 0)
    (hm : ∃ i, a i ≠ 0 ∧ b i ≠ 0)
    (hcov : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hp : 2 ≤ {i | a i ≠ 0 ∧ b i = 0}.ncard)
    (hq : 2 ≤ {i | b i ≠ 0 ∧ a i = 0}.ncard) :
    let P := {i | a i ≠ 0 ∧ b i = 0}
    let Q := {i | b i ≠ 0 ∧ a i = 0}
    let M := {i | a i ≠ 0 ∧ b i ≠ 0}
    (M.ncard = 3 ∧ P.ncard = 2 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 3 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 2 ∧ Q.ncard = 3) := by
  let P := {i | a i ≠ 0 ∧ b i = 0}
  let Q := {i | b i ≠ 0 ∧ a i = 0}
  let M := {i | a i ≠ 0 ∧ b i ≠ 0}
  have hcard : P.ncard + Q.ncard + M.ncard = 7 := by
    have hPQ : Disjoint P Q := Set.disjoint_left.mpr (fun _ hi hj => hj.1 hi.2)
    have hM : Disjoint (P ∪ Q) M := by
      apply Set.disjoint_left.mpr
      rintro i (h|h) hi
      · exact hi.2 h.2
      · exact hi.1 h.2
    have hu : (P ∪ Q) ∪ M = Set.univ := by
      ext i
      simp only [Set.mem_univ,iff_true]
      by_cases ha : a i = 0
      · exact Or.inl (Or.inr ⟨(hcov i).resolve_left (by simp [ha]),ha⟩)
      by_cases hb : b i = 0
      · exact Or.inl (Or.inl ⟨ha,hb⟩)
      exact Or.inr ⟨ha,hb⟩
    rw [← Set.ncard_union_eq hPQ, ← Set.ncard_union_eq hM, hu, Set.ncard_univ, Nat.card_eq_fintype_card, h7]
  have hpos : 1 ≤ M.ncard := by
    obtain ⟨j,hj⟩ := hm
    have h := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr (show j ∈ M from hj))
    simpa using h
  have hne : M.ncard ≠ 1 := by
    intro he
    obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp he
    have hlj : l j ≠ 0 := (hs j).mpr (show j ∈ M from by rw [hj]; simp)
    apply smul_ne_zero hlj (hn j)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hz
    · exact hz
    · intro k _ hk
      have hkl : l k = 0 := by
        by_contra h
        have hkM : k ∈ M := (hs k).mp h
        rw [hj] at hkM
        exact hk hkM
      rw [hkl,zero_smul]
  change 2 ≤ P.ncard at hp
  change 2 ≤ Q.ncard at hq
  change (M.ncard = 3 ∧ P.ncard = 2 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 3 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 2 ∧ Q.ncard = 3)
  omega

#print axioms seven_mix_sizes
end D4R21
