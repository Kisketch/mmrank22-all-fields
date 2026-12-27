import R21.CSpend

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {R : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

theorem four_parts (s : Option (Fin 3) → Finset (Fin 21)) (hc : J.card = 12)
    (hs : ∀ i, s i ⊆ J) (hl : ∀ i, 3 ≤ (s i).card)
    (hd : ∀ x i j, x ∈ s i → x ∈ s j → i = j) :
    (∀ i, (s i).card = 3) ∧ ∀ x ∈ J, ∃ i, x ∈ s i := by
  classical
  let A := Finset.univ.biUnion s
  have hsub : A ⊆ J := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact hs i hi
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Option (Fin 3)))) s := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr (fun _ hx hy => hij (hd _ i j hx hy))
  have he : A.card = ∑ i, (s i).card := Finset.card_biUnion hdis
  have ht : (∑ _i : Option (Fin 3), (3 : ℕ)) = 12 := by simp
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  have h2 := Finset.card_le_card hsub
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro i
    by_contra hn
    have hb := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hl j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hl i) (Ne.symm hn)⟩
    omega
  · intro x hx
    rw [← heq] at hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i,hi⟩

theorem distinct_rays (A : Mat K) (hd : ∀ i j, A i j ≠ 0) :
    Function.Injective (fun i => imageSpace (rays A i)) := by
  have hm (M : Mat K) : M ∈ imageSpace M := ⟨1,Matrix.mul_one M⟩
  have haxis (i : Fin 3) (M : Mat K) (h : M ∈ imageSpace (axisUnit K i))
      (j : Fin 3) (hne : j ≠ i) (k : Fin 3) : M j k = 0 := by
    obtain ⟨B,rfl⟩ := h
    change (axisUnit K i * B) j k = 0
    simp [axisUnit,Matrix.mul_apply,Matrix.single_apply,hne,Ne.symm hne]
  have no (i : Fin 3) (h : imageSpace A = imageSpace (axisUnit K i)) : False := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact hd j 0 (haxis i A (h ▸ hm A) j hj 0)
  intro i j he
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (no j he).elim
  | some i =>
    cases j with
    | none => exact (no i he.symm).elim
    | some j =>
      by_cases hij : i = j
      · rw [hij]
      have he' : imageSpace (axisUnit K i) = imageSpace (axisUnit K j) := he
      have hz := haxis j _ (he' ▸ hm (axisUnit K i) : axisUnit K i ∈ imageSpace (axisUnit K j))
        i hij i
      simp [axisUnit] at hz

noncomputable def classAt (V : Terms K) (J : Finset (Fin 21)) (i : Fin 21) : Finset (Fin 21) := by
  classical
  exact J.filter (fun j => imageSpace (V j) = imageSpace (V i))

theorem class_iff (i j : Fin 21) : j ∈ classAt V J i ↔ j ∈ J ∧ imageSpace (V j) = imageSpace (V i) := by
  classical
  exact Finset.mem_filter

theorem SliceCover.nonzero_V [IsAlgClosed K] (h : SliceCover U V W R J)
    (hc : J.card = 12) (hd : finrank K R = 4) (hr : AllReads R) (i : Fin 21) (hi : i ∈ J) :
    V i ≠ 0 := by
  intro hz
  have hh : SliceCover U V W R (J.erase i) := by
    intro X hx B
    rw [h X hx B]
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro j hj hj'
    have hji : j = i := by
      by_contra hne
      exact hj' (Finset.mem_erase.mpr ⟨hne,hj⟩)
    subst j
    simp [hz]
  have he := hh.full_four hd (allReads_full hr)
  rw [Finset.card_erase_of_mem hi,hc] at he
  omega

end R21
