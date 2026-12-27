import R21.Shapes

set_option autoImplicit false

open Matrix Module
open scoped Classical BigOperators

namespace R21.Outside

/-- A three-term circuit spanning the two displayed directions contains a
    summand with a nonzero component in each direction. -/
theorem mixed_complement_choice {K I : Type*} [Field K] [Fintype I]
    (M : Finset I) (hM : M.card = 3) (V : I → Mat K) (l : I → K)
    (hsupp : ∀ i, l i ≠ 0 ↔ i ∈ M)
    (hrel : ∀ c : I → K, (∑ i, c i • V i) = 0 ↔ ∃ k : K, k • l = c)
    (X Y : Mat K)
    (hspan : Submodule.span K (V '' (M : Set I)) =
      Submodule.span K ({X, Y} : Set (Mat K))) :
    ∃ i ∈ M, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ V i = a • X + b • Y := by
  classical
  have hthird (i j : I) : ∃ t ∈ M, t ≠ i ∧ t ≠ j := by
    by_contra hn
    have hsub : M ⊆ ({i, j} : Finset I) := by
      intro t ht
      by_contra ht'
      have hi : t ≠ i := fun he => ht' (by simp [he])
      have hj : t ≠ j := fun he => ht' (by simp [he])
      exact hn ⟨t, ht, hi, hj⟩
    have hle := Finset.card_le_card hsub
    have hpair : ({i, j} : Finset I).card ≤ 2 := by
      by_cases hij : i = j <;> simp [hij, Finset.card_insert_of_notMem]
    omega
  have hsmall (i j : I) (c : I → K)
      (hz : ∀ t, t ≠ i → t ≠ j → c t = 0) (hc : (∑ t, c t • V t) = 0) :
      c = 0 := by
    obtain ⟨t, ht, hi, hj⟩ := hthird i j
    obtain ⟨k, hk⟩ := (hrel c).mp hc
    have hzero : k * l t = 0 := (congrFun hk t).trans (hz t hi hj)
    have hkzero := (mul_eq_zero.mp hzero).resolve_right ((hsupp t).2 ht)
    rw [← hk, hkzero, zero_smul]
  have hsingle (i : I) (a : K) :
      (∑ t, (Pi.single i a : I → K) t • V t) = a • V i := by
    simp [Pi.single_apply, ite_smul]
  have hV (i : I) : V i ≠ 0 := by
    intro hi
    have he : (Pi.single i (1 : K) : I → K) = 0 := by
      apply hsmall i i
      · intro t ht _
        simp [Pi.single_apply, ht]
      · rw [hsingle, hi, smul_zero]
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun he i)
  have hpure_unique (D : Mat K) (i j : I)
      (hi : ∃ a : K, V i = a • D) (hj : ∃ b : K, V j = b • D) : i = j := by
    by_contra hij
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    have hbne : b ≠ 0 := fun h => hV j (by rw [hb, h, zero_smul])
    let c : I → K := Pi.single i b - Pi.single j a
    have hc : c = 0 := by
      apply hsmall i j
      · intro t hti htj
        simp [c, Pi.single_apply, hti, htj]
      · simp only [c, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hsingle,
          ha, hb, smul_smul, mul_comm b a, sub_self]
    apply hbne
    simpa [c, Pi.single_apply, hij] using congrFun hc i
  by_contra hn
  let P : I → Prop := fun i => ∃ a : K, V i = a • X
  have hpure (i : I) (hi : i ∈ M) : P i ∨ ∃ b : K, V i = b • Y := by
    have hm : V i ∈ Submodule.span K ({X, Y} : Set (Mat K)) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
    by_cases ha : a = 0
    · right
      exact ⟨b, by simpa [ha] using hab.symm⟩
    · left
      have hb : b = 0 := by
        by_contra hb
        exact hn ⟨i, hi, a, b, ha, hb, hab.symm⟩
      exact ⟨a, by simpa [hb] using hab.symm⟩
  have hP : (M.filter P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hpure_unique X i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hN : (M.filter fun i => ¬ P i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hiM, hiP⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjM, hjP⟩ := Finset.mem_filter.mp hj
    exact hpure_unique Y i j ((hpure i hiM).resolve_left hiP) ((hpure j hjM).resolve_left hjP)
  have hsum := Finset.card_filter_add_card_filter_not (s := M) (p := P)
  omega

#print axioms mixed_complement_choice

end R21.Outside

