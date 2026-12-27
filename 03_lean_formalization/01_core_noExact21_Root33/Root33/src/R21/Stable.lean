import R21.ExteriorSplit

set_option autoImplicit false

open Module
open scoped Classical

namespace R21.Split

def supportedOn {K I : Type*} [Field K] (s : Finset I) : Submodule K (I → K) where
  carrier := {v | ∀ j ∉ s, v j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw j hj
    simp only [Pi.add_apply, hv j hj, hw j hj, add_zero]
  smul_mem' := by
    intro c v hv j hj
    simp only [Pi.smul_apply, hv j hj, smul_zero]

noncomputable def stableGroup {K I Y : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] (a : I → Y →ₗ[K] K) (i : I) : Finset I :=
  Finset.univ.filter (fun j => a j = a i)

theorem mem_stableGroup {K I Y : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] (a : I → Y →ₗ[K] K) (i j : I) :
    j ∈ stableGroup a i ↔ a j = a i := by
  simp [stableGroup]

theorem stable_cut_apply {K I Y : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] (a : I → Y →ₗ[K] K) (i j : I) (v : I → K) :
    cut a ⊤ i v j = if j ∈ stableGroup a i then v j else 0 := by
  have he : (∀ y ∈ (⊤ : Submodule K Y), a j y = a i y) ↔ j ∈ stableGroup a i := by
    rw [mem_stableGroup]
    exact ⟨fun h => LinearMap.ext fun y => h y trivial, fun h _ _ => by rw [h]⟩
  simp only [cut, he]

-- Remove one entire active class. Its complement carries all remaining dimensions.
theorem stable_label_budget {K I Y : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] (a : I → Y →ₗ[K] K) (N : Submodule K (I → K))
    (m : ℕ)
    (hproj : ∀ i v, v ∈ N → cut a ⊤ i v ∈ N)
    (hdim : ∀ i, finrank K ↥(N ⊓ supportedOn (stableGroup a i)) ≤ 1)
    (hcost : ∀ i, (N ⊓ supportedOn (stableGroup a i)) ≠ ⊥ →
      m ≤ (stableGroup a i).card) :
    m * finrank K N ≤ Fintype.card I := by
  classical
  have aux (n : ℕ) : ∀ s : Finset I, s.card = n →
      (∀ i ∈ s, ∀ j, a j = a i → j ∈ s) →
      m * finrank K ↥(N ⊓ supportedOn s) ≤ s.card := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hs hclosed
      let P := N ⊓ supportedOn s
      change m * finrank K P ≤ s.card
      by_cases hp : P = ⊥
      · rw [hp, finrank_bot, mul_zero]; exact Nat.zero_le _
      have hv : ∃ v : I → K, v ∈ P ∧ v ≠ 0 := by
        by_contra! hn
        exact hp (le_antisymm (fun v hv => hn v hv) bot_le)
      obtain ⟨v, hv, hvne⟩ := hv
      have hi : ∃ i, v i ≠ 0 := by
        by_contra! hh
        exact hvne (funext hh)
      obtain ⟨i, hi⟩ := hi
      have his : i ∈ s := by
        by_contra h
        exact hi (hv.2 i h)
      let g := stableGroup a i
      let t := s \ g
      let G := N ⊓ supportedOn g
      let T := N ⊓ supportedOn t
      have hig : i ∈ g := (mem_stableGroup a i i).mpr rfl
      have hgs : g ⊆ s := fun j hj => hclosed i his j ((mem_stableGroup a i j).mp hj)
      have hcard : t.card + g.card = s.card := Finset.card_sdiff_add_card_eq_card hgs
      have hgpos : 0 < g.card := Finset.card_pos.mpr ⟨i, hig⟩
      have htlt : t.card < n := by omega
      have htclosed : ∀ j ∈ t, ∀ k, a k = a j → k ∈ t := by
        intro j hj k hk
        obtain ⟨hjs, hjg⟩ := Finset.mem_sdiff.mp hj
        refine Finset.mem_sdiff.mpr ⟨hclosed j hjs k hk, fun hkg => hjg ?_⟩
        exact (mem_stableGroup a i j).mpr (hk.symm.trans ((mem_stableGroup a i k).mp hkg))
      have hcut (w : I → K) (hw : w ∈ P) : cut a ⊤ i w ∈ G := by
        refine ⟨hproj i w hw.1, ?_⟩
        intro j hj
        rw [stable_cut_apply, ite_eq_right hj]
      have hgne : G ≠ ⊥ := by
        intro he
        have hz : cut a ⊤ i v = 0 := by have hc := hcut v hv; rw [he] at hc; exact hc
        apply hi
        have hzi := congrFun hz i
        rwa [stable_cut_apply, ite_eq_left hig] at hzi
      have hP : P ≤ G ⊔ T := by
        intro w hw
        refine Submodule.mem_sup.mpr ⟨cut a ⊤ i w, hcut w hw, w - cut a ⊤ i w, ?_, ?_⟩
        · refine ⟨N.sub_mem hw.1 (hproj i w hw.1), ?_⟩
          intro j hj
          change w j - cut a ⊤ i w j = 0
          rw [stable_cut_apply]
          by_cases hjg : j ∈ g
          · rw [ite_eq_left hjg, sub_self]
          · have hjs : j ∉ s := fun h => hj (Finset.mem_sdiff.mpr ⟨h, hjg⟩)
            rw [ite_eq_right hjg, hw.2 j hjs, sub_zero]
        · rw [add_comm, sub_add_cancel]
      have hGT := Submodule.finrank_sup_add_finrank_inf_eq G T
      have hle : finrank K P ≤ finrank K T + 1 := by
        have hmono := Submodule.finrank_mono hP
        have hG := hdim i
        change finrank K G ≤ 1 at hG
        omega
      have hT : m * finrank K T ≤ t.card := ih t.card htlt t rfl htclosed
      have hG : m ≤ g.card := hcost i hgne
      calc
        m * finrank K P ≤ m * (finrank K T + 1) := Nat.mul_le_mul_left m hle
        _ = m * finrank K T + m := by rw [Nat.mul_succ]
        _ ≤ t.card + g.card := Nat.add_le_add hT hG
        _ = s.card := hcard
  have htop : supportedOn (Finset.univ : Finset I) = (⊤ : Submodule K (I → K)) := by
    ext v
    change (∀ j ∉ (Finset.univ : Finset I), v j = 0) ↔ v ∈ (⊤ : Submodule K (I → K))
    simp
  have hf := 
    aux (Finset.univ : Finset I).card Finset.univ rfl (fun _ _ _ _ => Finset.mem_univ _)
  rw [htop, inf_top_eq, Finset.card_univ] at hf
  exact hf

theorem stable_joint_excluded {K I Y V : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
    (a : I → Y →ₗ[K] K) (B : (I → K) →ₗ[K] V)
    (hlabels : Fintype.card I = 14)
    (hproj : ∀ i v, v ∈ joint a B → cut a ⊤ i v ∈ joint a B)
    (hdim : ∀ i, finrank K ↥(joint a B ⊓ supportedOn (stableGroup a i)) ≤ 1)
    (hcases :
      (finrank K (joint a B) = 4 ∧ ∀ i,
        (joint a B ⊓ supportedOn (stableGroup a i)) ≠ ⊥ → 4 ≤ (stableGroup a i).card) ∨
      (finrank K (joint a B) = 5 ∧ ∀ i,
        (joint a B ⊓ supportedOn (stableGroup a i)) ≠ ⊥ → 3 ≤ (stableGroup a i).card)) :
    False := by
  rcases hcases with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · have h := stable_label_budget a (joint a B) 4 hproj hdim hc
    rw [hr, hlabels] at h
    omega
  · have h := stable_label_budget a (joint a B) 3 hproj hdim hc
    rw [hr, hlabels] at h
    omega

#print axioms stable_label_budget
#print axioms stable_joint_excluded
end R21.Split

