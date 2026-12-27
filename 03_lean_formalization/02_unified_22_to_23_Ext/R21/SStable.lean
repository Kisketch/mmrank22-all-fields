import R21.SNoDouble

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2

theorem bounded_piece {K I Y : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] (a : I → Y →ₗ[K] K) (N : Submodule K (I → K))
    (m : ℕ)
    (hproj : ∀ i v, v ∈ N → cut a ⊤ i v ∈ N)
    (hdim : ∀ i, finrank K ↥(N ⊓ supportedOn (stableGroup a i)) ≤ 1)
    (R : Finset I)
    (hclosed : ∀ i ∈ R, ∀ j, a j = a i → j ∈ R)
    (hcost : ∀ i ∈ R, (N ⊓ supportedOn (stableGroup a i)) ≠ ⊥ →
      m ≤ (stableGroup a i).card) :
    m * finrank K ↥(N ⊓ supportedOn R) ≤ R.card := by
  classical
  have aux (n : ℕ) : ∀ s : Finset I, s.card = n → s ⊆ R →
      (∀ i ∈ s, ∀ j, a j = a i → j ∈ s) →
      m * finrank K ↥(N ⊓ supportedOn s) ≤ s.card := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hs hsR hclosed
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
      have hT : m * finrank K T ≤ t.card := ih t.card htlt t rfl (Finset.sdiff_subset.trans hsR) htclosed
      have hG : m ≤ g.card := hcost i (hsR his) hgne
      calc
        m * finrank K P ≤ m * (finrank K T + 1) := Nat.mul_le_mul_left m hle
        _ = m * finrank K T + m := by rw [Nat.mul_succ]
        _ ≤ t.card + g.card := Nat.add_le_add hT hG
        _ = s.card := hcard
  exact aux R.card R rfl (Finset.Subset.refl R) hclosed

namespace Frame
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W} (f : Frame d)

theorem exclude [Infinite K] (hfar : Far (U := U) f.x) : False := by
  have hproj := f.stable hfar
  have hdim := f.local_one
  have h4 := f.DN
  have hc : Fintype.card d.J = 14 := (Fintype.card_coe d.J).trans d.size
  by_cases hex : ∃ i, f.D i ≠ ⊥ ∧ (f.g i).card ≤ 3
  · obtain ⟨i,hi,hs⟩ := hex
    let R := (f.g i)ᶜ
    have hsmall := (f.local_price i hi).1
    have hR : R.card ≤ 11 := by
      unfold R
      rw [Finset.card_compl,hc]
      omega
    have hcl : ∀ j ∈ R, ∀ k, f.a k = f.a j → k ∈ R := by
      intro j hj k he
      apply Finset.mem_compl.mpr
      intro hk
      exact Finset.mem_compl.mp hj ((mem_stableGroup _ _ _).mpr
        (he.symm.trans ((mem_stableGroup _ _ _).mp hk)))
    have hp (j) (hj : j ∈ R) (hn : f.D j ≠ ⊥) : 4 ≤ (f.g j).card := by
      by_contra! hlt
      exact Finset.mem_compl.mp hj ((mem_stableGroup _ _ _).mpr (f.small_unique i j hi hn hs (by omega)))
    have hu := bounded_piece f.a f.N 4 hproj hdim R hcl hp
    let T := f.N ⊓ supportedOn R
    have hsub : f.N ≤ f.D i ⊔ T := by
      intro w hw
      refine Submodule.mem_sup.mpr
        ⟨block f.a i w,⟨hproj i w hw,f.block_mem _ _⟩,w - block f.a i w,?_,by abel⟩
      refine ⟨f.N.sub_mem hw (hproj i w hw),?_⟩
      intro j hj
      have hj' : j ∈ f.g i := by simpa [R] using hj
      change w j - cut f.a ⊤ i w j = 0
      rw [stable_cut_apply,ite_eq_left hj',sub_self]
    have hle := Submodule.finrank_mono hsub
    have he := Submodule.finrank_sup_add_finrank_inf_eq (f.D i) T
    have hn := hdim i
    change 4 * finrank K T ≤ R.card at hu
    omega
  · have hp (i) (hn : f.D i ≠ ⊥) : 4 ≤ (f.g i).card := by
      by_contra! hlt
      exact hex ⟨i,hn,by omega⟩
    have hu := stable_label_budget f.a f.N 4 hproj hdim hp
    rw [h4,hc] at hu
    omega

end Frame
end R21.S2
