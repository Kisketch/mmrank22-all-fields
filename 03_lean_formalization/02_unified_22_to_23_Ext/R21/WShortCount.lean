import R21.WDistinct
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {f : Frame d η}
namespace OneCase
variable (p : OneCase f)

theorem dis {a b : K} (hne : a ≠ b) : Disjoint (p.group a) (p.group b) :=
  Set.disjoint_left.mpr (fun _ ha hb => hne (ha.2.symm.trans hb.2))

theorem total {q : ℕ} (a : Fin q → K) (ha : Function.Injective a) :
    (∑ j, (p.group (a j)).ncard) + p.O.ncard ≤ f.J.ncard := by
  let F : Fin q → Finset (Fin 21) := fun j => (p.group (a j)).toFinset
  have hd : (↑(Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint F := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro l hi hj
    exact Set.disjoint_left.mp (p.dis (show a i ≠ a j from fun he => h (ha he)))
      (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
  let G := Finset.univ.biUnion F
  have hg : G.card = ∑ j, (p.group (a j)).ncard := by
    unfold G
    rw [Finset.card_biUnion hd]
    simp only [F,Set.toFinset_card,Set.fintypeCard_eq_ncard]
  have hsub : G ⊆ p.T.toFinset := by
    intro l hl
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hl
    exact Set.mem_toFinset.mpr (Set.mem_toFinset.mp h).1
  have hle := Finset.card_le_card hsub
  rw [hg,Set.toFinset_card,Set.fintypeCard_eq_ncard] at hle
  have he : p.T.ncard + p.O.ncard = f.J.ncard := by
    unfold T
    exact Set.ncard_sdiff_add_ncard_of_subset p.inside
  exact (Nat.add_le_add_right hle _).trans he.le

theorem roots [IsAlgClosed K] :
    ∃ (a : Fin (finrank K f.S) → K) (v : Fin (finrank K f.S) → Word K),
      Function.Injective a ∧ ∀ j, p.Root (a j) (v j) ∧ v j ≠ 0 := by
  obtain ⟨a,v,h,hi⟩ := p.family
  refine ⟨a,v,?_,fun j => ⟨h j,hi.ne_zero j⟩⟩
  intro i j he
  by_contra hn
  have hj : p.Root (a i) (v j) := he.symm ▸ h j
  have hs := p.node_unique (h i) hj (hi.ne_zero i)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hs
  let e := fun k => (if k = i then c else 0) - (if k = j then (1:K) else 0)
  have he' : ∑ k, e k • v k = 0 := by
    simp [e,sub_smul,Finset.sum_sub_distrib,ite_smul,hc]
  have hh := Fintype.linearIndependent_iff.mp hi e he' j
  simp [e,Ne.symm hn] at hh
theorem short_exists [IsAlgClosed K] :
    ∃ a v, p.Root a v ∧ v ≠ 0 ∧ (p.group a).ncard = 2 ∧
      (p.O.ncard = 4 → ∃ b w, a ≠ b ∧ p.Root b w ∧ w ≠ 0 ∧ (p.group b).ncard = 2) := by
  obtain ⟨a,v,ha,hv⟩ := p.roots
  let q := finrank K f.S
  let c := fun j : Fin q => (p.group (a j)).ncard
  have htot : (∑ j, c j) + p.O.ncard ≤ 3 * q + 2 := (p.total a ha).trans f.card
  have hlo (j) : 2 ≤ c j := p.at_least_two (hv j).1 (hv j).2
  have h3 := p.count.1
  have hex : ∃ j, c j = 2 := by
    by_contra! ht
    have hu : (∑ _ : Fin q, 3) ≤ ∑ j, c j :=
      Finset.sum_le_sum (fun j _ => by have := ht j;have := hlo j;omega)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hu
    omega
  obtain ⟨j,hj⟩ := hex
  refine ⟨a j,v j,(hv j).1,(hv j).2,hj,?_⟩
  intro h4
  by_contra! ht
  have hu : (∑ _ ∈ Finset.univ.erase j, 3) ≤ ∑ k ∈ Finset.univ.erase j, c k := by
    apply Finset.sum_le_sum
    intro k hk
    have hne : a j ≠ a k := fun h => (Finset.mem_erase.mp hk).1 (ha h).symm
    have hc : c k ≠ 2 := ht (a k) (v k) hne (hv k).1 (hv k).2
    have := hlo k
    omega
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at hu
  have hh := Finset.sum_erase_add _ c (Finset.mem_univ j)
  omega

end OneCase
end R21.W
