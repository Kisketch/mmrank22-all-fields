import R21.D0Shear

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

def directions (a b : Vec K) := b ∉ (K ∙ a ⊔ K ∙ p.z : Submodule K (Vec K))

theorem dir_diff {a b : Vec K} (hb : p.directions a b) (c : K) : b - c • a ∉ K ∙ p.z := by
  intro h
  apply hb
  exact Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self a),
    _, h, by rw [add_comm, sub_add_cancel]⟩

theorem a_free (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (a : Vec K) (ha : p.sees a) : a ∉ K ∙ p.z := by
  classical
  have hcard := p.activeY.ncard_add_ncard_compl
  rw [holes, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hcard
  obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (show p.activeY.ncard ≠ 0 by omega)
  intro hm
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hm
  apply ha i hi
  have hz : p.readVLin p.r p.z i = 0 := by
    change trace (d.V i.val * vecMulVec p.z p.r) = 0
    by_contra hn
    exact i.property (Or.inr hn)
  change p.readVLin p.r (s • p.z) i = 0
  rw [map_smul, Pi.smul_apply, hz, smul_zero]

theorem dir_exists (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (a : Vec K) (ha : p.sees a) : ∃ b, p.directions a b := by
  let P : Submodule K (Vec K) := K ∙ a ⊔ K ∙ p.z
  have hr : finrank K P = 2 := by
    unfold P
    rw [line_sum _ (p.a_free len holes a ha), finrank_span_singleton p.hz]
  by_contra hn
  have he : P = ⊤ := top_unique (fun b _ => Classical.byContradiction fun hb => hn ⟨b, hb⟩)
  rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
  omega

theorem same_direction (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (a : Vec K) (ha : p.sees a) (b : Vec K) (hb : p.directions a b) (c : K)
    {i j : p.J} (hi : i ∈ p.groupY a b c) (hj : j ∈ p.groupY a b c) :
    ∃ t : K, ∀ v, p.readV p.r v i = t * p.readV p.r v j := by
  classical
  let t := p.readV p.r a i / p.readV p.r a j
  let P : Submodule K (Vec K) :=
    ((LinearMap.proj i).comp (p.readVLin p.r) -
      t • (LinearMap.proj j).comp (p.readVLin p.r)).ker
  have mem (x : Vec K) : x ∈ P ↔ p.readV p.r x i = t * p.readV p.r x j := by
    rw [← sub_eq_zero]
    exact LinearMap.mem_ker
  have hA := (mem a).mpr (div_mul_cancel₀ (p.readV p.r a i) (ha _ hj.1)).symm
  have hZ : p.z ∈ P := by
    have hz (k : p.J) : p.readV p.r p.z k = 0 := by
      by_contra hn
      exact k.property (Or.inr hn)
    rw [mem, hz, hz, mul_zero]
  have hB : b ∈ P := by
    have eq (k : p.J) (hk : k ∈ p.groupY a b c) :
        p.readV p.r b k = c * p.readV p.r a k :=
      (div_eq_iff (ha k hk.1)).mp hk.2
    rw [mem, eq _ hi, eq _ hj, (mem a).mp hA, mul_left_comm]
  let Z : Submodule K (Vec K) := K ∙ b ⊔ (K ∙ a ⊔ K ∙ p.z)
  have hZ' : Z ≤ P := by
    unfold Z
    rw [sup_le_iff, sup_le_iff, Submodule.span_singleton_le_iff_mem,
      Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
    exact ⟨hB, hA, hZ⟩
  have ht : Z = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    unfold Z
    rw [line_sum _ hb, line_sum _ (p.a_free len holes a ha), finrank_span_singleton p.hz,
      finrank_top, Module.finrank_pi, Fintype.card_fin]
  rw [ht] at hZ'
  exact ⟨t, fun v => (mem v).mp (hZ' Submodule.mem_top)⟩

theorem group_pair (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (cap : EveryY K I) (a : Vec K) (ha : p.sees a) (b : Vec K) (hb : p.directions a b)
    (c : K) (hr : finrank K (p.image (p.groupY a b c)) ≤ 1) :
    (p.groupY a b c).ncard ≤ 1 := by
  classical
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  intro i hi j hj
  by_contra hn
  have no (i j : p.J) (hi : i ∈ p.groupY a b c) (hj : j ∈ p.groupY a b c) (hne : i ≠ j) :
      d.W i.val ∉ K ∙ d.W j.val := by
    intro h
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨t, ht⟩ := p.same_direction len holes a ha b hb c hi hj
    exact p.no_proportional cap holes i j hi.1 hne k t hk.symm ht
  have hx := no i j hi hj hn
  have hy := no j i hj hi (Ne.symm hn)
  have hz : d.W j.val ≠ 0 := by intro h; apply hy; rw [h]; exact Submodule.zero_mem _
  have hl : (K ∙ d.W i.val ⊔ K ∙ d.W j.val : Submodule K (Mat K)) ≤
      p.image (p.groupY a b c) := by
    rw [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
    exact ⟨p.memImage _ _ hi, p.memImage _ _ hj⟩
  have hm := (Submodule.finrank_mono hl).trans hr
  rw [line_sum _ hx, finrank_span_singleton hz] at hm
  omega

end Kernel21.D0.Pair