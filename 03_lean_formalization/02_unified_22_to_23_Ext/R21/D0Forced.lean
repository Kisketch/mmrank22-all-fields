import R21.D0Partition

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def activeX : Set p.J := {i | ∃ x, p.readU p.q x i ≠ 0}

theorem activeX_lower (len : Fintype.card I = 21) (allY : EveryY K I) :
    11 ≤ p.activeX.ncard := by
  classical
  have hsub : Subtype.val '' p.activeXᶜ ∪ p.H ⊆
      {i | ∀ v, trace (d.rotate.reflect.V i * vecMulVec v p.q) = 0} := by
    rintro i (⟨j, hj, rfl⟩ | hi) v
    · change trace ((d.U j.val)ᵀ * vecMulVec v p.q) = 0
      rw [trace_flip]
      exact Classical.byContradiction fun hn => hj ⟨v, hn⟩
    · change trace ((d.U i)ᵀ * vecMulVec v p.q) = 0
      rw [trace_flip]
      exact p.vanishH hi _ _ p.orth
  have hm := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (allY _ _ p.hq)
  have hd : Disjoint (Subtype.val '' p.activeXᶜ) p.H := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ hi
    exact i.property (Or.inr hi)
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective, show p.H.ncard = 3 from p.right] at hm
  have hc := p.activeX.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hc
  omega

theorem pure_group (s : Set p.J) (h : p.faithful e) (hk : finrank K (p.motion e s).ker = 1) :
    ∃ w ∈ (p.readULin p.q).range, (∃ i ∈ p.activeY, w i ≠ 0) ∧
      ∀ i ∈ p.activeY, i ∉ s → w i = 0 := by
  classical
  have hn : (p.motion e s).ker ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hk
    omega
  obtain ⟨w, hw, hw0⟩ := (p.motion e s).ker.ne_bot_iff.mp hn
  obtain ⟨hm, hz⟩ := mem_coordinateSection.mp w.property
  have h0 : p.parameter e w.val = 0 := hw
  obtain ⟨x, hx⟩ := p.expandE e hm
  have z : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
  rw [h0, z, add_zero] at hx
  refine ⟨w.val, ⟨x, hx.symm⟩, ?_, ?_⟩
  · by_contra! hh
    exact hw0 (Subtype.ext (h w.val hm hh))
  · intro i hi hs
    exact hz i (fun h' => h'.elim (fun h'' => h'' hi) hs)

theorem no_faithful (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (dark2 : 2 ≤ p.dark.ncard) (cap : WPlanes d) (allY : EveryY K I)
    (a : Vec K) (ha : p.sees a) : ¬ p.faithful e := by
  classical
  intro h
  obtain ⟨b, hb⟩ := p.dir_exists len holes a ha
  obtain ⟨c, f, hd, hc, hf⟩ := p.two_heavy e len holes dark2 h cap allY a ha b hb
  let s := p.groupY a b c
  let t := p.groupY a b f
  obtain ⟨x, hx, ⟨i, hi, hxi⟩, hxs⟩ := p.pure_group e s h hc.2.2
  obtain ⟨y, hy, ⟨j, hj, hyj⟩, hyt⟩ := p.pure_group e t h hf.2.2
  have his : i ∈ s := Classical.byContradiction fun hn => hxi (hxs i hi hn)
  have hyi : y i = 0 := hyt i hi (Set.disjoint_left.mp hd his)
  have hy0 : y ≠ 0 := fun he => hyj (congrFun he j)
  have hxy : x ∉ K ∙ y := by
    intro hm
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hm
    apply hxi
    rw [← hk, Pi.smul_apply, hyi, smul_zero]
  have heq : K ∙ x ⊔ K ∙ y = (p.readULin p.q).range := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
      exact ⟨hx, hy⟩
    · rw [line_sum _ hxy, finrank_span_singleton hy0, p.rankX len]
  have hsub : p.activeX ⊆ p.singleX ∪ (s ∪ t) := by
    rintro k ⟨u, hu⟩
    by_cases hk : k ∈ p.activeY
    · right
      by_contra hn
      have hz : p.readULin p.q u ∈ (LinearMap.proj k : (p.J → K) →ₗ[K] K).ker := by
        have hm : (p.readULin p.q).range ≤ (LinearMap.proj k : (p.J → K) →ₗ[K] K).ker := by
          rw [← heq, sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
          exact ⟨hxs k hk (fun h' => hn (Or.inl h')), hyt k hk (fun h' => hn (Or.inr h'))⟩
        exact hm ⟨u, rfl⟩
      exact hu hz
    · exact Or.inl ⟨⟨u, hu⟩, hk⟩
  have hcard := (p.activeX_lower len allY).trans ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Set.ncard_union_le _ _))
  have hs : s.ncard = 4 := hc.1
  have ht : t.ncard = 4 := hf.1
  have hj' : Disjoint s t := hd
  rw [Set.ncard_union_eq hj' (Set.toFinite _) (Set.toFinite _), hs, ht] at hcard
  have hsing := p.single_add
  omega

end Kernel21.D0.Pair