import R21.D0Common
import R21.D0Zero
import R21.D0Joint

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def outside (f : p.J → K) (c : K) : Set p.J := p.darkᶜ ∩ {i | f i ≠ c}
def inside (f : p.J → K) (c : K) : Set p.J := p.darkᶜ ∩ {i | f i = c}

theorem dark_vanish (x y : Vec K) (h : (p.difference e x y).range = p.synth.ker) :
    ∀ z ∈ p.synth.ker, ∀ i ∈ p.dark, z i = 0 := by
  intro z hz i hi
  rw [← h] at hz
  obtain ⟨w, rfl⟩ := hz
  change w.1.val i * p.readV p.r y i - p.readU p.q x i * w.2.val i = 0
  rw [hi.1 x, p.invisible hi.2 y, mul_zero, zero_mul, sub_self]

theorem nondark (len : Fintype.card I = 21)
    (hz : ∀ z ∈ p.synth.ker, ∀ i ∈ p.dark, z i = 0) :
    finrank K (p.image p.darkᶜ) + p.dark.ncard = 9 := by
  classical
  have he : coordinateSection K p.synth.ker p.darkᶜ = p.synth.ker := by
    apply le_antisymm inf_le_left
    intro z h
    exact mem_coordinateSection.mpr ⟨h, fun i hi => hz z h i (by simpa using hi)⟩
  have ha := p.card_rel p.darkᶜ
  rw [he, p.rank_kernel len] at ha
  have hc := p.dark.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hc
  omega

theorem spectral_budget (len : Fintype.card I = 21) (f : p.J → K) (c : K)
    (hz : ∀ z ∈ p.synth.ker, ∀ i ∈ p.dark, z i = 0)
    (hp : ∀ z ∈ p.synth.ker, coordinateProjection K {i | f i = c} z ∈ p.synth.ker) :
    finrank K (p.image (p.inside f c)) + finrank K (p.image (p.outside f c)) +
      p.dark.ncard ≤ 9 := by
  classical
  have hd : Disjoint (p.image (p.inside f c)) (p.image (p.outside f c)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
    have hk : w - v ∈ p.synth.ker := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
    have heq : coordinateProjection K {i | f i = c} (w - v) = w := by
      ext i
      by_cases hi : f i = c
      · have h0 := (mem_coordinateSection.mp hv).2 i (fun h => h.2 hi)
        simp [hi, h0]
      · have h0 := (mem_coordinateSection.mp hw).2 i (fun h => hi h.2)
        simp [hi, h0]
    rw [← heq]
    exact LinearMap.mem_ker.mp (hp _ hk)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (p.image (p.inside f c)) (p.image (p.outside f c))
  rw [hd.eq_bot, finrank_bot, add_zero] at he
  rw [← he, ← p.nondark len hz]
  apply Nat.add_le_add_right
  exact Submodule.finrank_mono (sup_le (p.block_mono Set.inter_subset_left)
    (p.block_mono Set.inter_subset_left))

theorem ratio_words (len : Fintype.card I = 21) (allY : EveryY K I) (hd : 1 ≤ p.dark.ncard)
    (x y u v : Vec K) (f : p.J → K) (hy : p.sees y)
    (hn : p.readU p.q u ∉ K ∙ p.readU p.q x)
    (hf : f * p.readU p.q x = p.readU p.q u) (hg : f * p.readV p.r y = p.readV p.r v)
    (c : K) :
    (u - c • x ∉ K ∙ p.a) ∧ (v - c • y ∉ K ∙ p.z) ∧
      (∀ i, p.readU p.q (u - c • x) i ≠ 0 → i ∈ p.outside f c) ∧
      (∀ i, p.readV p.r (v - c • y) i ≠ 0 → i ∈ p.outside f c) := by
  classical
  have hX (i : p.J) : p.readU p.q (u - c • x) i = (f i - c) * p.readU p.q x i := by
    change p.readULin p.q (u - c • x) i = _
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul]
    change p.readU p.q u i - _ = _
    rw [← hf, Pi.mul_apply]
    rfl
  have hY (i : p.J) : p.readV p.r (v - c • y) i = (f i - c) * p.readV p.r y i := by
    change p.readVLin p.r (v - c • y) i = _
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul]
    change p.readV p.r v i - _ = _
    rw [← hg, Pi.mul_apply]
    rfl
  have hu : u - c • x ∉ K ∙ p.a := by
    rw [← p.kerX len, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
    exact fun he => hn (Submodule.mem_span_singleton.mpr ⟨c, he.symm⟩)
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro hv
    rw [← p.kerY len, LinearMap.mem_ker] at hv
    have hs : p.DX (u - c • x) ⊆ p.ZY := by
      intro i hi
      let j : p.J := ⟨i, hi.1⟩
      refine ⟨hi.1, ?_⟩
      intro v'
      by_contra h
      have hj := hy j ⟨v', h⟩
      have hz : p.readV p.r (v - c • y) j = 0 := congrFun hv j
      rw [hY] at hz
      exact hi.2 ((hX j).trans (by rw [(mul_eq_zero.mp hz).resolve_right hj, zero_mul]))
    obtain ⟨k, hk⟩ := Set.nonempty_of_ncard_ne_zero (show p.dark.ncard ≠ 0 by omega)
    have hlt : p.DX (u - c • x) ⊂ p.ZY := by
      refine ⟨hs, fun h => ?_⟩
      have hj : k.val ∈ p.ZY := ⟨k.property, p.invisible hk.2⟩
      exact (h hj).2 (hk.1 _)
    have h1 := Set.ncard_lt_ncard hlt (Set.toFinite _)
    have h2 := p.count_DX len _ hu
    rw [p.count_Y] at h1
    have h3 := p.holes_le_four allY
    omega
  · intro i hi
    exact ⟨fun h => hi (h.1 _), fun h => hi (by rw [hX, h, sub_self, zero_mul])⟩
  · intro i hi
    exact ⟨fun h => hi (p.invisible h.2 _), fun h => hi (by rw [hY, h, sub_self, zero_mul])⟩

theorem level_bound (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y u v : Vec K) (f : p.J → K) (hy : p.sees y) (hd : 1 ≤ p.dark.ncard)
    (hn : p.readU p.q u ∉ K ∙ p.readU p.q x)
    (hf : f * p.readU p.q x = p.readU p.q u) (hg : f * p.readV p.r y = p.readV p.r v)
    (hz : ∀ z ∈ p.synth.ker, ∀ i ∈ p.dark, z i = 0)
    (hp : ∀ c : K, ∀ z ∈ p.synth.ker, coordinateProjection K {i | f i = c} z ∈ p.synth.ker)
    (c : K) : finrank K (p.image (p.inside f c)) + p.dark.ncard ≤ 5 := by
  obtain ⟨hu, hv, h1, h2⟩ := p.ratio_words len allY hd x y u v f hy hn hf hg c
  have hj := p.joint_lower (p.outside f c) _ _ hu hv h1 h2
  have hb := p.spectral_budget len f c hz (hp c)
  omega

end Kernel21.D0.Pair