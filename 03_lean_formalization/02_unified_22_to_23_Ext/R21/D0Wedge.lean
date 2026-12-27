import R21.D0Limits

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I]

theorem alt_reduce (M : Submodule K (Vec K × Vec K)) (a b : Vec K × Vec K)
    (ha : a.1 ≠ 0) (ha' : a.2 ≠ 0) (hb : b.1 ∉ K ∙ a.1) (hb' : b.2 ∉ K ∙ a.2)
    (h : ∀ c ∈ M, alternateMap b c ∈ M.map (alternateMap a)) :
    finrank K M ≤ 2 := by
  obtain ⟨v, hv, hvb⟩ := separate ha' hb'
  obtain ⟨u, hu, hub⟩ := separate ha hb
  have key (c : Vec K × Vec K) (hc : c ∈ M) : c.1 ⬝ᵥ u = v ⬝ᵥ c.2 := by
    obtain ⟨w, _, hw⟩ := h c hc
    change vecMulVec w.2 a.1 - vecMulVec a.2 w.1 =
      vecMulVec c.2 b.1 - vecMulVec b.2 c.1 at hw
    have h1 := congrArg (fun X : Mat K => v ᵥ* X) hw
    simp only [vecMul_sub, vecMul_vecMulVec, dotProduct_comm v a.2, dotProduct_comm v b.2,
      hv, hvb, zero_smul, one_smul, sub_zero] at h1
    have he : c.1 = (v ⬝ᵥ c.2) • b.1 - (v ⬝ᵥ w.2) • a.1 := by
      rw [h1, sub_sub_cancel]
    rw [he, sub_dotProduct, smul_dotProduct, smul_dotProduct, hub, hu]
    simp
  have hl : M ≤ K ∙ b ⊔ K ∙ a := by
    intro c hc
    obtain ⟨w, hwM, hw⟩ := h c hc
    change vecMulVec w.2 a.1 - vecMulVec a.2 w.1 =
      vecMulVec c.2 b.1 - vecMulVec b.2 c.1 at hw
    have h1 := congrArg (fun X : Mat K => v ᵥ* X) hw
    have h2 := congrArg (fun X : Mat K => X *ᵥ u) hw
    simp only [vecMul_sub, vecMul_vecMulVec, dotProduct_comm v a.2, dotProduct_comm v b.2,
      hv, hvb, zero_smul, one_smul, sub_zero] at h1
    simp only [sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hu, hub, zero_smul, one_smul,
      zero_sub] at h2
    have he : c.1 = (v ⬝ᵥ c.2) • b.1 - (v ⬝ᵥ w.2) • a.1 := by
      rw [h1, sub_sub_cancel]
    have ht : c.1 ⬝ᵥ u = v ⬝ᵥ c.2 := by
      rw [he, sub_dotProduct, smul_dotProduct, smul_dotProduct, hub, hu]
      simp
    rw [ht, key w hwM] at h2
    refine Submodule.mem_sup.mpr ⟨(v ⬝ᵥ c.2) • b, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
      (-(v ⬝ᵥ w.2)) • a, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
    apply Prod.ext
    · change (v ⬝ᵥ c.2) • b.1 + (-(v ⬝ᵥ w.2)) • a.1 = c.1
      rw [neg_smul, ← sub_eq_add_neg, ← he]
    · change (v ⬝ᵥ c.2) • b.2 + (-(v ⬝ᵥ w.2)) • a.2 = c.2
      rw [neg_smul, add_comm]
      exact (eq_add_of_sub_eq h2.symm).symm
  have hi := (Submodule.finrank_mono hl).trans (one_more _ _)
  rw [finrank_span_singleton (show a ≠ 0 from fun hz => ha (congrArg Prod.fst hz))] at hi
  exact hi

variable {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem projection_three (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard ≤ 3) :
    finrank K (p.projection e x y).range ≤ 3 := by
  classical
  by_contra hn
  have hk := p.pure_pos e len allY x y hx
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := Vec K × Vec K) (p.projection e x y)
  have hm : 5 ≤ finrank K (p.matching e x y) := by omega
  let M := (p.projection e x y).range
  obtain ⟨a, ha, ha1, ha2⟩ := p.mixed e len allY x y hx hy
  obtain ⟨b, hb1, hb2⟩ : ∃ b ∈ M, b.1 ∉ K ∙ a.1 ∧ b.2 ∉ K ∙ a.2 := by
    obtain ⟨u, hu, hu'⟩ := p.first_free e len allY x y hx hm a.1
    obtain ⟨v, hv, hv'⟩ := p.second_free e len allY x y hy hm a.2
    by_cases h1 : u.2 ∈ K ∙ a.2
    · by_cases h2 : v.1 ∈ K ∙ a.1
      · refine ⟨u + v, M.add_mem hu hv, ?_, ?_⟩
        · intro h
          exact hu' (by simpa using (K ∙ a.1).sub_mem (show u.1 + v.1 ∈ K ∙ a.1 from h) h2)
        · intro h
          exact hv' (by simpa using (K ∙ a.2).sub_mem (show u.2 + v.2 ∈ K ∙ a.2 from h) h1)
      · exact ⟨v, hv, h2, hv'⟩
    · exact ⟨u, hu, hu', h1⟩
  let f := alternateMap a
  have hl : M.map f ≤ p.image p.dark := by
    rintro _ ⟨b, hb, rfl⟩
    exact p.alternating e x y hx hy a b ha hb
  have h1 := (Submodule.finrank_mono hl).trans ((p.image_le _).trans hd)
  have h2 := Submodule.finrank_mono ((show M ⊓ f.ker ≤ f.ker from inf_le_right).trans
    (alternate_line a ha1 ha2))
  rw [finrank_span_singleton (show a ≠ 0 from fun h => ha1 (congrArg Prod.fst h))] at h2
  have ht := (f.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq M, Submodule.map_comap_subtype] at ht
  have heq : M.map f = p.image p.dark := by
    apply Submodule.eq_of_le_of_finrank_eq hl
    have hu := (p.image_le p.dark).trans hd
    change ¬ finrank K M ≤ 3 at hn
    have hf := Submodule.finrank_mono hl
    omega
  apply hn
  apply Nat.le_trans _ (show 2 ≤ 3 from by decide)
  apply alt_reduce M a b ha1 ha2 hb2.1 hb2.2
  intro c hc
  rw [heq]
  exact p.alternating e x y hx hy b c hb1 hc

end Kernel21.D0.Pair