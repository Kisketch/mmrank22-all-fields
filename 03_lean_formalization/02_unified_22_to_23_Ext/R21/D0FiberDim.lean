import R21.D0Pure

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem block_card (s : Set p.J) : finrank K (p.block s) = s.ncard := by
  classical
  have ht := finrank_coordinateSection_add_compl (⊤ : Submodule K (p.J → K)) s
    (fun _ _ => Submodule.mem_top)
  rw [finrank_top, Module.finrank_pi] at ht
  have hc := s.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at hc
  have h1 := section_bound (K := K) s
  have h2 := section_bound (K := K) sᶜ
  unfold block
  omega

theorem card_rel (s : Set p.J) :
    finrank K (p.image s) + finrank K (coordinateSection K p.synth.ker s) = s.ncard := by
  classical
  have h := (p.synth.domRestrict (p.block s)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, p.block_card,
    ← Submodule.finrank_map_subtype_eq (p.block s), Submodule.map_comap_subtype] at h
  have he : p.block s ⊓ p.synth.ker = coordinateSection K p.synth.ker s := by
    unfold block coordinateSection
    rw [top_inf_eq, inf_comm]
  rw [he] at h
  exact h

theorem local_iso (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (s : Set p.J) (hs : s ⊆ p.activeY) :
    finrank K (coordinateSection K p.synth.ker s) = finrank K (p.localE e s) := by
  classical
  let f := LinearMap.mulLeft K (p.readV p.r a)
  have hi : Function.Injective (f.domRestrict (p.localE e s)) := by
    intro w w' he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ ((p.spaceE e).sub_mem (mem_coordinateSection.mp w.property).1
      (mem_coordinateSection.mp w'.property).1)
    intro i hi
    exact sub_eq_zero.mpr (mul_left_cancel₀ (ha i hi) (congrFun he i))
  have him : (p.localE e s).map f = coordinateSection K p.synth.ker s := by
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hm, hz⟩ := mem_coordinateSection.mp hw
      apply mem_coordinateSection.mpr
      refine ⟨(mem_coordinateSection.mp (p.relation_product e a w hm)).1, ?_⟩
      intro i hn
      change p.readV p.r a i * w i = 0
      by_cases hy : i ∈ p.activeY
      · rw [hz i (fun h' => h'.elim (fun h0 => h0 hy) hn), mul_zero]
      · have h0 : p.readV p.r a i = 0 := Classical.byContradiction (fun hn' => hy ⟨a, hn'⟩)
        rw [h0, zero_mul]
    · intro x hx
      obtain ⟨hm, hz⟩ := mem_coordinateSection.mp hx
      have hr : x ∈ p.relationsY := mem_coordinateSection.mpr
        ⟨hm, fun i hn => hz i (fun hi' => hn (hs hi'))⟩
      rw [← p.relations_eq e len holes h a ha] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      refine ⟨w, mem_coordinateSection.mpr ⟨hw, ?_⟩, rfl⟩
      intro i hn
      have hy : i ∈ p.activeY := Classical.byContradiction (fun hn' => hn (Or.inl hn'))
      have he : p.readV p.r a i * w i = 0 := hz i (fun hs' => hn (Or.inr hs'))
      exact (mul_eq_zero.mp he).resolve_left (ha i hy)
  rw [← him, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hi]

theorem size_eq (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (s : Set p.J) (hs : s ⊆ p.activeY) :
    finrank K (p.image s) +
      (finrank K (p.motion e s).range + finrank K (p.motion e s).ker) = s.ncard := by
  classical
  rw [(p.motion e s).finrank_range_add_finrank_ker, ← p.local_iso e len holes h a ha s hs]
  exact p.card_rel s

end Kernel21.D0.Pair