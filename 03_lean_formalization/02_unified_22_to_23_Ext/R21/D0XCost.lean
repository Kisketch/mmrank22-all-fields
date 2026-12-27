import R21.D0Saturation

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem full_times (z : J → K) :
    finrank K ((⊤ : Submodule K (J → K)).map (LinearMap.mulLeft K z)) =
      {i | z i ≠ 0}.ncard := by
  classical
  let s := {i | z i ≠ 0}
  let L := coordinateSection K (⊤ : Submodule K (J → K)) s
  have he : (⊤ : Submodule K (J → K)).map (LinearMap.mulLeft K z) = L := by
    apply le_antisymm
    · rintro _ ⟨w, _, rfl⟩
      apply mem_coordinateSection.mpr
      refine ⟨Submodule.mem_top, ?_⟩
      intro i hi
      change z i * w i = 0
      exact mul_eq_zero_of_left (Classical.byContradiction hi) _
    intro w hw
    refine ⟨fun i => w i / z i, Submodule.mem_top, ?_⟩
    funext i
    change z i * (w i / z i) = w i
    by_cases hi : z i = 0
    · simp [hi, (mem_coordinateSection.mp hw).2 i (show i ∉ s from fun hn => hn hi)]
    · exact mul_div_cancel₀ _ hi
  rw [he]
  have h := finrank_coordinateSection_add_compl (⊤ : Submodule K (J → K)) s
    (fun _ _ => Submodule.mem_top)
  rw [finrank_top, Module.finrank_pi] at h
  have hc := s.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at hc
  have h1 := section_bound (K := K) s
  have h2 := section_bound (K := K) sᶜ
  change finrank K (coordinateSection K (⊤ : Submodule K (J → K)) s) = s.ncard
  omega

namespace Pair
variable {I : Type*} [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def outerSet (z : p.joint → K) : Set p.J :=
  p.singleX ∪ (Subtype.val '' {i | z i ≠ 0})

theorem outer_card (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4) (z : p.joint → K) :
    (p.outerSet z).ncard ≤ 1 + {i | z i ≠ 0}.ncard := by
  classical
  have h := Set.ncard_union_le p.singleX (Subtype.val '' {i | z i ≠ 0})
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h
  have hc := p.single_add
  rw [← p.count_Y, hd, hY] at hc
  exact h.trans (Nat.add_le_add_right (by omega) _)

theorem outer_read (x : Vec K) (hx : p.seesX x) (z : p.joint → K)
    (hz : z ∈ p.axisX x) (hn : z ≠ 0) :
    ∃ u : Vec K, u ∉ K ∙ p.a ∧ z = p.normX x (p.readU p.q u) ∧
      ∀ i, p.readU p.q u i ≠ 0 → i ∈ p.outerSet z := by
  classical
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hz
  refine ⟨u,?_,rfl,?_⟩
  · intro h
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp h
    have h0 : p.readULin p.q p.a = 0 := by
      funext i
      exact Classical.byContradiction (fun h' => i.property (Or.inl h'))
    apply hn
    rw [map_smul, h0, smul_zero, map_zero]
  · intro i hi
    have hai : i ∈ p.activeX := ⟨u,hi⟩
    by_cases h : i ∈ p.activeY
    · right
      exact ⟨⟨i,hai,h⟩, div_ne_zero hi (hx i hai), rfl⟩
    · exact Or.inl ⟨hai,h⟩

theorem x_support_four (len : Fintype.card I = 21) (hd : p.dark.ncard = 3)
    (hY : p.ZY.ncard = 4) (x : Vec K) (hx : p.seesX x)
    (z : p.joint → K) (hz : z ∈ p.axisX x) (hn : z ≠ 0) :
    3 ≤ {i | z i ≠ 0}.ncard := by
  classical
  obtain ⟨u,hu,_,hs⟩ := p.outer_read x hx z hz hn
  have hsub : p.DX u ⊆ Subtype.val '' p.outerSet z := by
    intro i h
    exact ⟨⟨i,h.1⟩, hs _ h.2, rfl⟩
  have h := (p.count_DX len _ hu).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h
  have ht := p.outer_card hd hY z
  omega

theorem x_joint_cost (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3)
    (hY : p.ZY.ncard = 4) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (z w : p.joint → K) (hz : z ∈ p.axisX x) (hn : z ≠ 0)
    (hw : w ∈ p.axisY y) (hw' : w ≠ 0) (hs : ∀ i, w i ≠ 0 → z i ≠ 0) :
    3 + finrank K ((p.Qspace e y).map (LinearMap.mulLeft K z)) ≤ {i | z i ≠ 0}.ncard := by
  classical
  obtain ⟨u,hu,hzu,hsub⟩ := p.outer_read x hx z hz hn
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hw
  have hv : v ∉ K ∙ p.z := by
    intro h
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp h
    have h0 : p.readVLin p.r p.z = 0 := by
      funext i
      exact Classical.byContradiction (fun h' => i.property (Or.inr h'))
    apply hw'
    rw [map_smul, h0, smul_zero, map_zero]
  have hinc (i : p.J) (hi : p.readV p.r v i ≠ 0) : i ∈ p.outerSet z := by
    have hai : i ∈ p.activeY := ⟨v,hi⟩
    have hj : i ∈ p.joint := by rw [p.joint_Y hd hX]; exact hai
    exact Or.inr ⟨⟨i,hj⟩,hs _ (div_ne_zero hi (hy i hai)),rfl⟩
  have hb := p.joint_lower _ _ _ hu hv hsub hinc
  have hle : (p.Qspace e y).map (LinearMap.mulLeft K z) ≤
      (p.rel (p.outerSet z)).map (p.normXY x y) := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    refine ⟨p.readU p.q u * a, mem_coordinateSection.mpr
      ⟨p.vanish_product_G e u ha,?_⟩,?_⟩
    · intro i hi
      have h0 : p.readU p.q u i = 0 := Classical.byContradiction (fun h => hi (hsub i h))
      rw [Pi.mul_apply, h0, zero_mul]
    · rw [p.norm_factor, ← hzu]
      rfl
  have hl := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  have hc : finrank K (p.image (p.outerSet z)) + finrank K (p.rel (p.outerSet z)) =
      (p.outerSet z).ncard := p.card_rel _
  have ht := p.outer_card hd hY z
  omega

end Pair
end Kernel21.D0