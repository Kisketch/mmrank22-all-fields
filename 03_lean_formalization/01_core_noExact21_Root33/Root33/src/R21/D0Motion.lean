import R21.D0GroupCap

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def localE (s : Set p.J) := coordinateSection K (p.spaceE e) (p.activeYᶜ ∪ s)

noncomputable def motion (s : Set p.J) := (p.parameter e).domRestrict (p.localE e s)

theorem local_sum (s t : Set p.J) (x : p.J → K)
    (hx : ∀ j, x j ≠ 0 → j ∈ s ∪ t) :
    p.synth x ∈ p.image s ⊔ p.image t := by
  classical
  apply Submodule.mem_sup.mpr
  refine ⟨_, ⟨coordinateProjection K s x, ?_, rfl⟩,
    _, ⟨coordinateProjection K sᶜ x, ?_, rfl⟩, ?_⟩
  · apply mem_coordinateSection.mpr
    exact ⟨Submodule.mem_top, fun i h => by simp [h]⟩
  · apply mem_coordinateSection.mpr
    refine ⟨Submodule.mem_top, ?_⟩
    intro i hi
    by_cases hs : i ∈ s
    · simp [hs]
    · have hz : x i = 0 := Classical.byContradiction (fun hn => (hx i hn).elim hs hi)
      simp [hs, hz]
  · rw [← map_add, coordinateProjection_add_compl]

theorem motion_image (s : Set p.J) :
    matricesInto (S := Fin 3) (p.motion e s).range ≤
      p.image p.activeYᶜ ⊔ p.image s := by
  classical
  let P := p.motion e s
  have hs (u : P.range) (v : Vec K) :
      vecMulVec v u.val ∈ p.image p.activeYᶜ ⊔ p.image s := by
    obtain ⟨w, hw⟩ := u.property
    change p.parameter e w.val = u.val at hw
    obtain ⟨hm, hz⟩ := mem_coordinateSection.mp w.property
    rw [← hw, ← p.outputE e hm v]
    apply p.local_sum
    intro i hi
    by_contra hn
    exact hi (by rw [Pi.mul_apply, hz i hn, zero_mul])
  rintro _ ⟨b, rfl⟩
  have he : rowsInclusion (S := Fin 3) P.range b =
      ∑ i, vecMulVec (Pi.single i 1) (b i).val := by
    ext i j
    change (b i).val j = (∑ q, vecMulVec (Pi.single q 1) (b q).val) i j
    simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => hs (b i) _)

theorem image_le (s : Set p.J) : finrank K (p.image s) ≤ s.ncard := by
  classical
  exact (Submodule.finrank_map_le p.synth (p.block s)).trans (section_bound s)

theorem motion_bound (holes : p.activeYᶜ.ncard = 4) (s : Set p.J) :
    3 * finrank K (p.motion e s).range ≤ 4 + finrank K (p.image s) := by
  classical
  have hm := Submodule.finrank_mono (p.motion_image e s)
  rw [finrank_matricesInto, Fintype.card_fin] at hm
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (p.image p.activeYᶜ) (p.image s)
  have hb := p.image_le p.activeYᶜ
  rw [holes] at hb
  exact hm.trans (((Nat.le_add_right _ _).trans ht.le).trans (Nat.add_le_add_right hb _))

theorem motion_two (holes : p.activeYᶜ.ncard = 4) (s : Set p.J)
    (hs : finrank K (p.image s) = 2) (h : finrank K (p.motion e s).range = 2) :
    matricesInto (S := Fin 3) (p.motion e s).range = p.image p.activeYᶜ ⊔ p.image s ∧
    finrank K (p.image p.activeYᶜ) = 4 := by
  classical
  have hm := Submodule.finrank_mono (p.motion_image e s)
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (p.image p.activeYᶜ) (p.image s)
  have hb := p.image_le p.activeYᶜ
  rw [holes] at hb
  rw [finrank_matricesInto, Fintype.card_fin, h] at hm
  rw [hs] at ht
  refine ⟨Submodule.eq_of_le_of_finrank_eq (p.motion_image e s) ?_, ?_⟩
  · rw [finrank_matricesInto, Fintype.card_fin, h]
    exact le_antisymm hm (((Nat.le_add_right _ _).trans ht.le).trans (Nat.add_le_add_right hb 2))
  · have hl : 6 ≤ finrank K (p.image p.activeYᶜ) + 2 := hm.trans ((Nat.le_add_right _ _).trans ht.le)
    omega

end Kernel21.D0.Pair