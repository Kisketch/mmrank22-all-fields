import R21.D333Algebra2

set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem joint_six (e : p.Frame) (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (w z : ↥(p.darkᶜ) → K) (hw : w ≠ 0) (hz : z ≠ 0) (hsep : ∀ c : K, c • z ≠ w)
    (hwX : w ∈ (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x)))
    (hwY : z ∈ (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))) :
    6 ≤ {j | w j ≠ 0 ∨ z j ≠ 0}.ncard := by
  obtain ⟨_, ⟨u, rfl⟩, hwu⟩ := hwX
  obtain ⟨_, ⟨v, rfl⟩, hwv⟩ := hwY
  have hu : u ∉ K ∙ p.a := by
    intro h
    rw [← p.kerX len, LinearMap.mem_ker] at h
    exact hw (by rw [← hwu, h, map_zero])
  have hv : v ∉ K ∙ p.z := by
    intro h
    rw [← p.kerY len, LinearMap.mem_ker] at h
    exact hz (by rw [← hwv, h, map_zero])
  let T : Set (↥(p.darkᶜ)) := {j | w j ≠ 0 ∨ z j ≠ 0}
  let S : Set p.J := Subtype.val '' T
  have hden := p.sees_active x y hx hy hd hX hY
  have hreadU (i : ↥(p.darkᶜ)) :
      p.readU p.q u i.val / p.readU p.q x i.val = w i := congrFun hwu i
  have hreadV (i : ↥(p.darkᶜ)) :
      p.readV p.r v i.val / p.readV p.r y i.val = z i := congrFun hwv i
  have hsU (i : p.J) (hi : p.readU p.q u i ≠ 0) : i ∈ S := by
    have ha : i ∈ p.darkᶜ := fun h => hi (h.1 u)
    refine ⟨⟨i, ha⟩, ?_, rfl⟩
    left
    rw [← hreadU ⟨i, ha⟩]
    exact div_ne_zero hi (hden i ha).1
  have hsV (i : p.J) (hi : p.readV p.r v i ≠ 0) : i ∈ S := by
    have ha : i ∈ p.darkᶜ := fun h => h.2 ⟨v, hi⟩
    refine ⟨⟨i, ha⟩, ?_, rfl⟩
    right
    rw [← hreadV ⟨i, ha⟩]
    exact div_ne_zero hi (hden i ha).2
  have hrank := p.joint_lower S u v hu hv hsU hsV
  let a := p.readU p.q u * p.readV p.r y
  let b := p.readU p.q x * p.readV p.r v
  have ha : a ∈ p.rel S := mem_coordinateSection.mpr ⟨(p.four e u y).1,by
    intro i hi
    have h0 : p.readU p.q u i = 0 := Classical.byContradiction (fun h => hi (hsU i h))
    simp [a,h0]⟩
  have hb : b ∈ p.rel S := mem_coordinateSection.mpr ⟨(p.four e x v).1,by
    intro i hi
    have h0 : p.readV p.r v i = 0 := Classical.byContradiction (fun h => hi (hsV i h))
    simp [b,h0]⟩
  let F := p.normalizeWord (p.readU p.q x * p.readV p.r y)
  have hA : F a = w := by
    unfold F a
    rw [← p.normalize_product]
    have h1 : p.normalizeWord (p.readV p.r y) (p.readV p.r y) = 1 := by
      funext i;exact div_self (hden i.val i.property).2
    rw [h1,mul_one];exact hwu
  have hB : F b = z := by
    unfold F b
    rw [← p.normalize_product]
    have h1 : p.normalizeWord (p.readU p.q x) (p.readU p.q x) = 1 := by
      funext i;exact div_self (hden i.val i.property).1
    rw [h1,one_mul];exact hwv
  have hbn : b ≠ 0 := fun h => hz (by rw [← hB,h,map_zero])
  have hlt : K ∙ b < p.rel S := by
    apply lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)
    intro he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (he.symm ▸ ha : a ∈ K ∙ b)
    apply hsep c
    rw [← hA,← hB,← map_smul,hc]
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hbn] at h2
  have hcard : finrank K (p.image S) + finrank K (p.rel S) = S.ncard := p.card_rel S
  have hle : S.ncard ≤ T.ncard := Set.ncard_image_le (Set.toFinite T)
  change 6 ≤ T.ncard
  omega

#print axioms joint_six
end Kernel21.D0.Pair