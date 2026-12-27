import R21.D333Core
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem active_support_X (len : Fintype.card I = 21) (x : Vec K) (hx : p.seesX x)
    (w : ↥(p.darkᶜ) → K) (hw : w ∈ (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x)))
    (hn : w ≠ 0) : 4 ≤ {j | w j ≠ 0}.ncard := by
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hw
  have hu : u ∉ K ∙ p.a := by
    intro h
    rw [← p.kerX len,LinearMap.mem_ker] at h
    exact hn (by rw [h,map_zero])
  let S := {j | p.normalizeWord (p.readU p.q x) (p.readULin p.q u) j ≠ 0}
  let f := fun i : ↥(p.darkᶜ) => i.val.val
  have hl : p.DX u ⊆ f '' S := by
    intro i hi
    let j : p.J := ⟨i,hi.1⟩
    have hj : p.readU p.q u j ≠ 0 := hi.2
    have hj' : j ∈ p.darkᶜ := fun h => hj (h.1 u)
    refine ⟨⟨j,hj'⟩,?_,rfl⟩
    exact div_ne_zero hj (hx j ⟨u,hj⟩)
  exact (p.count_DX len u hu).trans ((Set.ncard_le_ncard hl).trans (Set.ncard_image_le (Set.toFinite S)))

theorem active_support_Y (len : Fintype.card I = 21) (y : Vec K) (hy : p.sees y)
    (w : ↥(p.darkᶜ) → K) (hw : w ∈ (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y)))
    (hn : w ≠ 0) : 4 ≤ {j | w j ≠ 0}.ncard := by
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hw
  have hv : v ∉ K ∙ p.z := by
    intro h
    rw [← p.kerY len,LinearMap.mem_ker] at h
    exact hn (by rw [h,map_zero])
  let S := {j | p.normalizeWord (p.readV p.r y) (p.readVLin p.r v) j ≠ 0}
  let f := fun i : ↥(p.darkᶜ) => i.val.val
  have hl : p.DY v ⊆ f '' S := by
    intro i hi
    let j : p.J := ⟨i,hi.1⟩
    have hj : p.readV p.r v j ≠ 0 := hi.2
    have hj' : j ∈ p.darkᶜ := fun h => h.2 ⟨v,hj⟩
    refine ⟨⟨j,hj'⟩,?_,rfl⟩
    exact div_ne_zero hj (hy j ⟨v,hj⟩)
  exact (p.count_DY len v hv).trans ((Set.ncard_le_ncard hl).trans (Set.ncard_image_le (Set.toFinite S)))

#print axioms active_support_X
#print axioms active_support_Y
end Kernel21.D0.Pair
