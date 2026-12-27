import R21.D0Tail

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem Y_support (len : Fintype.card I = 21) (y : Vec K) (hy : p.sees y)
    (hj : p.joint = p.activeY) (b : p.joint → K) (hb : b ∈ p.axisY y) (hn : b ≠ 0) :
    4 ≤ {i | b i ≠ 0}.ncard := by
  classical
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hb
  have hu : u ∉ K ∙ p.z := by
    rw [← p.kerY len,LinearMap.mem_ker]
    intro h
    exact hn (by rw [h,map_zero])
  let s := {i | (p.normY y (p.readVLin p.r u)) i ≠ 0}
  have hsub : p.DY u ⊆ Subtype.val '' (Subtype.val '' s) := by
    intro i h
    let j : p.J := ⟨i,h.1⟩
    have ha : j ∈ p.activeY := ⟨u,h.2⟩
    have h0 : j ∈ p.joint := by rw [hj]; exact ha
    exact ⟨j, ⟨⟨j,h0⟩,div_ne_zero h.2 (hy j ha),rfl⟩,rfl⟩
  have hh := (p.count_DY len u hu).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective] at hh

theorem realize_tail [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hm : finrank K (p.matching e x y) = 4) [Fintype p.joint] :
    Nonempty (Tail (p.singleChart e len allY cap hd hX hY x y hx hy hm)) := by
  classical
  let C := p.singleChart e len allY cap hd hX hY x y hx hy hm
  have hU : C.U = p.trueR x y := p.single_core e len allY cap hd hX hY x y hx hy hm
  have hsh : C.X ≤ C.Q := p.single_X_shared e len allY cap hd hX hY x y hx hy hm
  obtain ⟨z,hz,hz',hzQ,hzn⟩ := p.adjusted_X e len allY cap hd hX hY x y hx hy hm
  obtain ⟨_,_,_,v,hv,hv'⟩ := C.axes
  have hn : ¬ C.W ≤ C.X := by
    intro h
    have hi := Submodule.finrank_mono h
    rw [show finrank K C.W = 3 from C.inter,C.rX] at hi
    omega
  obtain ⟨h,hh,hh'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  have hn' : ¬ C.P ≤ C.Q := by
    intro h
    have hi := C.inter
    rw [inf_eq_left.mpr h,C.rP] at hi
    omega
  obtain ⟨u,hu,hu'⟩ := IsConcreteLE.not_le_iff_exists.mp hn'
  refine ⟨⟨z,v,h,u,hz,hz',hv,hv',hh,hh',hu,hu',hsh,?_,?_,hzn,?_⟩⟩
  · change ∀ a ∈ C.Q, z*a ∈ C.U
    rw [hU]
    exact hzQ
  · change C.P * C.Y ≤ C.U
    rw [hU]
    exact p.y_true e x y (p.joint_Y hd hX)
  · exact p.Y_support len y hy (p.joint_Y hd hX)

end Kernel21.D0.Pair