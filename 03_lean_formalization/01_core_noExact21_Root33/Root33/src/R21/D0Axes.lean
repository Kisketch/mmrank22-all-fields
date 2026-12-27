import R21.D0NormSpace

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem X_joint_kernel (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (u : Vec K)
    (h : ∀ i ∈ p.joint, p.readU p.q u i = 0) : u ∈ K ∙ p.a := by
  classical
  by_contra hn
  have hsub : p.DX u ⊆ Subtype.val '' p.onlyX Set.univ := by
    intro i hi
    let j : p.J := ⟨i, hi.1⟩
    have hj : j ∈ p.activeX := ⟨u, hi.2⟩
    exact ⟨j, ⟨Set.mem_univ _, hj, fun h' => hi.2 (h _ ⟨hj, h'⟩)⟩, rfl⟩
  have hb := (p.count_DX len u hn).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hb
  have h1 := (p.single_limits len allY Set.univ).1
  omega

theorem axisX_rank (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (x : Vec K) (hx : p.seesX x) : finrank K (p.axisX x) = 2 := by
  classical
  have he := norm_dimension p.joint (p.readU p.q x) (fun i hi => hx _ hi.1)
    (p.readULin p.q).range
  have hz : coordinateSection K (p.readULin p.q).range p.jointᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨⟨u,rfl⟩, h⟩ := mem_coordinateSection.mp hw
    have hu := p.X_joint_kernel len allY hd u (fun i hi => h i (fun h' => h' hi))
    rw [← p.kerX len] at hu
    exact LinearMap.mem_ker.mp hu
  rw [hz, finrank_bot, add_zero, p.rankX len] at he
  exact he

theorem common_axis (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hc : finrank K (p.projection e x y).ker = 2) : p.axisX x = p.axisY y := by
  classical
  obtain ⟨u,v,hn,hm⟩ := p.second_pure e len allY x y hx (by omega) hc
  let z := p.normX x (p.readU p.q u)
  have hv : z = p.normY y (p.readV p.r v) := by
    have he := congrArg (p.normXY x y) hm
    rw [p.norm_factor, p.norm_factor, p.normX_unit x hx, p.normY_unit y hy,
      one_mul, mul_one] at he
    exact he
  have hz : z ∉ K ∙ (1 : p.joint → K) := by
    intro h
    obtain ⟨c, h'⟩ := Submodule.mem_span_singleton.mp h
    have hk : u - c • x ∈ K ∙ p.a := by
      apply p.X_joint_kernel len allY hd
      intro i hi
      have hj := congrFun h' ⟨i, hi⟩
      change c * 1 = p.readU p.q u i / p.readU p.q x i at hj
      rw [mul_one] at hj
      change p.readULin p.q (u - c • x) i = _
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact sub_eq_zero.mpr ((div_eq_iff (hx _ hi.1)).mp hj.symm)
    rw [← p.kerX len, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hk
    exact hn (Submodule.mem_span_singleton.mpr ⟨_, hk.symm⟩)
  let U : Submodule K (p.joint → K) := K ∙ z ⊔ K ∙ (1 : p.joint → K)
  have hn1 : (1 : p.joint → K) ≠ 0 := by
    intro h1
    have h0 : z = 0 := by
      calc
        z = z * 1 := (mul_one _).symm
        _ = 0 := by rw [h1, mul_zero]
    exact hz (h0.symm ▸ Submodule.zero_mem _)
  have hu : finrank K U = 2 := by
    unfold U
    rw [line_sum _ hz, finrank_span_singleton hn1]
  have hX : U ≤ p.axisX x := by
    unfold U
    rw [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨_,⟨u,rfl⟩,rfl⟩, ⟨_,⟨x,rfl⟩,p.normX_unit x hx⟩⟩
  have hY : U ≤ p.axisY y := by
    unfold U
    rw [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨_,⟨v,rfl⟩,hv.symm⟩, ⟨_,⟨y,rfl⟩,p.normY_unit y hy⟩⟩
  have hq : finrank K (p.axisY y) ≤ 2 :=
    (Submodule.finrank_map_le _ _).trans (p.rankY len).le
  exact (Submodule.eq_of_le_of_finrank_eq hX (hu.trans (p.axisX_rank len allY hd x hx).symm)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq hY (le_antisymm (Submodule.finrank_mono hY) (hq.trans hu.ge)))

end Kernel21.D0.Pair