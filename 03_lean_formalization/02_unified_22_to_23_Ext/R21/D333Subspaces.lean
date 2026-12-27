import R21.D333Faith
import R21.D333Projection2
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

noncomputable def subE (y : Vec K) :=
  (p.spaceE e).map (LinearMap.mulRight K (p.readV p.r y))
noncomputable def subG (x : Vec K) :=
  (p.spaceG e).map (LinearMap.mulLeft K (p.readU p.q x))

theorem sum_reads (x y : Vec K) :
    p.subE e y ⊔ p.subG e x = (p.difference e x y).range := by
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨w,hw,rfl⟩
      refine ⟨(⟨w,hw⟩,0),?_⟩
      change w * p.readV p.r y - p.readU p.q x * 0 = w * p.readV p.r y
      rw [mul_zero,sub_zero]
    · rintro _ ⟨w,hw,rfl⟩
      refine ⟨(0,⟨-w,(p.spaceG e).neg_mem hw⟩),?_⟩
      change 0 * p.readV p.r y - p.readU p.q x * -w = p.readU p.q x * w
      rw [zero_mul,mul_neg,zero_sub,neg_neg]
  · rintro _ ⟨w,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨w.1.val,w.1.property,rfl⟩)
      (Submodule.mem_sup_right ⟨w.2.val,w.2.property,rfl⟩)

theorem subspace_dimensions (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    finrank K (p.subE e y) = 5 ∧ finrank K (p.subG e x) = 5 ∧
    p.subE e y ⊔ p.subG e x ≤ p.synth.ker ∧
    finrank K (p.subE e y ⊓ p.subG e x : Submodule K (p.J → K)) =
      finrank K (p.matching e x y) ∧
    ((finrank K (p.matching e x y) = 4 ∧ p.subE e y ⊔ p.subG e x = p.synth.ker) ∨
     (finrank K (p.matching e x y) = 5 ∧ p.subE e y = p.subG e x)) := by
  obtain ⟨hl,hr⟩ := p.three_injections e len allY x y hx hy hd hX hY
  have hp : finrank K (p.subE e y) = 5 := by
    unfold subE
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (by
      intro u v h
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact hl _ ((p.spaceE e).sub_mem u.property v.property)
        (by rw [sub_mul];exact sub_eq_zero.mpr h)),p.rankE e len]
  have hq : finrank K (p.subG e x) = 5 := by
    unfold subG
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (by
      intro u v h
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact hr _ ((p.spaceG e).sub_mem u.property v.property)
        (by rw [mul_sub];exact sub_eq_zero.mpr h)),p.rankG e len]
  have hdif := (p.difference e x y).finrank_range_add_finrank_ker
  rw [Module.finrank_prod,p.rankE e len,p.rankG e len] at hdif
  have hsub := Submodule.finrank_sup_add_finrank_inf_eq (p.subE e y) (p.subG e x)
  rw [p.sum_reads,hp,hq] at hsub
  have hint : finrank K (p.subE e y ⊓ p.subG e x : Submodule K (p.J → K)) =
      finrank K (p.matching e x y) := by unfold matching; omega
  refine ⟨hp,hq,by rw [p.sum_reads]; exact p.diff_range e x y,hint,?_⟩
  rcases p.delta_three_dimensions e len allY x y hx hy hd with ⟨ha,_⟩|⟨ha,_⟩
  · exact Or.inl ⟨ha,(p.sum_reads e x y).trans ((p.match_rank e len x y).2 ha)⟩
  · have hh := hint.trans ha
    have he := Submodule.eq_of_le_of_finrank_eq
      (show p.subE e y ⊓ p.subG e x ≤ p.subE e y from inf_le_left) (hh.trans hp.symm)
    have hg := Submodule.eq_of_le_of_finrank_eq
      (show p.subE e y ⊓ p.subG e x ≤ p.subG e x from inf_le_right) (hh.trans hq.symm)
    exact Or.inr ⟨ha,he.symm.trans hg⟩

#print axioms subspace_dimensions
end Kernel21.D0.Pair
