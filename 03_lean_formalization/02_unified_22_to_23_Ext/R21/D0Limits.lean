import R21.D0SpectralExclusion

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

theorem one_more {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (L : Submodule K E) (z : E) : finrank K (K ∙ z ⊔ L : Submodule K E) ≤ 1 + finrank K L := by
  by_cases hz : z ∈ L
  · rw [sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)]
    omega
  exact (line_sum _ hz).le

namespace Pair

variable {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem pure_pos (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) : 1 ≤ finrank K (p.projection e x y).ker := by
  classical
  letI : AddCommGroup ↥(p.matching e x y) := inferInstance
  have hl := p.activeX_lower len allY
  obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (show p.activeX.ncard ≠ 0 by omega)
  let A : p.spaceE e := ⟨p.readU p.q x, Submodule.mem_sup_left ⟨x, rfl⟩⟩
  let B : p.spaceG e := ⟨p.readV p.r y, Submodule.mem_sup_left ⟨y, rfl⟩⟩
  let w : p.matching e x y := ⟨(A,B), LinearMap.mem_ker.mpr (sub_self (p.readU p.q x * p.readV p.r y))⟩
  have hw : w ∈ (p.projection e x y).ker := by
    rw [LinearMap.mem_ker]
    exact Prod.ext (p.parameter_X e x) (p.parameter_Y e y)
  by_contra hn
  rw [Submodule.finrank_eq_zero.mp (show finrank K (p.projection e x y).ker = 0 by omega)] at hw
  have hz : w = 0 := hw
  exact hx i hi (congrArg (fun t : p.matching e x y => t.val.1.val i) hz)

theorem first_free (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hm : 5 ≤ finrank K (p.matching e x y)) (a : Vec K) :
    ∃ b ∈ (p.projection e x y).range, b.1 ∉ K ∙ a := by
  classical
  by_contra! hn
  have hl : (p.leftRead e x y).range ≤ K ∙ p.readULin e.t a ⊔ (p.readULin p.q).range := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := p.expandE e w.val.1.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hn _ ⟨w, rfl⟩)
    change c • a = p.parameter e w.val.1.val at hc
    change w.val.1.val ∈ _
    rw [hu, ← hc, add_comm]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr
      ⟨c, (map_smul (p.readULin e.t) c a).symm⟩, _, ⟨u, rfl⟩, rfl⟩
  have hu := (Submodule.finrank_mono hl).trans (one_more _ _)
  rw [p.rankX len] at hu
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := p.J → K) (p.leftRead e x y)
  have hk := p.left_loss e len allY x y hx
  omega

theorem second_free (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hy : p.sees y) (hm : 5 ≤ finrank K (p.matching e x y)) (a : Vec K) :
    ∃ b ∈ (p.projection e x y).range, b.2 ∉ K ∙ a := by
  classical
  by_contra! hn
  have hl : (p.rightRead e x y).range ≤ K ∙ p.readVLin e.τ a ⊔ (p.readVLin p.r).range := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := p.expandG e w.val.2.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hn _ ⟨w, rfl⟩)
    change c • a = p.parameterV e w.val.2.val at hc
    change w.val.2.val ∈ _
    rw [hu, ← hc, add_comm]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr
      ⟨c, (map_smul (p.readVLin e.τ) c a).symm⟩, _, ⟨u, rfl⟩, rfl⟩
  have hu := (Submodule.finrank_mono hl).trans (one_more _ _)
  rw [p.rankY len] at hu
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := p.J → K) (p.rightRead e x y)
  have hk := p.right_loss e len allY x y hy
  omega

end Pair
end Kernel21.D0