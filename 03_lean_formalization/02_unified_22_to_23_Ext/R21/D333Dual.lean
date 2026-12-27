import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem injectY_of_dual (x : Vec K) (hx : p.seesX x)
    (h : p.swap.onSet (p.dualFrame e) p.ZX = ⊥)
    (w : p.J → K) (hw : w ∈ p.spaceG e) (hz : p.readU p.q x * w = 0) :
    w = 0 := by
  classical
  have hspace : p.switchWord w ∈ p.swap.spaceE (p.dualFrame e) := by
    obtain ⟨y, hy⟩ := p.expandG e hw
    rw [hy, map_add]
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨y, rfl⟩, _, ⟨p.parameterV e w, rfl⟩, ?_⟩
    funext j
    change trace ((d.V j.val)ᵀ * vecMulVec p.r y) +
      trace ((d.V j.val)ᵀ * vecMulVec e.τ (p.parameterV e w)) =
      trace (d.V j.val * vecMulVec y p.r) +
      trace (d.V j.val * vecMulVec (p.parameterV e w) e.τ)
    rw [trace_flip, trace_flip]
  have hs : p.switchWord w ∈ p.swap.onSet (p.dualFrame e) p.ZX := by
    refine mem_coordinateSection.mpr ⟨hspace, ?_⟩
    intro j hj
    let i := p.fromSwap j
    have hai : i ∈ p.activeX := by
      by_contra hn
      exact hj ⟨i.property, fun z => Classical.byContradiction (fun hne => hn ⟨z, hne⟩)⟩
    have hmul : p.readU p.q x i * w i = 0 := congrFun hz i
    exact (mul_eq_zero.mp hmul).resolve_left (hx i hai)
  rw [h] at hs
  exact p.switch_inj ((show p.switchWord w = 0 from hs).trans (map_zero p.switchWord).symm)

#print axioms injectY_of_dual

end Kernel21.D0.Pair
