import R21.D0Delete
import R21.D0Matching

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def dualFrame : p.swap.Frame where
  t := e.τ
  τ := e.t
  rt := by change p.q ⬝ᵥ e.τ = 0; rw [dotProduct_comm, e.τq]
  τq := by change e.t ⬝ᵥ p.r = 0; rw [dotProduct_comm, e.rt]
  τt := by rw [dotProduct_comm, e.τt]

def fromSwap (j : p.swap.J) : p.J := ⟨j.val, p.swap_J ▸ j.property⟩

def switchWord : (p.J → K) →ₗ[K] (p.swap.J → K) :=
  LinearMap.pi fun j => LinearMap.proj (p.fromSwap j)

theorem switch_inj : Function.Injective p.switchWord := by
  intro w v h
  funext i
  let j : p.swap.J := ⟨i.val, p.swap_J.symm ▸ i.property⟩
  exact congrFun h j

theorem switch_G {w : p.J → K} (hw : w ∈ p.spaceG e) :
    p.switchWord w ∈ p.swap.spaceE (p.dualFrame e) := by
  obtain ⟨y, hy⟩ := p.expandG e hw
  rw [hy, map_add]
  apply Submodule.mem_sup.mpr
  refine ⟨_, ⟨y, rfl⟩, _, ⟨p.parameterV e w, rfl⟩, ?_⟩
  funext j
  change trace ((d.V j.val)ᵀ * vecMulVec p.r y) +
    trace ((d.V j.val)ᵀ * vecMulVec e.τ (p.parameterV e w)) =
    trace (d.V j.val * vecMulVec y p.r) + trace (d.V j.val * vecMulVec (p.parameterV e w) e.τ)
  rw [trace_flip, trace_flip]

def leftRead (x y : Vec K) : p.matching e x y →ₗ[K] (p.J → K) :=
  (p.spaceE e).subtype.comp ((LinearMap.fst K (p.spaceE e) (p.spaceG e)).comp
    (p.matching e x y).subtype)

def rightRead (x y : Vec K) : p.matching e x y →ₗ[K] (p.J → K) :=
  (p.spaceG e).subtype.comp ((LinearMap.snd K (p.spaceE e) (p.spaceG e)).comp
    (p.matching e x y).subtype)

theorem left_loss (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) : finrank K (p.leftRead e x y).ker ≤ 1 := by
  classical
  let T := (p.leftRead e x y).ker
  let f := (p.switchWord.comp (p.rightRead e x y)).domRestrict T
  have hi : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext ((LinearMap.mem_ker.mp u.property).trans (LinearMap.mem_ker.mp v.property).symm)
    · exact Subtype.ext (p.switch_inj h)
  have hl : f.range ≤ p.swap.onSet (p.dualFrame e) p.ZX := by
    rintro _ ⟨w, rfl⟩
    refine mem_coordinateSection.mpr ⟨p.switch_G e w.val.val.2.property, ?_⟩
    intro j hj
    let i := p.fromSwap j
    have hai : i ∈ p.activeX := by
      by_contra hn
      exact hj ⟨i.property, fun z => Classical.byContradiction (fun h => hn ⟨z, h⟩)⟩
    have hm := p.matched e x y w.val i
    have hz : w.val.val.1.val = 0 := LinearMap.mem_ker.mp w.property
    rw [hz, Pi.zero_apply, zero_mul] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (hx i hai)
  have hc : p.ZX.ncard ≤ 5 := by
    rw [← p.swap_Y, p.swap.count_Y]
    exact (p.swap.holes_le_four allY).trans (by decide)
  have hb := (Submodule.finrank_mono hl).trans (p.swap.deletion (p.dualFrame e) allY len p.ZX hc)
  rw [LinearMap.finrank_range_of_inj hi] at hb
  exact hb

theorem right_loss (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hy : p.sees y) : finrank K (p.rightRead e x y).ker ≤ 1 := by
  classical
  let T := (p.rightRead e x y).ker
  let f := (p.leftRead e x y).domRestrict T
  have hi : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext h
    · exact Subtype.ext ((LinearMap.mem_ker.mp u.property).trans (LinearMap.mem_ker.mp v.property).symm)
  have hl : f.range ≤ p.onSet e p.ZY := by
    rintro _ ⟨w, rfl⟩
    refine mem_coordinateSection.mpr ⟨w.val.val.1.property, ?_⟩
    intro i hi'
    have hai : i ∈ p.activeY := by
      by_contra hn
      exact hi' ⟨i.property, fun z => Classical.byContradiction (fun h => hn ⟨z, h⟩)⟩
    have hm := p.matched e x y w.val i
    have hz : w.val.val.2.val = 0 := LinearMap.mem_ker.mp w.property
    rw [hz, Pi.zero_apply, mul_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_right (hy i hai)
  have hc : p.ZY.ncard ≤ 5 := by
    rw [p.count_Y]
    exact (p.holes_le_four allY).trans (by decide)
  have hb := (Submodule.finrank_mono hl).trans (p.deletion e allY len p.ZY hc)
  rw [LinearMap.finrank_range_of_inj hi] at hb
  exact hb

end Kernel21.D0.Pair