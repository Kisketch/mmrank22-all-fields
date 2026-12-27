import R21.D0SpaceG

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def difference (x y : Vec K) : (p.spaceE e × p.spaceG e) →ₗ[K] (p.J → K) where
  toFun w := w.1.val * p.readV p.r y - p.readU p.q x * w.2.val
  map_add' w z := by simp [add_mul, mul_add, add_sub_add_comm]
  map_smul' c w := by simp [smul_sub]

def matching (x y : Vec K) := (p.difference e x y).ker

theorem diff_range (x y : Vec K) : (p.difference e x y).range ≤ p.synth.ker := by
  rintro _ ⟨w, rfl⟩
  exact Submodule.sub_mem _ (p.vanish_product e y w.1.property)
    (p.vanish_product_G e x w.2.property)

theorem match_rank (len : Fintype.card I = 21) (x y : Vec K) :
    4 ≤ finrank K (p.matching e x y) ∧
    (finrank K (p.matching e x y) = 4 → (p.difference e x y).range = p.synth.ker) := by
  classical
  have hh := (p.difference e x y).finrank_range_add_finrank_ker
  rw [Module.finrank_prod, p.rankE e len, p.rankG e len] at hh
  have hb := Submodule.finrank_mono (p.diff_range e x y)
  rw [p.rank_kernel len] at hb
  unfold matching
  constructor
  · omega
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq (p.diff_range e x y)
    rw [p.rank_kernel len]
    omega

noncomputable def projection (x y : Vec K) : p.matching e x y →ₗ[K] (Vec K × Vec K) :=
  ((p.parameter e).comp ((p.spaceE e).subtype.comp ((LinearMap.fst K (p.spaceE e)
    (p.spaceG e)).comp (p.matching e x y).subtype))).prod
    ((p.parameterV e).comp ((p.spaceG e).subtype.comp ((LinearMap.snd K (p.spaceE e)
      (p.spaceG e)).comp (p.matching e x y).subtype)))

def seesX (x : Vec K) := ∀ i ∈ p.activeX, p.readU p.q x i ≠ 0

theorem seesX_exists [Infinite K] : ∃ x, p.seesX x := by
  classical
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : p.activeX => (LinearMap.proj i.val).comp (p.readULin p.q)) (fun i => i.property)
  exact ⟨v, fun i hi => hv ⟨i, hi⟩⟩

theorem matched (x y : Vec K) (w : p.matching e x y) (i : p.J) :
    w.val.1.val i * p.readV p.r y i = p.readU p.q x i * w.val.2.val i := by
  have h : w.val.1.val * p.readV p.r y - p.readU p.q x * w.val.2.val = 0 := w.property
  exact congrFun (sub_eq_zero.mp h) i

theorem det_support (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (w u : p.matching e x y) (i : p.J) (hi : i ∉ p.dark) :
    (w.val.1.val * u.val.2.val - u.val.1.val * w.val.2.val) i = 0 := by
  rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, sub_eq_zero]
  have hw := p.matched e x y w i
  have hu := p.matched e x y u i
  by_cases hai : i ∈ p.activeY
  · apply mul_right_cancel₀ (hy i hai)
    rw [mul_right_comm, hw, mul_right_comm (u.val.1.val i), hu]
    exact mul_right_comm _ _ _
  · have hi' : i ∈ p.activeX := by
      by_contra hn
      exact hi ⟨fun z => Classical.byContradiction (fun h => hn ⟨z, h⟩), hai⟩
    apply mul_left_cancel₀ (hx i hi')
    rw [mul_left_comm, ← hu, mul_left_comm (p.readU p.q x i), ← hw]
    exact mul_left_comm _ _ _

theorem alternating (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (a b : Vec K × Vec K) (ha : a ∈ (p.projection e x y).range)
    (hb : b ∈ (p.projection e x y).range) :
    vecMulVec b.2 a.1 - vecMulVec a.2 b.1 ∈ p.image p.dark := by
  obtain ⟨w, rfl⟩ := ha
  obtain ⟨u, rfl⟩ := hb
  refine ⟨w.val.1.val * u.val.2.val - u.val.1.val * w.val.2.val,
    mem_coordinateSection.mpr ⟨Submodule.mem_top, p.det_support e x y hx hy w u⟩, ?_⟩
  rw [map_sub, p.combine e w.val.1.property u.val.2.property,
    p.combine e u.val.1.property w.val.2.property]
  rfl

end Kernel21.D0.Pair