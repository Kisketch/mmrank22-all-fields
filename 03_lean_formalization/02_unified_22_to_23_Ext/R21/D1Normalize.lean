import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

noncomputable def shiftedU (x u : Vec K) (j : p.J) : p.J → K :=
  p.readU e.t u - (p.readU e.t u j / p.readU p.q x j) • p.readU p.q x

noncomputable def shiftedV (y v : Vec K) (j : p.J) : p.J → K :=
  p.readV e.τ v - (p.readV e.τ v j / p.readV p.r y j) • p.readV p.r y

theorem shiftedU_zero (x u : Vec K) (j : p.J) (hx : p.readU p.q x j ≠ 0) :
    p.shiftedU e x u j j = 0 := by
  change p.readU e.t u j - (p.readU e.t u j / p.readU p.q x j) * p.readU p.q x j = 0
  rw [div_mul_cancel₀ _ hx, sub_self]

theorem shiftedV_zero (y v : Vec K) (j : p.J) (hy : p.readV p.r y j ≠ 0) :
    p.shiftedV e y v j j = 0 := by
  change p.readV e.τ v j - (p.readV e.τ v j / p.readV p.r y j) * p.readV p.r y j = 0
  rw [div_mul_cancel₀ _ hy, sub_self]

theorem shifted_left_mem (s : Set p.J) (hs : p.stable s) (x y u : Vec K) (j : p.J) :
    coordinateProjection K s (p.shiftedU e x u j * p.readV p.r y) ∈ p.rel s := by
  apply p.stable_cut s hs
  rw [shiftedU, sub_mul, smul_mul_assoc]
  exact p.synth.ker.sub_mem (p.four e u y).2.2.1
    (p.synth.ker.smul_mem _ (p.four e x y).1)

theorem shifted_right_mem (s : Set p.J) (hs : p.stable s) (x y v : Vec K) (j : p.J) :
    coordinateProjection K s (p.readU p.q x * p.shiftedV e y v j) ∈ p.rel s := by
  apply p.stable_cut s hs
  rw [shiftedV, mul_sub, mul_smul_comm]
  exact p.synth.ker.sub_mem (p.four e x v).2.1
    (p.synth.ker.smul_mem _ (p.four e x y).1)

theorem shifted_left_zero (s : Set p.J) (x y u : Vec K) {j : p.J}
    (hj : j ∈ p.both s) (hx : p.seesX x) :
    coordinateProjection K s (p.shiftedU e x u j * p.readV p.r y) j = 0 := by
  rw [coordinateProjection_apply, Set.indicator_of_mem hj.1, Pi.mul_apply,
    p.shiftedU_zero e x u j (hx j hj.2.1), zero_mul]

theorem shifted_right_zero (s : Set p.J) (x y v : Vec K) {j : p.J}
    (hj : j ∈ p.both s) (hy : p.sees y) :
    coordinateProjection K s (p.readU p.q x * p.shiftedV e y v j) j = 0 := by
  rw [coordinateProjection_apply, Set.indicator_of_mem hj.1, Pi.mul_apply,
    p.shiftedV_zero e y v j (hy j hj.2.2), mul_zero]

/-- Subtracting either basic word from its corresponding factor preserves synthesis
after coordinate projection onto a stable set. -/
theorem synth_shifted (s : Set p.J) (hs : p.stable s) (x y : Vec K) (j : p.J)
    (u v : Vec K) :
    p.synth (coordinateProjection K s (p.readU e.t u * p.readV e.τ v)) =
      p.synth (coordinateProjection K s (p.shiftedU e x u j * p.shiftedV e y v j)) := by
  have hRight : p.synth (coordinateProjection K s (p.readU p.q x * p.readV e.τ v)) = 0 :=
    LinearMap.mem_ker.mp (hs _ (p.four e x v).2.1)
  have hLeft : p.synth (coordinateProjection K s (p.shiftedU e x u j * p.readV p.r y)) = 0 :=
    LinearMap.mem_ker.mp (mem_coordinateSection.mp (p.shifted_left_mem e s hs x y u j)).1
  have hU :
      p.synth (coordinateProjection K s (p.shiftedU e x u j * p.readV e.τ v)) =
        p.synth (coordinateProjection K s (p.readU e.t u * p.readV e.τ v)) := by
    simp only [shiftedU, sub_mul, smul_mul_assoc, map_sub, map_smul, hRight, smul_zero,
      sub_zero]
  calc
    _ = p.synth (coordinateProjection K s (p.shiftedU e x u j * p.readV e.τ v)) := hU.symm
    _ = _ := by
      symm
      simp only [shiftedV, mul_sub, mul_smul_comm, map_sub, map_smul, hLeft, smul_zero,
        sub_zero]

end Kernel21.D0.Pair

#print axioms Kernel21.D0.Pair.shiftedU_zero
#print axioms Kernel21.D0.Pair.shiftedV_zero
#print axioms Kernel21.D0.Pair.shifted_left_mem
#print axioms Kernel21.D0.Pair.shifted_right_mem
#print axioms Kernel21.D0.Pair.shifted_left_zero
#print axioms Kernel21.D0.Pair.shifted_right_zero
#print axioms Kernel21.D0.Pair.synth_shifted
