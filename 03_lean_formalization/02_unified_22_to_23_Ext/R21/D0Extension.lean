import R21.D0Stability
import MMRank.InfiniteExtension
import Mathlib.Algebra.Module.Submodule.Union

set_option autoImplicit false

open Matrix Module MMRank

namespace Kernel21.D0

variable {K L I : Type*} [Field K] [Field L] [Fintype I]

theorem vec_ne (f : K →+* L) {x : Vec K} (hx : x ≠ 0) : f ∘ x ≠ 0 := by
  intro h
  apply hx
  funext i
  apply f.injective
  rw [Pi.zero_apply, map_zero]
  exact congrFun h i

omit [Fintype I] in
theorem support_map (f : K →+* L) (U : I → Mat K) (a b : Vec K) :
    supp (fun i => (U i).map f) (f ∘ a) (f ∘ b) = supp U a b := by
  have hv : vecMulVec (f ∘ a) (f ∘ b) = (vecMulVec a b).map f := by
    ext i j
    simp [vecMulVec_apply]
  ext i
  change trace ((U i).map f * vecMulVec (f ∘ a) (f ∘ b)) ≠ 0 ↔ _
  rw [hv, ← Matrix.map_mul]
  have ht (A : Mat K) : trace (A.map f) = f (trace A) := by
    simp [Matrix.trace, map_sum]
  rw [ht]
  change f (trace (U i * vecMulVec a b)) ≠ 0 ↔ trace (U i * vecMulVec a b) ≠ 0
  simp

namespace Pair

variable {d : Alg K I} (p : Pair d)

def extend (f : K →+* L) : Pair (d.map f) where
  q := f ∘ p.q
  a := f ∘ p.a
  z := f ∘ p.z
  r := f ∘ p.r
  hq := vec_ne f p.hq
  ha := vec_ne f p.ha
  hz := vec_ne f p.hz
  hr := vec_ne f p.hr
  left := by
    change (supp (fun i => (d.U i).map f) (f ∘ p.q) (f ∘ p.a)).ncard = 3
    rw [support_map, p.left]
  right := by
    change (supp (fun i => (d.V i).map f) (f ∘ p.z) (f ∘ p.r)).ncard = 3
    rw [support_map, p.right]
  sep := by
    change Disjoint (supp (fun i => (d.U i).map f) (f ∘ p.q) (f ∘ p.a))
      (supp (fun i => (d.V i).map f) (f ∘ p.z) (f ∘ p.r))
    rw [support_map, support_map]
    exact p.sep

theorem extend_J (f : K →+* L) : (p.extend f).J = p.J := by
  change (supp (fun i => (d.U i).map f) (f ∘ p.q) (f ∘ p.a) ∪
    supp (fun i => (d.V i).map f) (f ∘ p.z) (f ∘ p.r))ᶜ = _
  rw [support_map, support_map]
  rfl

theorem sees_exists [Infinite K] : ∃ a, p.sees a := by
  classical
  let Y : Vec K →ₗ[K] (p.J → K) :=
    (traceCoordinates (fun i : p.J => d.V i.val)).comp ((vecMulVecBilin K K).flip p.r)
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : p.activeY => (LinearMap.proj i.val).comp Y) (fun i => i.property)
  exact ⟨v, fun i hi => hv ⟨i, hi⟩⟩

theorem lifted_sees :
    ∃ a, (p.extend (algebraMap K (RatFunc K))).sees a := by
  letI : Infinite (RatFunc K) := ratFunc_infinite K
  exact (p.extend (algebraMap K (RatFunc K))).sees_exists

end Pair
end Kernel21.D0