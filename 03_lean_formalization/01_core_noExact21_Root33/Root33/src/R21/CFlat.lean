import Mathlib.Tactic.Abel
import R21.CWedge
import R21.CCopies
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

abbrev Fiber (K : Type u) := Fin 10 → Fin 3 → K
abbrev Three (K : Type u) := Fin 3 → Fiber K

variable {K : Type u} [Field K]

def flat (X : Fin 5 → Mat K) : Fiber K →ₗ[K] Fiber K where
  toFun v t := X (triples t).1 *ᵥ v (faces t).1 - X (triples t).2.1 *ᵥ v (faces t).2.1 +
    X (triples t).2.2 *ᵥ v (faces t).2.2
  map_add' := by
    intro v w
    funext t
    simp only [Pi.add_apply, Matrix.mulVec_add]
    abel
  map_smul' := by
    intro a v
    funext t
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_add, smul_sub]

def triplicate (T : Fiber K →ₗ[K] Fiber K) : Three K →ₗ[K] Three K where
  toFun v i := T (v i)
  map_add' := by intro v w; funext i; simp
  map_smul' := by intro a v; funext i; simp

theorem triplicate_rank (T : Fiber K →ₗ[K] Fiber K) :
    finrank K (triplicate T).range = 3 * finrank K T.range := by
  let e : (Fin 3 → T.range) →ₗ[K] (triplicate T).range :=
    { toFun := fun y => ⟨fun i => (y i).val, by
        choose x hx using fun i => (y i).property
        exact ⟨x,funext hx⟩⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  have he : Function.Bijective e := by
    constructor
    · intro x y h
      exact funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i)
    · rintro ⟨y,x,rfl⟩
      exact ⟨fun i => ⟨T (x i), x i, rfl⟩, rfl⟩
  rw [← (LinearEquiv.ofBijective e he).finrank_eq]
  simp [Module.finrank_pi_fintype]

def readCopy (W : Mat K) : Three K →ₗ[K] (Fin 10 → K) where
  toFun x t := copyRight W ⬝ᵥ (fun j => x j.2 t j.1)
  map_add' := by
    intro x y
    funext t
    simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    funext t
    simp [dotProduct, Finset.mul_sum, mul_left_comm]

def writeCopy (V : Mat K) : (Fin 10 → K) →ₗ[K] Three K where
  toFun x a t d := V d a * x t
  map_add' := by intro x y; funext a t d; simp [mul_add]
  map_smul' := by intro b x; funext a t d; simp [mul_left_comm]

end R21
