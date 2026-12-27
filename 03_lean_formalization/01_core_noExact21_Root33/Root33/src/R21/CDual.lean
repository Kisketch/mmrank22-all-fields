import R21.CMargin

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def transposeSpace (D : Submodule K (Mat K)) : Submodule K (Mat K) :=
  D.comap (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap

theorem SliceCover.dual (h : SliceCover U V W D J) :
    SliceCover (fun i => (U i)ᵀ) (fun i => (W i)ᵀ) (fun i => (V i)ᵀ)
      (transposeSpace D) J := by
  intro X hX B
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro C
  have flip (A M : Mat K) : trace (Aᵀ * M) = trace (A * Mᵀ) := by
    simpa only [Matrix.transpose_transpose] using Matrix.trace_transpose_mul A Mᵀ
  have he : trace (C * (B * X)) = trace ((Cᵀ * Xᵀ) * Bᵀ) := by
    rw [Matrix.trace_mul_comm (Cᵀ * Xᵀ),← Matrix.mul_assoc Bᵀ,
      ← Matrix.transpose_mul,← Matrix.transpose_mul, Matrix.trace_transpose]
    rw [Matrix.trace_mul_comm X, Matrix.mul_assoc]
  rw [he,h Xᵀ hX,Matrix.sum_mul,Matrix.trace_sum,Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm C,flip,flip,flip,smul_eq_mul,smul_eq_mul]
  ring

def opposite : Fin 10 → Fin 10 := ![9,8,7,6,5,4,3,2,1,0]

theorem opposite_ok : ∀ t : Fin 10, ∀ k : Fin 5,
    Outside (opposite t) k ↔ k = (triples t).1 ∨ k = (triples t).2.1 ∨ k = (triples t).2.2 := by
  unfold Outside
  decide

def rowTest (K : Type u) [Field K] (t : Fin 10) (b : Fin 3) : Three K →ₗ[K] (Fin 3 → K) where
  toFun v i := v i t b
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

theorem rowTest_ker (X : Fin 5 → Mat K) (t : Fin 10) (b : Fin 3)
    (hz : ∀ k, Outside (opposite t) k → ∀ d, X k b d = 0) :
    (triplicate (flat X)).range ≤ (rowTest K t b).ker := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext a
  have h1 := hz _ ((opposite_ok t _).mpr (Or.inl rfl))
  have h2 := hz _ ((opposite_ok t _).mpr (Or.inr (Or.inl rfl)))
  have h3 := hz _ ((opposite_ok t _).mpr (Or.inr (Or.inr rfl)))
  simp [rowTest,triplicate,flat,Matrix.mulVec,dotProduct,h1,h2,h3]

theorem wedge_visible (f : Fin 5 → K) (t : Fin 10) (k : Fin 5)
    (hk : Outside (opposite t) k) (hn : f k ≠ 0) :
    ∃ z : (wedgeTwo f).range, z.val t ≠ 0 := by
  obtain ⟨h1,h2,h3⟩ := faces_disjoint t
  rcases (opposite_ok t k).mp hk with rfl|rfl|rfl
  · refine ⟨⟨_,Pi.single (faces t).1 1,rfl⟩,?_⟩
    simpa [wedgeTwo, Pi.single_apply,h1,h2,Ne.symm h1,Ne.symm h2] using hn
  · refine ⟨⟨_,Pi.single (faces t).2.1 1,rfl⟩,?_⟩
    simpa [wedgeTwo, Pi.single_apply,h1,h3,Ne.symm h1,Ne.symm h3] using hn
  · refine ⟨⟨_,Pi.single (faces t).2.2 1,rfl⟩,?_⟩
    simpa [wedgeTwo, Pi.single_apply,h2,h3,Ne.symm h2,Ne.symm h3] using hn

end R21
