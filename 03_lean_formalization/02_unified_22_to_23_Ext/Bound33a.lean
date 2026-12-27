import R21.Final

set_option autoImplicit false
open scoped BigOperators
universe u v

/-- Any exact bilinear formula for 3 by 3 multiplication needs at least 22 scalar products. -/
theorem bilinearLengthAtLeast22 (K : Type u) [Field K] (I : Type v) [Fintype I]
    (L R : I → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
    (W : I → Matrix (Fin 3) (Fin 3) K)
    (alg : ∀ A B : Matrix (Fin 3) (Fin 3) K, A * B = ∑ i : I, (L i A * R i B) • W i) :
    22 ≤ Fintype.card I := by
  classical
  choose U hU using fun i => (MMRank.exists_unique_trace_representation (R i)).exists
  choose V hV using fun i => (MMRank.exists_unique_trace_representation (L i)).exists
  have h (A B : Matrix (Fin 3) (Fin 3) K) :
      B * A = ∑ i : I, (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i := by
    rw [alg]
    apply Finset.sum_congr rfl
    intro i _
    rw [hU i,hV i,Matrix.trace_mul_comm A,Matrix.trace_mul_comm B,mul_comm]
  have lower := R21.length_ge_21 U V W h
  by_contra hlt
  have hc : Fintype.card I = 21 := by omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  apply noExact21 K
  refine ⟨U ∘ e,V ∘ e,W ∘ e,?_⟩
  intro A B
  exact (h A B).trans (e.sum_comp (fun i =>
    (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i)).symm

#print axioms bilinearLengthAtLeast22
#check @bilinearLengthAtLeast22
