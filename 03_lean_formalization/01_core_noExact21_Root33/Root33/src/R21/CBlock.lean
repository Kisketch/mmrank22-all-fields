import R21.CThree
import R21.Short

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem full_block_lower {ι : Type*} [Fintype ι]
    (a : ι → Matrix (Fin 2) (Fin 3) K →ₗ[K] K)
    (b : ι → Matrix (Fin 3) (Fin 2) K →ₗ[K] K)
    (c : ι → Matrix (Fin 2) (Fin 2) K →ₗ[K] K)
    (h : ∀ C A B, trace (C * (A * B)) = ∑ i, (a i A * b i B) * c i C) :
    11 ≤ Fintype.card ι := by
  classical
  choose W' hw using fun i => (exists_unique_trace_representation (a i)).exists
  choose V' hv using fun i => (exists_unique_trace_representation (b i)).exists
  choose U' hu using fun i => (exists_unique_trace_representation (c i)).exists
  let e : Coefficients K (Fin 2) (Fin 2) (Fin 3) ι := ⟨U',V',W'⟩
  have he : e.TraceIdentity := by
    intro C B A
    rw [trace_mul_comm (A * B), h C A B]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw,hv,hu,trace_mul_comm A,trace_mul_comm B,trace_mul_comm C]
    change _ = trace (U' i * C) * trace (V' i * B) * trace (W' i * A)
    ac_rfl
  exact rect223 (K := K) ⟨e,e.isExact_iff_traceIdentity.mpr he⟩

theorem SliceCover.corner_four_lower (h : SliceCover U V W D J) (hd : finrank K D = 4)
    (F H : Submodule K (Fin 3 → K)) (hf : finrank K F = 2) (hh : finrank K H = 2)
    (hcol : ∀ A ∈ D, A.transpose ∈ matricesInto F)
    (hrow : ∀ A ∈ D, A ∈ matricesInto H) :
    11 ≤ J.card := by
  classical
  obtain ⟨E,L,R,hE,hT,_,ht,_⟩ :=
    exists_rectangular_test_chart_rank D F H 2 2 hf hh hcol hrow
  have hd' := finrank_comap_of_injective_of_le_range E hE D hT
  have htop : D.comap E = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [hd',hd]; simp [Module.finrank_matrix])
  let a : J → Matrix (Fin 2) (Fin 3) K →ₗ[K] K := fun i =>
    (slicePair (W i)).comp (mulLeftLinearMap (Fin 3) K R)
  let b : J → Matrix (Fin 3) (Fin 2) K →ₗ[K] K := fun i =>
    (slicePair (V i)).comp (mulRightLinearMap (Fin 3) K L)
  let c : J → Matrix (Fin 2) (Fin 2) K →ₗ[K] K := fun i => (slicePair (U i)).comp E
  rw [← Fintype.card_coe]
  apply full_block_lower a b c
  intro C A B
  have hC : C ∈ D.comap E := by rw [htop]; trivial
  have hw := ht C (A * B).transpose
  rw [transpose_transpose] at hw
  have hx : trace (C * (A * B)) = trace (((B * L) * E C) * (R * A)) := by
    rw [← hw, Matrix.mul_assoc (B * L), Matrix.trace_mul_comm (B * L)]
    simp only [Matrix.mul_assoc]
  rw [hx,h (E C) hC, Matrix.sum_mul, Matrix.trace_sum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change trace (U i * E C) * trace (V i * (B * L)) * trace (W i * (R * A)) =
    trace ((R * A) * W i) * trace ((B * L) * V i) * trace (E C * U i)
  rw [Matrix.trace_mul_comm (U i), Matrix.trace_mul_comm (V i), Matrix.trace_mul_comm (W i)]
  ac_rfl

end R21
