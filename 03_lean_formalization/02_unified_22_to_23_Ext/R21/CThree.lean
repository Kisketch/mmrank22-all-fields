import R21.CSlice
import MMRank.RectangularTestChart
import MMRank.ScalarProductLowerBound
import MMRank.GenericHyperplane
import MMRank.TraceDuality

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem few_separator (Y : Terms K) (hc : J.card < 9) :
    ∃ B : Mat K, B ≠ 0 ∧ ∀ i ∈ J, trace (Y i * B) = 0 := by
  let T := Submodule.span K (Set.range fun i : J => Y i)
  have ht : T ≠ ⊤ := by
    intro he
    have hd : finrank K T ≤ Fintype.card J :=
      finrank_range_le_card (R := K) (fun i : J => Y i)
    rw [he] at hd
    have : 9 ≤ J.card := by simpa [Mat, Module.finrank_matrix] using hd
    omega
  obtain ⟨B,hB,hz⟩ := exists_nonzero_trace_annihilator T ht
  exact ⟨B,hB,fun i hi => hz _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)⟩

theorem SliceCover.corner (h : SliceCover U V W D J) (hc : J.card < 9) :
    ∃ F H : Submodule K (Fin 3 → K), finrank K F = 2 ∧ finrank K H = 2 ∧
    (∀ A ∈ D, A.transpose ∈ matricesInto F) ∧ (∀ A ∈ D, A ∈ matricesInto H) := by
  obtain ⟨B,hB,hb⟩ := few_separator V hc
  obtain ⟨C,hC,hc'⟩ := few_separator W hc
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hB
  have hct : C.transpose ≠ 0 := by simpa using hC
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hct
  change B p ≠ 0 at hp
  change C.transpose q ≠ 0 at hq
  have hb0 (A : Mat K) (hA : A ∈ D) : B * A = 0 := by
    rw [h A hA B]
    exact Finset.sum_eq_zero fun i hi => by rw [hb i hi,mul_zero,zero_smul]
  have hc0 (A : Mat K) (hA : A ∈ D) : A * C = 0 := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro M
    rw [← Matrix.mul_assoc, h A hA M, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_zero, trace_zero]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Matrix.smul_mul, Matrix.trace_smul, hc' i hi, smul_zero]
  have hf := finrank_coordinateHyperplane_add_one _ hp
  have hh := finrank_coordinateHyperplane_add_one _ hq
  rw [Fintype.card_fin] at hf hh
  refine ⟨coordinateHyperplane (B p), coordinateHyperplane (C.transpose q), by omega, by omega, ?_, ?_⟩
  · intro A hA
    rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    change (B * A) p j = 0
    rw [hb0 A hA]
    rfl
  · intro A hA
    rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    change (C.transpose q) ⬝ᵥ (A j) = 0
    rw [dotProduct_comm]
    change (A * C) j q = 0
    rw [hc0 A hA]
    rfl

theorem SliceCover.three_lower (h : SliceCover U V W D J) (hd : 3 ≤ finrank K D) :
    9 ≤ J.card := by
  classical
  by_contra! hs
  obtain ⟨F,H,hf,hh,hcol,hrow⟩ := h.corner hs
  obtain ⟨E,L,R,hE,hT,_,ht,_⟩ :=
    exists_rectangular_test_chart_rank D F H 2 2 hf hh hcol hrow
  let a : J → Matrix (Fin 2) (Fin 3) K →ₗ[K] K := fun i =>
    (slicePair (W i)).comp (mulLeftLinearMap (Fin 3) K R)
  let b : J → Matrix (Fin 3) (Fin 2) K →ₗ[K] K := fun i =>
    (slicePair (V i)).comp (mulRightLinearMap (Fin 3) K L)
  let c : J → Matrix (Fin 2) (Fin 2) K →ₗ[K] K := fun i => (slicePair (U i)).comp E
  have hd' := finrank_comap_of_injective_of_le_range E hE D hT
  have he (C : Matrix (Fin 2) (Fin 2) K) (hC : C ∈ D.comap E)
      (A : Matrix (Fin 2) (Fin 3) K) (B : Matrix (Fin 3) (Fin 2) K) :
      trace (C * (A * B)) = ∑ i : J, (a i A * b i B) * c i C := by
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
  have h3 : 3 ≤ finrank K (D.comap E) := by rw [hd']; exact hd
  have hb := partial_twoByTwo_dimension_lower (D.comap E) h3 a b c he
  have hc' : 3 * Fintype.card (Fin 3) + 3 ≤ Fintype.card J + 3 :=
    (Nat.add_le_add_left h3 _).trans hb
  simp only [Fintype.card_fin,Fintype.card_coe] at hc'
  omega

end R21
