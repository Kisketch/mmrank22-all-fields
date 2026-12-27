import R21.CBlock
import R21.CCut
import MMRank.LinearSubstitution

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.strip_three (h : SliceCover U V W D J)
    (T : Submodule K (Mat K)) (ht : T ≤ D) (v : Fin 3 → K)
    (hz : ∀ A ∈ T, A *ᵥ v = 0) (P : Mat K) (hp : P ∈ D) (hn : P *ᵥ v ≠ 0) :
    ∃ (S : Finset (Fin 21)) (Z : Terms K), S ⊆ J ∧ S.card + 3 = J.card ∧ SliceCover U V Z T S := by
  classical
  let R : Mat K × (Fin 3 → K) →ₗ[K] Mat K :=
    LinearMap.fst K _ _ + (vecMulVecBilin K K v).comp (LinearMap.snd K _ _)
  let a : J → Mat K × (Fin 3 → K) →ₗ[K] K := fun i => (slicePair (W i)).comp R
  have sep (y : Fin 3 → K) (hy : ∀ i, a i (0,y) = 0) : y = 0 := by
    have hw (i : Fin 21) (hi : i ∈ J) : trace (W i * vecMulVec v y) = 0 := by
      have hi' := hy ⟨i,hi⟩
      change trace (((0 : Mat K) + vecMulVec v y) * W i) = 0 at hi'
      rwa [zero_add,trace_mul_comm] at hi'
    have hzero (B : Mat K) : y ⬝ᵥ (B *ᵥ (P *ᵥ v)) = 0 := by
      rw [Matrix.mulVec_mulVec,dotProduct_comm,← trace_vecMulVec,← Matrix.mul_vecMulVec,
        h P hp B, Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_eq_zero fun i hi => by rw [Matrix.smul_mul,trace_smul,hw i hi,smul_zero]
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ hn
    funext j
    have e := hzero (vecMulVec (Pi.single j 1) u)
    rw [vecMulVec_mulVec,hu] at e
    simpa using e
  obtain ⟨G,L,hg,hl⟩ := exists_linear_substitution a sep
  let R' : Mat K →ₗ[K] Mat K := LinearMap.id + (vecMulVecBilin K K v).comp L
  choose Z hZ using fun i => (exists_unique_trace_representation ((slicePair (W i)).comp R')).exists
  let E : J ↪ Fin 21 := ⟨Subtype.val,Subtype.val_injective⟩
  let B := G.toFinset.map E
  have hb : B ⊆ J := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hb3 : B.card = 3 := by
    rw [show B = G.toFinset.map E from rfl, Finset.card_map, ← Set.ncard_eq_toFinset_card',
      hg, Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  refine ⟨J \ B,Z,Finset.sdiff_subset,?_,?_⟩
  · rw [← hb3, Finset.card_sdiff_add_card_eq_card hb]
  intro A hA M
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro C
  have he : trace (C * (M * A)) = trace (R' C * (M * A)) := by
    change _ = trace ((C + vecMulVec v (L C)) * (M * A))
    rw [add_mul,trace_add,trace_mul_comm (vecMulVec v (L C)),mul_vecMulVec,
      ← Matrix.mulVec_mulVec,hz A hA,Matrix.mulVec_zero,zero_vecMulVec,trace_zero,add_zero]
  rw [he,h A (ht hA) M,Matrix.mul_sum,trace_sum,Matrix.mul_sum,trace_sum]
  simp only [Matrix.mul_smul,trace_smul]
  have hrep (i : Fin 21) : trace (R' C * W i) = trace (C * Z i) := hZ i C
  simp only [hrep]
  symm
  apply Finset.sum_subset Finset.sdiff_subset
  intro i hi hn'
  have hi' : i ∈ B := by
    by_contra hnot
    exact hn' (Finset.mem_sdiff.mpr ⟨hi,hnot⟩)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi'
  have hv : trace (R' C * W (E j)) = 0 := hl j (Set.mem_toFinset.mp hj) C
  rw [← hrep,hv,smul_zero]

theorem SliceCover.four_with_read (h : SliceCover U V W D J)
    (T : Submodule K (Mat K)) (ht : T ≤ D) (v : Fin 3 → K)
    (hz : ∀ A ∈ T, A *ᵥ v = 0) (P : Mat K) (hp : P ∈ D) (hn : P *ᵥ v ≠ 0)
    (hd : 3 ≤ finrank K T) : 12 ≤ J.card := by
  obtain ⟨S,Z,_,hc,hs⟩ := h.strip_three T ht v hz P hp hn
  have := hs.three_lower hd
  omega

theorem SliceCover.five_with_read (h : SliceCover U V W D J)
    (T : Submodule K (Mat K)) (ht : T ≤ D) (v : Fin 3 → K)
    (hz : ∀ A ∈ T, A *ᵥ v = 0) (P : Mat K) (hp : P ∈ D) (hn : P *ᵥ v ≠ 0)
    (hd : 4 ≤ finrank K T) : 13 ≤ J.card := by
  obtain ⟨S,Z,_,hc,hs⟩ := h.strip_three T ht v hz P hp hn
  have := hs.dim_plus_six (by omega)
  omega

end R21
