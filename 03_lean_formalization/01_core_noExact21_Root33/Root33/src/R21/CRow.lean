import R21.CSingular
import MMRank.LinearSubstitution
import MMRank.PhysicalConductor

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.whole_row (h : SliceCover U V W D J)
    (hs : FullSides D) (p : Fin 3 → K) (hp : p ≠ 0)
    (hr : ∀ q, vecMulVec p q ∈ D) : 15 ≤ J.card := by
  classical
  let g : Mat K →ₗ[K] (Fin 3 → K) :=
    { toFun := fun B => B *ᵥ p
      map_add' := by intro A B; rw [Matrix.add_mulVec]
      map_smul' := by intro c B; simp [Matrix.smul_mulVec] }
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ hp
  let s : (Fin 3 → K) →ₗ[K] Mat K :=
    { toFun := fun x => vecMulVec x u
      map_add' := by intro x y; ext i j; simp [vecMulVec,add_mul]
      map_smul' := by intro c x; ext i j; simp [vecMulVec,mul_assoc] }
  have gs (x) : g (s x) = x := by
    change vecMulVec x u *ᵥ p = x
    rw [vecMulVec_mulVec,hu,MulOpposite.op_one,one_smul]
  have hg : Function.Surjective g := fun x => ⟨s x,gs x⟩
  have hd := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,show finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at hd
  let R : (Fin 3 → K) × g.ker →ₗ[K] Mat K :=
    s.comp (LinearMap.fst K _ _) + g.ker.subtype.comp (LinearMap.snd K _ _)
  let a : J → (Fin 3 → K) × g.ker →ₗ[K] K := fun i => (slicePair (V i)).comp R
  have sep (y : g.ker) (hy : ∀ i, a i (0,y) = 0) : y = 0 := by
    apply Subtype.ext
    apply hs.1
    intro A hA
    rw [h A hA y.val]
    apply Finset.sum_eq_zero
    intro i hi
    have hh := hy (⟨i,hi⟩ : J)
    change trace ((s 0 + y.val) * V i) = 0 at hh
    rw [map_zero,zero_add,trace_mul_comm] at hh
    rw [hh,mul_zero,zero_smul]
  obtain ⟨G,L,hg6,hl⟩ := exists_linear_substitution a sep
  let E : J ↪ Fin 21 := ⟨Subtype.val,Subtype.val_injective⟩
  let B := G.toFinset.map E
  have hb : B ⊆ J := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hb6 : B.card = 6 := by
    rw [show B = G.toFinset.map E from rfl,Finset.card_map,← Set.ncard_eq_toFinset_card',hg6]
    omega
  have h9 : 9 ≤ (J \ B).card := by
    by_contra! hn
    obtain ⟨C,hC,hc⟩ := few_separator W hn
    have hz (x q : Fin 3 → K) : trace (vecMulVec x q * C) = 0 := by
      let A := s x + (L x).val
      have ha : A *ᵥ p = x := by
        change g (s x + (L x).val) = _
        rw [map_add,gs,show g (L x).val = 0 from (L x).property,add_zero]
      have he := h _ (hr q) A
      rw [Matrix.mul_vecMulVec,ha] at he
      rw [he,Matrix.sum_mul,trace_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Matrix.smul_mul,trace_smul]
      by_cases hbi : i ∈ B
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hbi
        have hv : trace (A * V (E j)) = 0 := hl j (Set.mem_toFinset.mp hj) x
        rw [trace_mul_comm _ A,hv,mul_zero,zero_smul]
      · rw [hc i (Finset.mem_sdiff.mpr ⟨hi,hbi⟩), smul_zero]
    apply hC
    ext i j
    have hh := hz (Pi.single j 1) (Pi.single i 1)
    rw [← Matrix.single_eq_single_vecMulVec_single,trace_single_mul,one_smul] at hh
    exact hh
  rw [Finset.card_sdiff_of_subset hb] at h9
  omega

end R21
