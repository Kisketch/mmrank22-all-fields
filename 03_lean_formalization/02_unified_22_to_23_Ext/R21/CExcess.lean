import R21.CResidual

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def projectEntry (T : Mat K) (a b : Fin 3) : Mat K →ₗ[K] Mat K where
  toFun Y := Y - ((T a b)⁻¹ * Y a b) • T
  map_add' := by
    intro X Y
    simp only [Matrix.add_apply,mul_add,add_smul]
    abel
  map_smul' := by
    intro c X
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul]
    rw [mul_left_comm]

theorem SliceCover.remove_extra (h : SliceCover U V W D J)
    (a b : Fin 3) (hz : ∀ A ∈ D, ∀ r, A r b = 0)
    (i : Fin 21) (hi : W i a b ≠ 0) :
    SliceCover U V (fun j => projectEntry (W i) a b (W j)) D (J.erase i) := by
  let f := projectEntry (W i) a b
  have hi0 : f (W i) = 0 := by
    change W i - ((W i a b)⁻¹ * W i a b) • W i = 0
    rw [inv_mul_cancel₀ hi, one_smul, sub_self]
  intro X hX B
  have hx : f (B * X) = B * X := by
    have he : (B * X) a b = 0 := by simp [Matrix.mul_apply,hz X hX]
    change B * X - ((W i a b)⁻¹ * (B * X) a b) • W i = _
    rw [he,mul_zero,zero_smul,sub_zero]
  have he := congrArg f (h X hX B)
  rw [hx,map_sum] at he
  simp only [map_smul] at he
  refine he.trans ?_
  symm
  apply Finset.sum_subset (Finset.erase_subset _ _)
  intro j hj hj'
  have hji : j = i := by
    by_contra hne
    exact hj' (Finset.mem_erase.mpr ⟨hne,hj⟩)
  subst j
  change (trace (U i * X) * trace (V i * B)) • f (W i) = 0
  rw [hi0,smul_zero]

theorem SliceCover.off_cost (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (s : Fin 10) (b : Fin 3) (hz : ∀ k, Outside s k → ∀ d, X k d b = 0)
    (hd : 3 ≤ finrank K (offSpace X s))
    (T : Finset (Fin 21)) (ht : T ⊆ J)
    (hv : ∀ i ∈ J, i ∉ T → ∀ k, Outside s k → trace (U i * X k) = 0) :
    9 ≤ T.card ∧ (T.card = 9 → ∀ i ∈ T, ∀ a, W i a b = 0) := by
  have hf : offSpace X s ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,_,rfl⟩
    exact hX k
  have hh : SliceCover U V W (offSpace X s) T := by
    intro A hA B
    rw [h A (hf hA) B]
    symm
    apply Finset.sum_subset ht
    intro i hi hn
    have hk : offSpace X s ≤ (slicePair (U i)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,ho,rfl⟩
      change trace (X k * U i) = 0
      rw [trace_mul_comm,hv i hi hn k ho]
    have he : trace (A * U i) = 0 := hk hA
    rw [trace_mul_comm,he,zero_mul,zero_smul]
  refine ⟨hh.three_lower hd,?_⟩
  intro h9 i hi a
  by_contra hne
  have he : ∀ A ∈ offSpace X s, ∀ r, A r b = 0 := by
    intro A hA r
    induction hA using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,hk,rfl⟩ := hy
      exact hz k hk r
    | zero => rfl
    | add A B _ _ ha hb => simp [ha,hb]
    | smul c A _ ha => simp [ha]
  have hl := (hh.remove_extra a b he i hne).three_lower hd
  rw [Finset.card_erase_of_mem hi,h9] at hl
  omega

end R21
