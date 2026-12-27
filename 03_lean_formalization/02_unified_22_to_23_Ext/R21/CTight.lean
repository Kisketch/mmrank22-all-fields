import R21.CJoin

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.tight (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (hc : J.card = 13) (hr : 26 ≤ (koszul X).rank)
    (x : Three K) (hx : triplicate (flat X) x = 0) (i : Fin 21) (hi : i ∈ J) :
    wedgeTwo (weights X (U i)) (readCopy (W i) x) = 0 := by
  let H (i : J) := (wedgeTwo (weights X (U i))).range
  let a : Three K →ₗ[K] (∀ i : J, H i) :=
    LinearMap.pi (fun i => (wedgeTwo (weights X (U i))).rangeRestrict.comp (readCopy (W i)))
  let b : (∀ i : J, H i) →ₗ[K] Three K :=
    { toFun := fun y => ∑ i : J, writeCopy (V i) (y i).val
      map_add' := by intro y z; simp [Finset.sum_add_distrib]
      map_smul' := by intro c y; simp [Finset.smul_sum] }
  have hf : triplicate (flat X) = b.comp a := by
    rw [h.flat_sum X hX]
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply, ← Finset.sum_attach]
    rfl
  have hm : (triplicate (flat X)).range ≤ b.range := by
    rw [hf]
    exact LinearMap.range_comp_le_range _ _
  have hu := Submodule.finrank_mono hm
  rw [triplicate_rank] at hu
  have hd := b.finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at hd
  have hi6 : (∑ j : J, finrank K (H j)) ≤ ∑ _j : J, 6 :=
    Finset.sum_le_sum fun j _ => wedgeTwo_bound (weights X (U j))
  have hcard : (∑ _j : J, (6 : ℕ)) = 78 := by simp [hc]
  have hl := koszul_rank_le_flat X
  have hk : finrank K b.ker = 0 := by omega
  have hbi := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
  have he : a x = 0 := hbi (by rw [map_zero]; exact (DFunLike.congr_fun hf x).symm.trans hx)
  exact congrArg Subtype.val (congrFun he (⟨i,hi⟩ : J))

theorem SliceCover.active (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (hc : J.card = 13) (hr : 25 ≤ (koszul X).rank)
    (i : Fin 21) (hi : i ∈ J) : ∃ k, trace (U i * X k) ≠ 0 := by
  by_contra! hz
  let F := Submodule.span K (Set.range X)
  have hF : F ≤ D := Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hX k)
  have hm : F ≤ (slicePair (U i)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change trace (X k * U i) = 0
    rw [trace_mul_comm, hz]
  have he : SliceCover U V W F (J.erase i) := by
    intro A hA B
    rw [h A (hF hA) B]
    have hzero : trace (A * U i) = 0 := hm hA
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro j hj hj'
    have hji : j = i := by
      by_contra hne
      exact hj' (Finset.mem_erase.mpr ⟨hne,hj⟩)
    subst j
    rw [trace_mul_comm, hzero, zero_mul, zero_smul]
  have hb := he.flat_bound X (fun k => Submodule.subset_span (Set.mem_range_self k))
  rw [Finset.card_erase_of_mem hi,hc] at hb
  have := koszul_rank_le_flat X
  omega

end R21
