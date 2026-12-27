import R21.CThree
import MMRank.ThreeSliceFlattening

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.cut (h : SliceCover U V W D J) (i : Fin 21) :
    ∃ F : Submodule K (Mat K), F ≤ D ∧ finrank K D ≤ finrank K F + 1 ∧
    (∀ A ∈ F, trace (U i * A) = 0) ∧ SliceCover U V W F (J.erase i) := by
  let f := (slicePair (U i)).domRestrict D
  let F := f.ker.map D.subtype
  have hsub : F ≤ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hz : ∀ A ∈ F, trace (U i * A) = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [trace_mul_comm]
    exact hx
  refine ⟨F,hsub,?_,hz,?_⟩
  · have hr := f.finrank_range_add_finrank_ker
    have hm := f.range.finrank_le
    rw [Module.finrank_self] at hm
    have he : finrank K F = finrank K f.ker := D.finrank_map_subtype_eq f.ker
    rw [he,← hr,Nat.add_comm]
    exact Nat.add_le_add_left hm _
  · intro A hA B
    rw [h A (hsub hA) B]
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro j hj hj'
    have hji : j = i := by
      by_contra hne
      exact hj' (Finset.mem_erase.mpr ⟨hne,hj⟩)
    subst j
    rw [hz A hA,zero_mul,zero_smul]

theorem SliceCover.dim_plus_six (h : SliceCover U V W D J) (hd : 3 ≤ finrank K D) :
    finrank K D + 6 ≤ J.card := by
  suffices ∀ n : ℕ, 3 + n ≤ finrank K D → 9 + n ≤ J.card by
    have := this (finrank K D - 3) (by omega)
    omega
  intro n
  clear hd
  induction n generalizing D J with
  | zero => intro h3; exact h.three_lower h3
  | succ n ih =>
    intro hn
    have hj := h.three_lower (by omega)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    obtain ⟨F,_,hf,_,hcut⟩ := h.cut i
    have ht := ih hcut (by omega)
    rw [Finset.card_erase_of_mem hi] at ht
    omega

def rightSlice (X : Mat K) : Mat K →ₗ[K] Mat K := mulRightLinearMap (Fin 3) K X

theorem SliceCover.three_slices (h : SliceCover U V W D J)
    (A B C : Mat K) (ha : A ∈ D) (hb : B ∈ D) (hc : C ∈ D) :
    finrank K (threeSliceLinear (rightSlice A) (rightSlice B) (rightSlice C)).range ≤
      2 * J.card := by
  let a : J → Mat K →ₗ[K] K := fun i => slicePair (V i)
  let w : J → Mat K := fun i => W i
  let p (X : Mat K) (i : J) := trace (U i * X)
  have he (X : Mat K) (hx : X ∈ D) :
      rightSlice X = ∑ i : J, p X i • (a i).smulRight (w i) := by
    apply LinearMap.ext
    intro M
    change M * X = _
    rw [h X hx M, ← Finset.sum_attach, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (trace (U i * X) * trace (V i * M)) • W i =
      trace (U i * X) • trace (M * V i) • W i
    rw [trace_mul_comm (V i), smul_smul]
  rw [he A ha, he B hb, he C hc, ← Fintype.card_coe]
  exact threeSlice_rank_le_twice_length a w (p A) (p B) (p C)

theorem SliceCover.exclude_large_slice (h : SliceCover U V W D J)
    (A B C : Mat K) (ha : A ∈ D) (hb : B ∈ D) (hc : C ∈ D)
    (hr : 23 ≤ finrank K (threeSliceLinear (rightSlice A) (rightSlice B) (rightSlice C)).range) :
    12 ≤ J.card := by
  have := h.three_slices A B C ha hb hc
  omega

end R21
