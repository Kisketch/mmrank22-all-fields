import R21.CCut

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def crossDiff (P : (Mat K)ˣ) (B C : Mat K) : Mat K :=
  B * (↑P⁻¹ : Mat K) * C - C * (↑P⁻¹ : Mat K) * B

theorem three_kernel (P : (Mat K)ˣ) (B C : Mat K) :
    finrank K (threeSliceLinear (rightSlice (P : Mat K)) (rightSlice B) (rightSlice C)).ker +
      3 * (crossDiff P B C).rank ≤ 9 := by
  let T := threeSliceLinear (rightSlice (P : Mat K)) (rightSlice B) (rightSlice C)
  let A := crossDiff P B C
  let g : T.ker →ₗ[K] Mat K := (LinearMap.proj 0).comp T.ker.subtype
  have relations (x : T.ker) :
      x.val 1 = x.val 0 * B * (↑P⁻¹ : Mat K) ∧
      x.val 2 = x.val 0 * C * (↑P⁻¹ : Mat K) ∧ x.val 0 * A = 0 := by
    have h : T x.val = 0 := x.property
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    change x.val 1 * C - x.val 2 * B = 0 at h0
    change x.val 2 * (P : Mat K) - x.val 0 * C = 0 at h1
    change x.val 0 * B - x.val 1 * (P : Mat K) = 0 at h2
    have e1 : x.val 1 = x.val 0 * B * (↑P⁻¹ : Mat K) := by
      rw [sub_eq_zero.mp h2, Matrix.mul_assoc,Units.mul_inv,mul_one]
    have e2 : x.val 2 = x.val 0 * C * (↑P⁻¹ : Mat K) := by
      rw [← sub_eq_zero.mp h1, Matrix.mul_assoc,Units.mul_inv,mul_one]
    rw [e1,e2] at h0
    refine ⟨e1,e2,?_⟩
    simpa only [A,crossDiff,mul_sub, Matrix.mul_assoc] using h0
  have hi : Function.Injective g := by
    intro x y he
    change x.val 0 = y.val 0 at he
    apply Subtype.ext
    funext i
    fin_cases i
    · exact he
    · exact (relations x).1.trans (by rw [he,← (relations y).1]; rfl)
    · exact (relations x).2.1.trans (by rw [he,← (relations y).2.1]; rfl)
  have hr : g.range ≤ matricesInto (S := Fin 3) A.vecMulLinear.ker := by
    rintro _ ⟨x,rfl⟩
    rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le]
    rintro _ ⟨r,rfl⟩
    change (x.val 0 * A) r = 0
    rw [(relations x).2.2]
    rfl
  have hd := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj hi, finrank_matricesInto, Fintype.card_fin] at hd
  have hf := A.vecMulLinear.finrank_range_add_finrank_ker
  rw [← MMRank.matrix_rank_eq_finrank_rowRange, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hf
  change finrank K T.ker + 3 * A.rank ≤ 9
  omega

theorem SliceCover.commutator_bound (h : SliceCover U V W D J)
    (P : (Mat K)ˣ) (B C : Mat K) (hp : (P : Mat K) ∈ D) (hb : B ∈ D) (hc : C ∈ D) :
    18 + 3 * (crossDiff P B C).rank ≤ 2 * J.card := by
  have hu := h.three_slices (P : Mat K) B C hp hb hc
  have hk := three_kernel P B C
  have hd := (threeSliceLinear (rightSlice (P : Mat K)) (rightSlice B)
    (rightSlice C)).finrank_range_add_finrank_ker
  have he : finrank K (Fin 3 → Mat K) = 27 := by
    simp [Mat,Module.finrank_pi_fintype,Module.finrank_matrix]
  rw [he] at hd
  omega

theorem SliceCover.noncommutative_lower (h : SliceCover U V W D J)
    (P : (Mat K)ˣ) (B C : Mat K) (hp : (P : Mat K) ∈ D) (hb : B ∈ D) (hc : C ∈ D)
    (hq : 2 ≤ (crossDiff P B C).rank) : 12 ≤ J.card := by
  have := h.commutator_bound P B C hp hb hc
  omega

end R21
