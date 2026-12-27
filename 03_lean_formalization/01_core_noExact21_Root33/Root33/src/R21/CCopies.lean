import R21.CSlice
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
open Matrix Module
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K]

abbrev CopyIndex := Fin 3 × Fin 3

def copies (X : Mat K) : Matrix CopyIndex CopyIndex K :=
  Matrix.of fun r c => if r.2 = c.2 then X r.1 c.1 else 0

def copyLeft (V : Mat K) : CopyIndex → K := fun r => V r.1 r.2
def copyRight (W : Mat K) : CopyIndex → K := fun c => W c.2 c.1

theorem SliceCover.copies_eq {U V W : Terms K} {D : Submodule K (Mat K)}
    {J : Finset (Fin 21)} (h : SliceCover U V W D J) (X : Mat K) (hX : X ∈ D) :
    copies X = ∑ i ∈ J, trace (U i * X) • vecMulVec (copyLeft (V i)) (copyRight (W i)) := by
  ext r c
  have he := congrArg (fun M : Mat K => M c.2 c.1) (h X hX (Matrix.single r.2 r.1 1))
  change (Matrix.single r.2 r.1 (1 : K) * X) c.2 c.1 = _ at he
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_mul_single,
    MulOpposite.op_one, one_smul, mul_assoc] at he
  simp only [copies, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec, copyLeft, copyRight]
  refine Eq.trans ?_ he
  by_cases hrc : r.2 = c.2
  · simp [Matrix.mul_apply, Matrix.single_apply, hrc]
  · simp [Matrix.mul_apply, hrc]

theorem Exact21.eight_to_copies {U V W : Terms K} (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (hE : finrank K E = 4)
    (I : Finset (Fin 21)) (hc : I.card = 8) (hI : ∀ i ∈ I, U i ∈ E) :
    finrank K (sliceSpace E) = 5 ∧ Iᶜ.card = 13 ∧
    ∀ X ∈ sliceSpace E, copies X =
      ∑ i ∈ Iᶜ, trace (U i * X) • vecMulVec (copyLeft (V i)) (copyRight (W i)) := by
  obtain ⟨hd, hj, hs⟩ := h.eight_to_thirteen E hE I hc hI
  exact ⟨hd,hj,fun X hX => hs.copies_eq X hX⟩

section Margin
variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

noncomputable def margin (L : Matrix a b K) (R : Matrix b c K) : ℕ :=
  finrank K ((L * R).mulVecLin.ker.map R.mulVecLin)

theorem margin_rank (L : Matrix a b K) (R : Matrix b c K) :
    margin L R + (L * R).rank = R.rank := by
  have hk : R.mulVecLin.ker ≤ (L * R).mulVecLin.ker := by
    intro x hx
    change R *ᵥ x = 0 at hx
    change (L * R) *ᵥ x = 0
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have he := (R.mulVecLin.domRestrict (L * R).mulVecLin.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq (L * R).mulVecLin.ker, Submodule.map_comap_subtype] at he
  rw [inf_eq_right.mpr hk] at he
  have h1 := R.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (L * R).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at h1 h2
  unfold margin
  omega

theorem margin_bound (L : Matrix a b K) (R : Matrix b c K) :
    (L * R).rank + margin L R + margin Rᵀ Lᵀ ≤ Fintype.card b := by
  have hi : (L * R).mulVecLin.ker.map R.mulVecLin ≤ L.mulVecLin.ker := by
    rintro _ ⟨x,hx,rfl⟩
    change L *ᵥ (R *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec]
    exact hx
  have hm : margin L R ≤ finrank K L.mulVecLin.ker := Submodule.finrank_mono hi
  have ht := margin_rank Rᵀ Lᵀ
  rw [← Matrix.transpose_mul, Matrix.rank_transpose, Matrix.rank_transpose] at ht
  have hd := L.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hd
  omega

theorem no_small_factor (L : Matrix a b K) (R : Matrix b c K)
    (hm : Fintype.card b ≤ 78) (hk : 75 ≤ (L * R).rank)
    (hr : 2 ≤ margin L R) (hl : 2 ≤ margin Rᵀ Lᵀ) : False := by
  have := margin_bound L R
  omega

end Margin
end R21
