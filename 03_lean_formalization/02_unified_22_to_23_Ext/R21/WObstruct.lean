import R21.WEigen
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J]

def Blocks (U V W : J → Box K) : Prop :=
  ∀ (a : J → K) (p q : Fin 3),
    let T := Fintype.linearCombination K W a
    (fun j => (a j • (1 : Box K) - V j * T * U j) p q) ∈
      (Fintype.linearCombination K W).ker

theorem Blocks.visible {U V W : J → Box K}
    (h : Blocks U V W) (hn : ∀ i, W i ≠ 0) (hc : 4 ≤ Fintype.card J)
    (i : J) : Active (Fintype.linearCombination K W).ker i := by
  by_contra hh
  have hid (a : J → K) :
      a i • (1 : Box K) = V i * Fintype.linearCombination K W a * U i := by
    apply sub_eq_zero.mp
    ext p q
    by_contra hz
    exact hh ⟨_,h a p q,hz⟩
  have hd : (1 : Box K) = V i * W i * U i := by
    simpa [Fintype.linearCombination_apply,Pi.single_apply] using hid (Pi.single i 1)
  have ht := congrArg Matrix.det hd
  rw [det_mul,det_mul,det_one] at ht
  have hne : (V i).det * (W i).det * (U i).det ≠ 0 := by rw [← ht];exact one_ne_zero
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hne
  have hv := (Matrix.isUnit_iff_isUnit_det (V i)).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp h1).1)
  have hu := (Matrix.isUnit_iff_isUnit_det (U i)).mpr (isUnit_iff_ne_zero.mpr h2)
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have hj' : (0 : Box K) = V i * W j * U i := by
    simpa [Fintype.linearCombination_apply,Pi.single_apply,hj.symm] using hid (Pi.single j 1)
  have hz := congrArg (fun X : Box K => hv.unit.inv * X * hu.unit.inv) hj'
  apply hn j
  have hvl : hv.unit.inv * V i = 1 := hv.unit.inv_val
  have hur : U i * hu.unit.inv = 1 := hu.unit.val_inv
  rw [Matrix.mul_zero,Matrix.zero_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hvl,Matrix.one_mul,
    Matrix.mul_assoc,hur,Matrix.mul_one] at hz
  exact hz.symm

end R21.W
