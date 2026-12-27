import R21.SpanRewrite
import R21.MixChoice
import R21.MixThree
set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem smul_left_outer {K : Type*} [Field K] (c : K) (p s : Vec K) :
    c • vecMulVec p s = vecMulVec (c • p) s := by
  ext; simp [vecMulVec,mul_assoc]

theorem smul_right_outer {K : Type*} [Field K] (c : K) (p s : Vec K) :
    c • vecMulVec p s = vecMulVec p (c • s) := by
  ext; simp [vecMulVec,mul_left_comm]

theorem atom_sum_right {K I : Type*} [Field K] [Fintype I] (P : Mat K)
    (V : I → Mat K) (a : I → K) :
    (∑ i, a i • atom P (V i)) = atom P (∑ i, a i • V i) := by
  funext A B
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom,weight_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem diagonal_mixed {K I : Type*} [Field K] [Fintype I]
    (P Q : Mat K) (V : I → Mat K) (a b l : I → K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hl : ∑ i, l i • V i = 0) :
    (∑ i, a i • atom ((l i / b i) • P + (l i / a i) • Q) (V i)) =
      atom P (∑ i, (l i * (a i / b i)) • V i) := by
  have aux (i : I) :
      a i • atom ((l i / b i) • P + (l i / a i) • Q) (V i) =
        (l i * (a i / b i)) • atom P (V i) + l i • atom Q (V i) := by
    rw [atom_left,smul_add,smul_smul,smul_smul,
      show a i * (l i / b i) = l i * (a i / b i) by ring,
      show a i * (l i / a i) = l i by rw [mul_div_cancel₀ _ (ha i)]]
  simp only [aux,Finset.sum_add_distrib,atom_sum_right,hl]
  have hzero : atom Q (0 : Mat K) = 0 := by
    funext A B
    simp [atom,weight]
  rw [hzero,add_zero]

theorem mixed_triple_reduce {K I : Type*} [Field K] [Fintype I]
    (hI : Fintype.card I = 3)
    (P Q : Mat K) (U V : I → Mat K) (a b l : I → K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hl : ∑ i, l i • V i = 0)
    (hu : ∀ i, U i = (l i / b i) • P + (l i / a i) • Q)
    (hcover : ∀ r s : K, ∃ i, a i / b i ≠ r ∧ a i / b i ≠ s)
    (k i : I) :
    atom (U i) (V i) ∈ Submodule.span K
      {atom P (∑ j, (l j * (a j / b j)) • V j),
        atom Q (∑ j, (l j * (b j / a j)) • V j), atom (U k) (V k)} := by
  have h1 := diagonal_mixed P Q V a b l ha hb hl
  have h2 := diagonal_mixed Q P V b a l hb ha hl
  have hxa : (∑ i, a i • atom (U i) (V i)) =
      atom P (∑ j, (l j * (a j / b j)) • V j) := by
    simp only [hu]; exact h1
  have hxb : (∑ i, b i • atom (U i) (V i)) =
      atom Q (∑ j, (l j * (b j / a j)) • V j) := by
    refine Eq.trans (Finset.sum_congr rfl ?_) h2
    intro j _
    rw [hu,add_comm]
  rw [← hxa,← hxb]
  exact mixed_three_span hI a b (fun t => atom (U t) (V t)) hb hcover k i

#print axioms mixed_triple_reduce
end R21.Outside
