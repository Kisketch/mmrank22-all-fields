import R21.TSimplePole
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} (S : Samples b)

noncomputable def part (D : Form K) (t : ProfileCol K) : K :=
  ∑ i ∈ Finset.univ.filter (fun i => b.direction i = D), S.term b.s i t

noncomputable def numerator (D : Form K) : MvPolynomial (Fin 3) K :=
  ∑ i ∈ Finset.univ.filter (fun i => b.direction i = D),
    poly (readForm (d.U i) b.s) * poly (b.height i) * C (S.coeff i)

noncomputable abbrev total (t : ProfileCol K) := readForm b.Y b.s t * S.fp t

variable {D : Form K} [Infinite K]

theorem part_mul (hD : D b.p = 1) (t : ProfileCol K) (ht : S.P t) :
    D t * S.part D t = eval t (S.numerator D) := by
  rw [part,Finset.mul_sum,numerator,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,map_mul,poly_eval,poly_eval,eval_C]
  exact S.on_direction hD _ i (Finset.mem_filter.mp hi).2 t ht

theorem shift_num (D : Form K) (t : ProfileCol K) (r : K) :
    eval (t - r • b.p) (S.numerator D) = eval t (S.numerator D) := by
  unfold numerator
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp : b.height i b.p = 0 := by
    change (d.V i *ᵥ b.T) ⬝ᵥ (b.p ⨯₃ b.p) = 0
    rw [cross_self,dotProduct_zero]
  simp only [map_mul,poly_eval,eval_C,map_sub,map_smul,smul_eq_mul,hp,mul_zero,sub_zero]
  by_cases h0 : b.s ⬝ᵥ (d.U i *ᵥ b.p) = 0
  · rw [show readForm (d.U i) b.s b.p = 0 from h0,mul_zero,sub_zero]
  obtain ⟨v,hv⟩ := b.hcol i h0
  have hT : b.height i t = 0 := by
    change (d.V i *ᵥ b.T) ⬝ᵥ (b.p ⨯₃ t) = 0
    rw [hv,vecMulVec_mulVec,op_smul_eq_smul,smul_dotProduct,dot_self_cross,smul_zero]
  rw [hT,mul_zero,mul_zero]

theorem horizontal_zero (A : Form K) (hA : A b.p = 1) (D : Form K)
    (f : ProfileCol K → K) (hr : RegularAt S.P A f)
    (he : ∀ t, S.P t → A t * f t = eval t (S.numerator D)) :
    ∀ t, eval t (S.numerator D) = 0 := by
  intro t
  rw [← S.shift_num D t (A t)]
  exact hr.eval_zero S.hd _ he _ (by rw [map_sub,map_smul,hA,smul_eq_mul,mul_one,sub_self])

theorem drop_part (hD : D b.p = 1) (h : RegularAt S.P D S.total) :
    ∀ t, S.P t → D t ≠ 0 → S.part D t = 0 := by
  let O := Finset.univ.filter (fun i => ¬ b.direction i = D)
  have ho : RegularAt S.P D (fun t => ∑ i ∈ O, S.term b.s i t) :=
    RegularAt.sum O (S.term b.s) (fun i hi => S.away hD _ i (Finset.mem_filter.mp hi).2)
  have hr : RegularAt S.P D (S.part D) := by
    apply (h.sub ho).congr
    intro t ht
    rw [sub_eq_iff_eq_add,total,S.expansion t ht]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => b.direction i = D) (fun i => S.term b.s i t)).symm
  have hz := S.horizontal_zero D hD D _ hr (S.part_mul hD)
  intro t ht hne
  exact (mul_eq_zero.mp ((S.part_mul hD t ht).trans (hz t))).resolve_left hne

#print axioms part_mul
#print axioms shift_num
#print axioms horizontal_zero
#print axioms drop_part
end Samples
end R21.Pole
