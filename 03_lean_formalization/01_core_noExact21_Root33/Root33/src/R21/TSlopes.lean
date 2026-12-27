import R21.TDropPart
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} (S : Samples b)

noncomputable def mainForm (b : Family d) : Form K :=
  (readForm b.Y b.s b.p)⁻¹ • readForm b.Y b.s

theorem main_one (b : Family d) : mainForm b b.p = 1 := by
  rw [mainForm,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ (show readForm b.Y b.s b.p ≠ 0 from b.hsy)]

noncomputable def slopes (b : Family d) : Finset (Form K) := Finset.univ.image b.direction

def Good (t : ProfileCol K) : Prop :=
  S.P t ∧ mainForm b t ≠ 0 ∧ ∀ D ∈ slopes b, D b.p = 1 → D t ≠ 0

theorem good_dense : R21.Joint.Dense S.Good := by
  let L := (slopes b).filter (fun D => D b.p = 1)
  let H := poly (mainForm b) * ∏ D ∈ L, poly D
  have hH : H ≠ 0 := by
    intro he
    have hx := congrArg (eval b.p) he
    rw [map_mul,poly_eval,main_one,one_mul,map_prod,map_zero] at hx
    apply (Finset.prod_ne_zero_iff.mpr _ hx)
    intro D hD
    rw [poly_eval,(Finset.mem_filter.mp hD).2]
    exact one_ne_zero
  intro Q hQ
  obtain ⟨t,ht,hp⟩ := S.hd (Q*H) (mul_ne_zero hQ hH)
  unfold OpenAt H at ht
  rw [map_mul,map_mul,poly_eval,map_prod] at ht
  refine ⟨t,left_ne_zero_of_mul ht,hp,left_ne_zero_of_mul (right_ne_zero_of_mul ht),?_⟩
  intro D hD h1
  have hh := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (right_ne_zero_of_mul ht))
    D (Finset.mem_filter.mpr ⟨hD,h1⟩)
  rwa [poly_eval] at hh

theorem total_sum (t : ProfileCol K) (ht : S.P t) :
    S.total t = ∑ D ∈ slopes b, S.part D t := by
  rw [total,S.expansion t ht]
  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := slopes b) (g := b.direction) (f := fun i => S.term b.s i t)
      (fun i hi => Finset.mem_image_of_mem _ hi)).symm

theorem total_ne {t : ProfileCol K} (ht : S.Good t) : S.total t ≠ 0 := by
  apply mul_ne_zero _ (S.hv t ht.1).2.2.1
  intro hz
  exact ht.2.1 (by rw [mainForm,LinearMap.smul_apply,hz,smul_zero])

theorem normalized {D : Form K} (t : ProfileCol K) (h : S.part D t ≠ 0) : D b.p = 1 := by
  by_contra hn
  apply h
  unfold part
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  by_cases hz : b.row i b.p = 0
  · simp [term,hz]
  apply (hn _).elim
  rw [← hi',Family.direction,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hz]

variable [Infinite K]
theorem main_regular : RegularAt S.P (mainForm b) S.total := by
  have h := S.simple (main_one b)
  apply ((RegularAt.const (readForm b.Y b.s b.p)).mul h).congr
  intro t _
  rw [mainForm,LinearMap.smul_apply,smul_eq_mul,total,← mul_assoc,
    mul_inv_cancel_left₀ (show readForm b.Y b.s b.p ≠ 0 from b.hsy)]

theorem nonregular {t : ProfileCol K} (ht : S.Good t) {D : Form K} (hD : D ∈ slopes b)
    (hh : S.part D t ≠ 0) :
    D b.p = 1 ∧ D ≠ mainForm b ∧ ¬ RegularAt S.P D S.fp := by
  have h1 := S.normalized t hh
  have h0 : ¬ RegularAt S.P D S.total := fun h =>
    hh (S.drop_part h1 h t ht.1 (ht.2.2 D hD h1))
  exact ⟨h1,fun he => h0 (he.symm ▸ S.main_regular),fun h =>
    h0 ((RegularAt.lin (readForm b.Y b.s)).mul h)⟩

#print axioms good_dense
#print axioms total_sum
#print axioms main_regular
#print axioms nonregular
end Samples
end R21.Pole
