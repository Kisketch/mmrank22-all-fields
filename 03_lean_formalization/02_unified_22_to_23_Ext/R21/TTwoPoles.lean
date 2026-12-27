import R21.TSlopes
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} (S : Samples b)

variable [Infinite K]

def IsPole (D : Form K) : Prop := D b.p = 1 ∧ ¬ RegularAt S.P D S.fp

theorem two_poles : ∃ D E : Form K, S.IsPole D ∧ S.IsPole E ∧ D ≠ E := by
  obtain ⟨t,_,ht⟩ := S.good_dense 1 one_ne_zero
  have hs := S.total_ne ht
  rw [S.total_sum t ht.1] at hs
  obtain ⟨D,hD,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨h1,hne,hpole⟩ := S.nonregular ht hD hd
  have hP : S.IsPole D := ⟨h1,hpole⟩
  by_contra hno
  have huniq (E : Form K) (he : S.IsPole E) : D = E := by
    by_contra h'
    exact hno ⟨D,E,hP,he,h'⟩
  have hm : RegularAt S.P (mainForm b) S.fp := by
    by_contra hh
    exact hne (huniq _ ⟨main_one b,hh⟩)
  have only (v : ProfileCol K) (hv : S.Good v) : S.total v = S.part D v := by
    rw [S.total_sum v hv.1]
    apply Finset.sum_eq_single_of_mem D hD
    intro E hE hED
    by_contra h0
    obtain ⟨he,_,hp⟩ := S.nonregular hv hE h0
    exact hED (huniq _ ⟨he,hp⟩).symm
  let a := readForm b.Y b.s b.p
  have ha : a ≠ 0 := b.hsy
  let g := fun v => D v * (a * S.fp v)
  have hg : RegularAt S.Good (mainForm b) g := by
    obtain ⟨U,N,hU,hN⟩ := (RegularAt.lin D).mul ((RegularAt.const a).mul hm)
    exact ⟨U,N,hU,fun v hv => hN v hv.1⟩
  have heq (v) (hv : S.Good v) : mainForm b v * g v = eval v (S.numerator D) := by
    rw [← S.part_mul h1 v hv.1,← only v hv]
    change (a⁻¹ * readForm b.Y b.s v) * (D v * (a * S.fp v)) = D v * (readForm b.Y b.s v * S.fp v)
    field_simp
  let v := t - mainForm b t • b.p
  have hv : mainForm b v = 0 := by
    unfold v
    rw [map_sub,map_smul,main_one,smul_eq_mul,mul_one,sub_self]
  have hz := hg.eval_zero S.good_dense _ heq v hv
  rw [show v = t - mainForm b t • b.p from rfl,S.shift_num,← S.part_mul h1 t ht.1] at hz
  exact mul_ne_zero (ht.2.2 D hD h1) hd hz

#print axioms two_poles
end Samples
end R21.Pole
