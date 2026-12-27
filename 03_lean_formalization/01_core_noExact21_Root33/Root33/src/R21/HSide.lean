import R21.HWeights
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
structure Axes (d : Alg21 K) (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ i : Fin 21) where
  k : Fin 21
  j : Fin 21
  r : Fin 21
  t : Fin 21
  n : ProfileCol K
  m : ProfileCol K
  x : ProfileCol K
  hk : k ∈ c.support
  he : k ∈ e.support
  hj : j ∈ c.support
  hi : i ∈ c.support
  hjk : j ≠ k
  hji : j ≠ i
  hr : r ∈ e.support
  ht : t ∈ e.support
  hrk : r ≠ k
  htk : t ≠ k
  hrt : r ≠ t
  hx : x ≠ 0
  hW : d.W i = vecMulVec x c.last
  hn : d.W r = vecMulVec e.first n
  hm : d.W t = vecMulVec e.first m
  hli : LinearIndependent K ![d.V r,d.V t]
  plane : (d.U ξ).mulVecLin.range = coordinateHyperplane c.last
  rank : (d.U ξ).rank = 2

namespace Axes
variable (A : Axes d c e ξ i)
noncomputable def side (v : ProfileCol K) :=
  readForm (d.U ξ) A.n v • A.m - readForm (d.U ξ) A.m v • A.n

def Good (η : ProfileCol K) : Prop :=
  W72Generic d η ∧ MatrixDirectionGeneric d.U η ∧
    (∀ j ∈ c.support, c.last ⬝ᵥ (d.U j *ᵥ η) ≠ 0) ∧
    A.n ⬝ᵥ (d.U ξ *ᵥ η) ≠ 0 ∧ A.m ⬝ᵥ (d.U ξ *ᵥ η) ≠ 0

theorem good_dense {P : ProfileCol K → Prop}
    (hd : R21.Joint.Dense (fun t => P t ∧ Nonempty (Data d c e ξ i t))) :
    R21.Joint.Dense (fun t => P t ∧ Nonempty (Data d c e ξ i t) ∧ A.Good t) := by
  obtain ⟨θ,_,_,hθ⟩ := hd 1 one_ne_zero
  obtain ⟨H⟩ := hθ
  have hn := H.read_nontrivial A.hk A.he A.hr A.hrk A.n A.hn A.plane
  have hm := H.read_nontrivial A.hk A.he A.ht A.htk A.m A.hm A.plane
  have hh := avoid_all (dense_avoid (dense_avoid hd _ hn) _ hm) (fun j => readForm (d.U j) c.last)
  obtain ⟨g,hg,hG⟩ := W.directionOpen d
  intro q hq
  obtain ⟨t,ht,⟨⟨⟨hp,hH⟩,hn'⟩,hm'⟩,hL⟩ := hh (q*g) (mul_ne_zero hq hg)
  unfold OpenAt at ht
  rw [map_mul] at ht
  obtain ⟨T⟩ := hH
  refine ⟨t,left_ne_zero_of_mul ht,hp,⟨T⟩,T.hg,hG t (right_ne_zero_of_mul ht),?_,hn',hm'⟩
  intro j hj
  apply hL
  intro he
  apply hj
  change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val j = 0
  rw [Coefficients.alpha_hyperplaneInput_apply]
  exact DFunLike.congr_fun he _

theorem side_pair (H : Data d c e ξ i η) (hg : A.Good η) :
    H.y ⬝ᵥ c.last = 0 ∧ H.y ⬝ᵥ A.side η = 0 ∧ LinearIndependent K ![c.last,A.side η] ∧
    (A.side η ⬝ᵥ (d.U A.r *ᵥ η) ≠ 0) ∧ (A.side η ⬝ᵥ (d.U A.t *ᵥ η) ≠ 0) := by
  have hr : A.side η ⬝ᵥ (d.U A.r *ᵥ η) ≠ 0 :=
    H.sweep_read A.hr A.ht A.hrt A.n A.m A.hn A.hm hg.2.2.2.2
  have ht := H.sweep_read A.ht A.hr A.hrt.symm A.m A.n A.hm A.hn hg.2.2.2.1
  refine ⟨by rw [dotProduct_comm,H.hsy],?_,?_,hr,?_⟩
  · obtain ⟨r,h⟩ := Submodule.mem_span_singleton.mp H.hY
    have h0 : r ≠ 0 := fun he => H.hY0 (by rw [← h,he,zero_smul])
    apply mul_left_cancel₀ h0
    rw [mul_zero,← smul_eq_mul,← smul_dotProduct,h]
    change (d.U ξ *ᵥ η) ⬝ᵥ ((A.n ⬝ᵥ (d.U ξ *ᵥ η)) • A.m - (A.m ⬝ᵥ (d.U ξ *ᵥ η)) • A.n) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm A.n,dotProduct_comm A.m,
      smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  · rw [linearIndependent_fin2]
    refine ⟨fun (h : A.side η = 0) => hr (by rw [h,zero_dotProduct]),?_⟩
    intro r he
    change r • A.side η = c.last at he
    have hz : c.last ⬝ᵥ (d.U A.r *ᵥ η) = 0 := Data.high_read A.hk A.he A.hr A.hrk
    rw [← he,smul_dotProduct,smul_eq_mul] at hz
    exact c.last_ne_zero (by rw [← he,(mul_eq_zero.mp hz).resolve_right hr,zero_smul])
  · unfold side
    rwa [← neg_sub,neg_dotProduct,neg_ne_zero]

#print axioms good_dense
#print axioms side_pair
end Axes
end R21.Solo
