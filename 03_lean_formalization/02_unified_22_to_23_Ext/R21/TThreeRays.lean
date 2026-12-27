import R21.TSweep
import R21.TDirectionCount
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} {S : Samples b}

variable [Infinite K] {D : Form K}

variable (H : Inactive S)

def RowsAt (H : Inactive S) (u v t : ProfileCol K) : Prop :=
  S.P t ∧ H.Q t ≠ 0 ∧ H.L t ≠ 0 ∧ (∀ i, b.row i ≠ 0 → b.row i t ≠ 0) ∧
  LinearIndependent K ![b.l,sweep b u v t] ∧
  ∃ P R : ProfileCol K, t ⬝ᵥ P = 0 ∧ t ⬝ᵥ R = 0 ∧ LinearIndependent K ![P,R] ∧
    R ⬝ᵥ ray b b.r = 0 ∧
    (∀ i, H.Q (ray b i) ≠ 0 → R ⬝ᵥ ray b i ≠ 0) ∧
    ∀ i, (P ⬝ᵥ ray b i) * b.row i t + (R ⬝ᵥ ray b i) * (sweep b u v t ⬝ᵥ (d.U i *ᵥ t)) = 0

theorem row_samples : ∃ u v, R21.Joint.Dense (RowsAt H u v) := by
  obtain ⟨u,v,hd⟩ := pick_sweep H
  let M := fun i => dotProductBilin K K (ray b i ⨯₃ ray b b.r)
  have hQ : H.Q ≠ 0 := fun h => one_ne_zero (H.hQ.1.symm.trans (DFunLike.congr_fun h _))
  have hL : H.L ≠ 0 := fun h => one_ne_zero (H.hL.1.symm.trans (DFunLike.congr_fun h _))
  refine ⟨u,v,?_⟩
  intro q hq
  obtain ⟨t,ht,⟨⟨⟨⟨hS,hi,hw,P,R,hp,hr,hli,he⟩,hqt⟩,hlt⟩,ha⟩,hM⟩ :=
    avoid_all (avoid_all (dense_avoid (dense_avoid hd _ hQ) _ hL) b.row) M q hq
  have hz : R ⬝ᵥ ray b b.r = 0 := by
    have hh := he b.r
    rw [show b.l ⬝ᵥ (d.U b.r *ᵥ t) = 0 from DFunLike.congr_fun H.zero t,
      mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right hw
  refine ⟨t,ht,hS,hqt,hlt,ha,hi,P,R,hp,hr,hli,hz,?_,he⟩
  intro i hq' he'
  have hv : LinearIndependent K ![ray b i,ray b b.r] := by
    rw [linearIndependent_fin2]
    refine ⟨b.hv,?_⟩
    intro c hc
    change c • ray b b.r = ray b i at hc
    exact hq' (by rw [← hc,map_smul,show H.Q (ray b b.r) = 0 from H.hq,smul_zero])
  have hne : M i ≠ 0 := by
    obtain ⟨z,hz'⟩ := exists_dotProduct_eq_one _ (crossProduct_ne_zero_iff_linearIndependent.mpr hv)
    intro h0
    have hh := DFunLike.congr_fun h0 z
    change (ray b i ⨯₃ ray b b.r) ⬝ᵥ z = 0 at hh
    rw [dotProduct_comm,hz'] at hh
    exact one_ne_zero hh
  obtain ⟨r,h⟩ := cross_along _ _ R (hli.ne_zero 1) he' hz
  apply hM i hne
  change (ray b i ⨯₃ ray b b.r) ⬝ᵥ t = 0
  rw [h,dotProduct_comm,dotProduct_smul,hr,smul_zero]

theorem three_rays : ∃ (u v : ProfileCol K) (i j k : Fin 21),
    R21.Joint.Dense (RowsAt H u v) ∧ InClass b H.Q i ∧ InClass b H.Q j ∧ InClass b H.L k ∧
    LinearIndependent K ![ray b i,ray b j] := by
  obtain ⟨u,v,hd⟩ := row_samples H
  obtain ⟨t,_,_,hq,hl,_,hi,P,R,_,_,_,_,hn,he⟩ := hd 1 one_ne_zero
  obtain ⟨i,j,hi',hj,hli⟩ := two_in_class H hq hl hi he hn
  obtain ⟨k,hk⟩ := one_class H.hL
  exact ⟨u,v,i,j,k,hd,hi',hj,hk,hli⟩

#print axioms row_samples
#print axioms three_rays
end Samples
end R21.Pole
