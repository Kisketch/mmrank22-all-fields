import R21.TTwinFields
import R21.TChangeRows
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

theorem dense_avoid {P : ProfileCol K → Prop} (hd : R21.Joint.Dense P) (L : Form K)
    (hl : L ≠ 0) : R21.Joint.Dense (fun t => P t ∧ L t ≠ 0) := by
  have hL : poly L ≠ 0 := by
    intro h0
    apply hl
    apply LinearMap.ext
    intro t
    have hh := congrArg (eval t) h0
    rwa [poly_eval,map_zero] at hh
  intro q hq
  obtain ⟨t,ht,hP⟩ := hd _ (mul_ne_zero hq hL)
  unfold OpenAt at ht
  rw [map_mul,poly_eval] at ht
  exact ⟨t,left_ne_zero_of_mul ht,hP,right_ne_zero_of_mul ht⟩

theorem avoid_all {P : ProfileCol K → Prop} (hd : R21.Joint.Dense P)
    (L : Fin 21 → Form K) :
    R21.Joint.Dense (fun t => P t ∧ ∀ i, L i ≠ 0 → L i t ≠ 0) := by
  let I := Finset.univ.filter (fun i => L i ≠ 0)
  have hL : (∏ i ∈ I, poly (L i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi h0
    apply (Finset.mem_filter.mp hi).2
    apply LinearMap.ext
    intro t
    have hh := congrArg (eval t) h0
    rwa [poly_eval,map_zero] at hh
  intro q hq
  obtain ⟨t,ht,hP⟩ := hd _ (mul_ne_zero hq hL)
  unfold OpenAt at ht
  rw [map_mul,map_prod] at ht
  refine ⟨t,left_ne_zero_of_mul ht,hP,?_⟩
  intro i hi
  have hh := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)
    i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  rwa [poly_eval] at hh

namespace Samples
variable {b : Family d} {S : Samples b}

noncomputable def sweep (b : Family d) (u v t : ProfileCol K) :=
  readForm b.Y u t • v - readForm b.Y v t • u

theorem pick_sweep (H : Inactive S) :
    ∃ u v : ProfileCol K, R21.Joint.Dense (fun t => S.P t ∧
      LinearIndependent K ![b.l,sweep b u v t] ∧
      sweep b u v t ⬝ᵥ (d.U b.r *ᵥ t) ≠ 0 ∧ PlanePair d t b.x b.l (sweep b u v t)) := by
  obtain ⟨m,hm0,hm⟩ := b.hu
  obtain ⟨v,hv⟩ : ∃ v, LinearIndependent K ![b.Y *ᵥ v,m] := by
    by_contra! hn
    have hl : b.Y.mulVecLin.range ≤ Submodule.span K {m} := by
      rintro _ ⟨v,rfl⟩
      by_contra hnot
      apply hn v
      rw [linearIndependent_fin2]
      exact ⟨hm0,fun z hz => hnot (Submodule.mem_span_singleton.mpr ⟨z,hz⟩)⟩
    have hh := Submodule.finrank_mono hl
    rw [Matrix.finrank_range_mulVecLin,b.hY,finrank_span_singleton hm0] at hh
    omega
  obtain ⟨u,z,hu,hum,_,hzm⟩ := two_independent_dual_rows _ _ hv
  have hα : readForm b.Y u ≠ 0 := by
    intro he
    have hh := DFunLike.congr_fun he v
    exact one_ne_zero (hu.symm.trans hh)
  have hσ : dotProductBilin K K b.σ ≠ 0 := by
    intro he
    exact b.hσ (DFunLike.congr_fun he _)
  have hlm : b.l ⬝ᵥ m = 0 := by
    have h0 : b.row b.r (d.V b.r *ᵥ b.T) = 0 := by rw [H.zero,LinearMap.zero_apply]
    change b.l ⬝ᵥ (d.U b.r *ᵥ (d.V b.r *ᵥ b.T)) = 0 at h0
    rw [hm,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left b.hσ
  refine ⟨u,z,?_⟩
  intro q hq
  obtain ⟨t,ht,⟨hS,hut⟩,hσt⟩ := dense_avoid (dense_avoid S.hd _ hα) _ hσ q hq
  change b.σ ⬝ᵥ t ≠ 0 at hσt
  let w := sweep b u z t
  have hwm : w ⬝ᵥ m ≠ 0 := by
    unfold w sweep
    rwa [sub_dotProduct,smul_dotProduct,smul_dotProduct,hzm,hum,smul_zero,smul_eq_mul,mul_one,sub_zero]
  have hi : LinearIndependent K ![b.l,w] := by
    rw [linearIndependent_fin2]
    refine ⟨fun (h : w = 0) => hwm (by rw [h,zero_dotProduct]),?_⟩
    intro k hk
    change k • w = b.l at hk
    rw [← hk,smul_dotProduct,smul_eq_mul] at hlm
    exact b.hl (by rw [← hk,(mul_eq_zero.mp hlm).resolve_right hwm,zero_smul])
  refine ⟨t,ht,hS,hi,?_,?_⟩
  · rw [hm,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero hσt hwm
  obtain ⟨_,_,J,a,y,h,f,ζ,hp,hya,_,_,⟨c,_,hx⟩,_,⟨r,hr,hY⟩,_,_,hR⟩ := S.hP t hS
  have hyl : y ⬝ᵥ b.l = 0 := by
    have hh : (b.Y *ᵥ t) ⬝ᵥ b.l = 0 := by rw [dotProduct_comm,dotProduct_mulVec,b.hkill,zero_dotProduct]
    rw [hY,smul_dotProduct,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hr
  have hyw : y ⬝ᵥ w = 0 := by
    have hh : (b.Y *ᵥ t) ⬝ᵥ w = 0 := by
      change (b.Y *ᵥ t) ⬝ᵥ ((u ⬝ᵥ (b.Y *ᵥ t)) • z - (z ⬝ᵥ (b.Y *ᵥ t)) • u) = 0
      rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm z,dotProduct_comm u,
        smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    rw [hY,smul_dotProduct,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hr
  obtain ⟨P,R,hP,hR',hPR,he⟩ := change_rows _ _ _ _ _ _ _
    (fun h0 => hya (by rw [h0,zero_dotProduct])) hp.1 hp.2.1 hp.2.2.1 hyl hyw hi hR
  refine ⟨P,R,hP,hR',hPR,?_⟩
  intro i
  rw [hx,mulVec_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_assoc,mul_assoc,← mul_add,he i,mul_zero]

#print axioms pick_sweep
end Samples
end R21.Pole
