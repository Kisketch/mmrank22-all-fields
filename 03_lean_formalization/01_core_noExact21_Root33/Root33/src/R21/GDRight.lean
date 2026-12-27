import R21.GDAvoid

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

include C in
theorem right_m (η : ProfileCol K) : C.M A.r η = 0 := by
  rw [M,B,sub_dotProduct,smul_dotProduct,smul_dotProduct,A.hgr,A.sr,smul_zero,smul_zero,sub_zero]

theorem right_e : C.E A.r ≠ 0 := fun h => A.hlr (DFunLike.congr_fun h c.first)
theorem right_t : C.T A.r ≠ 0 := by
  have h : e.last ⬝ᵥ (d.V A.r *ᵥ e.first) ≠ 0 := (support_read (d := d.rotate) e A.r).mpr A.hr
  exact fun h0 => h (by rw [show d.V A.r *ᵥ e.first = 0 from h0,dotProduct_zero])

theorem right_v [IsAlgClosed K] : C.V A.r ≠ 0 := by
  intro hz
  let X := d.V A.r *ᵥ C.Z
  let Y := C.T A.r
  have hd := miss_two (dense_avoid C.dense _ C.right_e) X Y
  have he (t : ProfileCol K) : (A.L t + A.N t) • X = A.N t • Y := by
    funext m
    change (A.L t + A.N t)*X m = A.N t*Y m
    apply sub_eq_zero.mp
    have hr := (((Regular.lin A.L).add (Regular.lin A.N)).mul (Regular.const (X m))).sub
      ((Regular.lin A.N).mul (Regular.const (Y m)))
    refine hr.everywhere (P := fun η => (Nonempty (C.Sample η) ∧ C.E A.r η ≠ 0) ∧
      ∀ a b z : K, a • X - b • Y = z • η → a • X = b • Y) hd ?_ t
    rintro η ⟨⟨⟨s⟩,hn⟩,h⟩
    have hh := s.eh A.r
    have hf := s.ef A.r
    rw [C.right_m,zero_mul,hz,dotProduct_zero,add_zero] at hh hf
    obtain ⟨z,hz'⟩ := two_q_annihilators_detect_line η s.o.h s.o.f
      (d.V A.r *ᵥ C.W η) s.o.hn s.o.hp.1 s.o.hp.2.1 s.o.hp.2.2.1
      (by rw [dotProduct_comm]; exact (mul_eq_zero.mp hh.symm).resolve_left hn)
      (by rw [dotProduct_comm]; exact (mul_eq_zero.mp hf.symm).resolve_left hn)
    rw [W,mulVec_sub,mulVec_smul,mulVec_smul] at hz'
    exact sub_eq_zero.mpr (congrFun (h _ _ _ hz') m)
  obtain ⟨t,ht,hn⟩ := A.split (-1) 1
  have hh := he t
  rw [ht,hn,neg_add_cancel,zero_smul,one_smul] at hh
  exact C.right_t hh.symm

theorem right_pair [IsAlgClosed K] : LinearIndependent K ![c.first,C.V A.r] := by
  obtain ⟨η,_,⟨s⟩,hn⟩ := dense_avoid C.dense _ C.right_e 1 one_ne_zero
  have he := s.eq A.r
  rw [C.right_m,zero_mul] at he
  have hh := (mul_eq_zero.mp he.symm).resolve_left hn
  rw [linearIndependent_fin2]
  refine ⟨C.right_v,?_⟩
  intro z hz
  change z • C.V A.r = c.first at hz
  exact s.hRp (by rw [← hz,dotProduct_smul,hh,smul_zero])

end Chart
end Coords
end R21.GD

