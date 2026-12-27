import R21.CYThree

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.CY
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j k t : Fin 21}
namespace Data
variable (o : Data d c ξ η)

def Pinned (o : Data d c ξ η) : Prop := ∃ k m, Along o.σ (d.V k m)

include o in
theorem v_ne (i : Fin 21) : d.V i ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hli,_⟩ := o.stable
  intro h0
  apply hli.ne_zero i
  apply LinearMap.ext
  intro M
  rw [Coefficients.physicalContraction_apply,show (d.rescale o.u).V i = 0 from h0,zero_mulVec]
  rfl

theorem pin (i : Fin 21)
    (hi : ∀ z : ProfileCol K, z ⬝ᵥ o.y = 0 →
      d.V i *ᵥ (o.J.val *ᵥ z) ∈ K ∙ η) : o.Pinned := by
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ o.yn
  let v := d.V i *ᵥ (o.J.val *ᵥ t)
  have hv : d.V i = vecMulVec v o.σ := by
    ext m n
    have h := congrFun (axis_compress_read d η o.hg i o.J o.y t ht hi (Pi.single n 1)) m
    rw [dotProduct_comm _ o.y,dotProduct_mulVec,dotProduct_single_one,Pi.smul_apply,
      smul_eq_mul,mul_comm] at h
    change d.V i m n = v m * o.σ n
    rw [show d.V i m n = d.V i m ⬝ᵥ (Pi.single n 1) from (dotProduct_single_one _ _).symm]
    exact h
  have hn : v ≠ 0 := fun hz => o.v_ne i (by rw [hv,hz,zero_vecMulVec])
  obtain ⟨m,hm⟩ := Function.ne_iff.mp hn
  change v m ≠ 0 at hm
  refine ⟨i,m,(v m)⁻¹,inv_ne_zero hm,?_⟩
  rw [hv,show vecMulVec v o.σ m = v m • o.σ from rfl,inv_smul_smul₀ hm]

theorem solo_pin [IsAlgClosed K] (hs : c.last ⬝ᵥ o.y ≠ 0)
    (hp : o.h ⬝ᵥ c.first ≠ 0) (hi : o.Solo i) : o.Pinned := by
  obtain ⟨core,b,z,A,B,hf,ht,ha,hy,hya,hz,hpair,_,_,hE,_⟩ := o.stable
  let D := d.rescale o.u
  have hax : AxisForm D η o.J o.a o.y := fun M hM => (hE M).mp hM
  obtain ⟨w,hw⟩ := free_word D η o.hn core hf ht (b.rescale o.u)
  have hmem := single_axis o.hn o.J o.a o.y ha hy hax w hw (shifted c o.u) hs i
    (by rw [shifted_support];exact hi.2.2)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hmem
  obtain ⟨q,hq⟩ := c.U_mem hi.1
  change vecMulVec c.first q = d.V i at hq
  apply o.pin i
  intro v hv
  have hh := hpair.2.2.2 i v
  rw [← hr,dotProduct_smul,hv,smul_zero,zero_mul,dotProduct_comm o.y v,hv,zero_mul,
    add_zero,show (d.rescale o.u).V i = vecMulVec c.first q from hq.symm,vecMulVec_mulVec,
    op_smul_eq_smul,dotProduct_smul,smul_eq_mul] at hh
  rw [← hq,vecMulVec_mulVec,op_smul_eq_smul,(mul_eq_zero.mp hh).resolve_right hp,zero_smul]
  exact Submodule.zero_mem _

end Data
end R21.CY

