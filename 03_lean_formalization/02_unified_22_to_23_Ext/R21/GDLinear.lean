import R21.GDMix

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

namespace Axes
variable {C : Chart A} (b : Axes C)

variable [IsAlgClosed K]

def IsSlope (b : Axes C) (P : Form K) : Prop :=
  R21.Joint.Dense (fun η => b.Good η ∧ b.slope η = P η)

theorem linear_of_flat {v : K} (hv : v ≠ 0) (h : b.FlatSlope v) :
    ∃ P, b.IsSlope P := by
  obtain ⟨a,ha⟩ := h
  refine ⟨v⁻¹ • (a • (A.L + A.N) - A.N),?_⟩
  intro p hp
  obtain ⟨η,hη,ht,he⟩ := ha p hp
  refine ⟨η,hη,ht,?_⟩
  rw [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
    smul_eq_mul,smul_eq_mul,← he,add_sub_cancel_left,inv_mul_cancel_left₀ hv]

theorem z_off {m : Fin 21} (hz : b.z m ≠ 0) : m ∉ c.support := by
  intro h
  obtain ⟨v,hv⟩ := c.U_mem h
  change vecMulVec c.first v = d.V m at hv
  exact hz (by rw [z,V,← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,b.hδ,smul_zero])

theorem outside_zero {P : Form K} (hp : b.IsSlope P) (m : Fin 21)
    (hz : b.z m ≠ 0) : C.E m c.first = 0 := by
  have hreg := (((b.reg m).1).mul (m_regular (C := C) m)).sub
    (((Regular.lin P).mul (b.reg m).2).mul (Regular.lin (C.E m)))
  have hh (t : ProfileCol K) : b.den m t * C.M m t - P t * b.num m t * C.E m t = 0 := by
    refine hreg.everywhere (P := fun η => b.Good η ∧ b.slope η = P η) hp ?_ t
    intro η h
    have he := b.balance h.1 m
    rw [h.2] at he
    simp only [den,num,if_neg hz]
    exact sub_eq_zero.mpr he
  obtain ⟨t,_,ht,he⟩ := hp 1 one_ne_zero
  have hn : P t ≠ 0 := he ▸ (b.evaluate ht).2.2.1
  let a := A.L t * (A.g ⬝ᵥ (d.U m *ᵥ c.first)) - A.N c.first * (A.s ⬝ᵥ (d.U m *ᵥ t))
  have hm (k : K) : C.M m (t+k • c.first) = C.M m t + k*a := by
    simp only [a,M,B,sub_dotProduct,smul_dotProduct,map_add,map_smul,A.Lp,mulVec_add,mulVec_smul,
      dotProduct_add,dotProduct_smul,smul_eq_mul,A.skip m (b.z_off hz)]
    ring
  refine (mul_eq_zero.mp (show b.z m * C.E m c.first = 0 from ?_)).resolve_left hz
  apply quadratic_zero (P t) (P c.first) (b.num m t * C.E m t)
    (b.num m t * C.E m c.first + b.z m * C.E m t)
    _ (b.den m t * C.M m t) (b.den m t * a) hn
  intro k
  have h0 := hh (t+k • c.first)
  rw [(b.translate m t k).1,(b.translate m t k).2,hm,map_add,map_add,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul] at h0
  linear_combination -h0

theorem only_ray {P : Form K} (hp : b.IsSlope P) (m : Fin 21)
    (hm : C.E m c.first ≠ 0) (hv : C.V m ≠ 0) : b.Ray m := by
  have hz : b.z m = 0 := Classical.byContradiction fun h => hm (b.outside_zero hp m h)
  refine ⟨hz,?_,hm⟩
  intro hu
  obtain ⟨η,_,h⟩ := b.good 1 one_ne_zero
  have he := b.balance h m
  have hn := h.2.2 m (fun h0 => hm (DFunLike.congr_fun h0 _))
  rw [hz,hu,zero_mul,zero_mul,zero_mul,sub_zero,zero_mul,zero_sub] at he
  have ha := (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hn)).resolve_left (b.evaluate h).2.2.1
  have ha' := (mul_eq_zero.mp (neg_eq_zero.mp ha)).resolve_right h.2.1
  have h0 := b.decomp _ hz
  change C.V m = b.a m • c.first + b.u m • C.V A.r at h0
  exact hv (by rw [h0,hu,ha',zero_smul,zero_smul,add_zero])

end Axes
end Chart
end Coords
end R21.GD

