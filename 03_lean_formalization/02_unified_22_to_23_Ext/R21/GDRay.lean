import R21.GDFraction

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

def Ray (b : Axes C) (m : Fin 21) : Prop := b.z m = 0 ∧ b.u m ≠ 0 ∧ C.E m c.first ≠ 0
noncomputable abbrev param (m : Fin 21) := b.a m / b.u m
def Mix (b : Axes C) (m : Fin 21) : Prop := b.Ray m ∧ b.param m ≠ 0

theorem right : b.Ray A.r ∧ b.param A.r = 0 := by
  exact ⟨⟨b.hδr,by rw [u,b.hβr];exact one_ne_zero,A.hlr⟩,by rw [param,a,b.hαr,zero_div]⟩

theorem ray_v {m : Fin 21} (hm : b.Ray m) :
    C.V m = b.u m • (C.V A.r + b.param m • c.first) := by
  rw [smul_add,smul_smul,param,mul_div_cancel₀ _ hm.2.1,add_comm]
  exact b.decomp _ hm.1

theorem ray_ratio {m : Fin 21} (hm : b.Ray m) (h : b.Good η) :
    C.M m η = b.param m * b.slope η * C.E m η := by
  have hh := b.balance h m
  rw [hm.1,zero_mul,zero_mul,zero_sub,zero_sub] at hh
  apply mul_left_cancel₀ hm.2.1
  rw [← mul_assoc,← mul_assoc,param,mul_div_cancel₀ _ hm.2.1]
  apply mul_left_cancel₀ h.2.1
  linear_combination -hh

theorem off {m : Fin 21} (hm : b.u m ≠ 0) : m ∉ c.support := by
  intro h
  obtain ⟨v,hv⟩ := c.U_mem h
  change vecMulVec c.first v = d.V m at hv
  exact hm (by rw [u,V,← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,b.hβ,smul_zero])

theorem ray_f {m : Fin 21} (hm : b.Ray m) (h : b.Good η) :
    let o := (b.point h).o
    o.f ⬝ᵥ (d.V m *ᵥ o.x) ≠ 0 := by
  let s := b.point h
  obtain ⟨q,hq⟩ := s.o.axis_coeff s.D s.hD s.hDp
  obtain ⟨x,_,_,hx,_,he,_⟩ := C.motion s.o s.ho
  have hd : s.D ⬝ᵥ C.V m ≠ 0 := by
    rw [b.ray_v hm,dotProduct_smul,dotProduct_add,dotProduct_smul,s.hDp,smul_zero,add_zero,smul_eq_mul]
    exact mul_ne_zero hm.2.1 (b.evaluate h).1
  change s.o.f ⬝ᵥ (d.V m *ᵥ s.o.x) ≠ 0
  rw [he,mulVec_smul,dotProduct_smul,smul_eq_mul]
  rw [hq,smul_dotProduct,smul_eq_mul] at hd
  exact mul_ne_zero hx (right_ne_zero_of_mul hd)

theorem affine {m : Fin 21} (hm : b.Ray m) (t : ProfileCol K) :
    ∃ a : K, ∀ k : K, C.M m (t+k • c.first) = C.M m t + k*a := by
  refine ⟨A.L t * (A.g ⬝ᵥ (d.U m *ᵥ c.first)) - A.N c.first * (A.s ⬝ᵥ (d.U m *ᵥ t)),?_⟩
  intro k
  simp only [M,B,sub_dotProduct,smul_dotProduct,map_add,map_smul,A.Lp,mulVec_add,mulVec_smul,
    dotProduct_add,dotProduct_smul,smul_eq_mul,A.skip m (b.off hm.2.1)]
  ring

end Axes
end Chart
end Coords
end R21.GD

