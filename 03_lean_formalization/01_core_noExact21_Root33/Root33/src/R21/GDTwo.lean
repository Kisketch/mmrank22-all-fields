import R21.GDOne
import R21.GDLinear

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

theorem xt : LinearIndependent K ![C.x,e.first] := by
  rw [linearIndependent_fin2]
  refine ⟨e.first_ne_zero,?_⟩
  intro a ha
  change a • e.first = C.x at ha
  have hz := C.zx
  rw [← ha,dotProduct_smul,show A.z ⬝ᵥ e.first = 1 from testRow_one A.he,smul_eq_mul,mul_one] at hz
  exact C.hx (by rw [← ha,hz,zero_smul])

theorem r_trace (A : Coords d c e ξ i j) (u v : ProfileCol K) (hv : v ⬝ᵥ e.first = 0) :
    trace (d.W A.r * vecMulVec u v) = 0 := by
  obtain ⟨w,hw⟩ := e.U_mem A.hr
  change vecMulVec e.first w = d.W A.r at hw
  rw [← hw,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,dotProduct_comm e.first,hv,smul_zero]

theorem second_dir {P : Form K} (hp : b.IsSlope P) (a : K) :
    ∃ m, b.Mix m ∧ b.param m ≠ a := by
  obtain ⟨h,_,hh,ht,_,_⟩ := two_independent_dual_rows _ _ (xt (C := C))
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ A.hl
  let g := b.α - a • b.β
  have hgp : g ⬝ᵥ c.first = 1 := by
    unfold g
    rw [sub_dotProduct,smul_dotProduct,b.hα,b.hβ,smul_zero,sub_zero]
  let X := vecMulVec v h
  have he := moment (C := C) X c.first A.l g
  rw [hgp,show X *ᵥ C.x = v by rw [show X = vecMulVec v h from rfl,vecMulVec_mulVec,
    op_smul_eq_smul,hh,one_smul],dotProduct_comm A.l,hv,one_mul] at he
  by_contra! hn
  apply (one_ne_zero : (1:K) ≠ 0)
  refine he.symm.trans (Finset.sum_eq_zero ?_)
  intro m _
  by_cases hm : C.E m c.first = 0
  · exact mul_eq_zero_of_right _ hm
  by_cases hz : C.V m = 0
  · rw [hz,dotProduct_zero,zero_mul,zero_mul]
  have hR := b.only_ray hp m hm hz
  by_cases hu : b.param m = 0
  · rw [b.zero_param hR hu,show trace (d.W A.r * X) = 0 from r_trace (A := A) v h ht,mul_zero,zero_mul]
  have heq := hn m ⟨hR,hu⟩
  have hgv : g ⬝ᵥ C.V m = 0 := by
    rw [b.ray_v hR,heq,dotProduct_smul,dotProduct_add,dotProduct_smul,hgp]
    unfold g
    rw [sub_dotProduct,smul_dotProduct,b.hαr,b.hβr,smul_eq_mul,smul_eq_mul]
    simp
  rw [hgv,zero_mul,zero_mul]

theorem different (θ : ProfileCol K) (hθ : θ ≠ 0) (hR : Rich d.rotate.rotate θ) :
    ∃ m n, b.Mix m ∧ b.Mix n ∧ b.param m ≠ b.param n := by
  obtain ⟨m,hm⟩ := b.some_mix
  by_cases h : ∃ n, b.Mix n ∧ b.param n ≠ b.param m
  · obtain ⟨n,hn,he⟩ := h
    exact ⟨n,m,hn,hm,he⟩
  push Not at h
  by_cases hf : b.FlatSlope (b.param m)
  · obtain ⟨P,hp⟩ := b.linear_of_flat hm.2 hf
    obtain ⟨n,hn,hne⟩ := b.second_dir hp (b.param m)
    exact ⟨n,m,hn,hm,hne⟩
  exact False.elim (b.no_one θ hθ hR hm (fun n hn => (b.unique hm.1 hn.1 (h n hn).symm hf).symm))

end Axes
end Chart
end Coords
end R21.GD

