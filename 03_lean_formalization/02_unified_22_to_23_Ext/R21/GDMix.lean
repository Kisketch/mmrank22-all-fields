import R21.GDCancel
import R21.GDCompareRays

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
theorem not_flat_zero : ¬ b.FlatSlope 0 := by
  rintro ⟨a,ha⟩
  have he (t : ProfileCol K) : A.N t - a * (A.L t + A.N t) = 0 := by
    have hh := (Regular.lin A.N).sub ((Regular.const a).mul ((Regular.lin A.L).add (Regular.lin A.N)))
    refine hh.everywhere (P := fun η => b.Good η ∧ A.N η + 0 * b.slope η = a * (A.L η + A.N η)) ha ?_ t
    intro η h
    exact sub_eq_zero.mpr (by simpa using h.2)
  obtain ⟨t,h1,h2⟩ := A.split (-1) 1
  have hh := he t
  rw [h1,h2,neg_add_cancel,mul_zero,sub_zero] at hh
  exact one_ne_zero hh

theorem zero_param {m : Fin 21} (hm : b.Ray m) (h : b.param m = 0) : m = A.r :=
  b.unique hm b.right.1 (h.trans b.right.2.symm) (by rw [h];exact b.not_flat_zero)

theorem some_mix : ∃ m, b.Mix m := by
  obtain ⟨n,hn,hnt⟩ := e_row c A.hr
  let v := d.U A.r *ᵥ c.first
  let X := vecMulVec v A.z
  have hx : X *ᵥ C.x = 0 := by
    rw [show X = vecMulVec v A.z from rfl,vecMulVec_mulVec,op_smul_eq_smul,C.zx,zero_smul]
  have hz : trace (d.W A.r * X) ≠ 0 := by
    have ht : A.z ⬝ᵥ e.first = 1 := testRow_one A.he
    unfold X
    rw [hn,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,dotProduct_comm e.first,
      ht,smul_eq_mul,mul_one]
    exact hnt
  by_contra h
  have hh := b.cancel_x X hx
  rw [Finset.sum_eq_single A.r] at hh
  · rw [if_pos b.right.1] at hh
    exact (mul_ne_zero (mul_ne_zero b.right.1.2.1 hz) A.hlr) hh
  · intro m _ hne
    apply if_neg
    intro hm
    exact h ⟨m,hm,fun h0 => hne (b.zero_param hm h0)⟩
  simp

theorem one_trace {m : Fin 21} (hm : b.Mix m) (hu : ∀ k, b.Mix k → k = m)
    (X : Mat K) (hx : A.s ⬝ᵥ (X *ᵥ C.x) = 0) (hr : trace (d.W A.r * X) = 0) :
    trace (d.W m * X) = 0 := by
  have hh := b.cancel_s hm X hx
  rw [Finset.sum_eq_single m] at hh
  · rw [if_pos hm.1] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm.1.2.2)).resolve_left hm.1.2.1
  · intro k _ hne
    by_cases hk : b.Ray k
    · have h0 : b.param k = 0 := Classical.byContradiction fun h0 => hne (hu k ⟨hk,h0⟩)
      rw [if_pos hk,b.zero_param hk h0,wt,hr,mul_zero,zero_mul]
    rw [if_neg hk]
  simp

theorem off_e {m : Fin 21} (hm : b.Mix m) : m ∉ e.support := by
  obtain ⟨η,_,_,o,ho⟩ := A.hlink 1 one_ne_zero
  obtain ⟨_,_,hk,ht,_⟩ := A.act o ho
  obtain ⟨u,_,_,hu,_,hx,_⟩ := C.motion o ho
  have hv : d.V m *ᵥ o.x ≠ 0 := by
    rw [hx,mulVec_smul]
    exact smul_ne_zero hu (fun h0 => hm.1.2.1 (by rw [Axes.u,V,h0,dotProduct_zero]))
  intro he
  have hmk : m ≠ A.k := by intro h;rw [h] at hv;exact hv hk
  have hmt : m ≠ A.t := by intro h;rw [h] at hv;exact hv ht
  have hmr := three_support (d := d.rotate) e A.he A.ht A.hr A.htk.symm A.hrk.symm A.hrt.symm m he hmk hmt
  exact hm.2 (hmr.symm ▸ b.right.2)

end Axes
end Chart
end Coords
end R21.GD

