import R21.GDTwo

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

noncomputable abbrev S := A.L + A.N
noncomputable def w (m : Fin 21) := (b.u m)⁻¹ • C.T m
noncomputable def jz (m : Fin 21) := (b.u m)⁻¹ • (d.V m *ᵥ C.Z)
noncomputable def diff (Q : Fin 21 → ProfileCol K) (m : Fin 21) :=
  (b.param m)⁻¹ • (Q m - Q A.r)
noncomputable def U (m n : Fin 21) := b.diff b.jz m - b.diff b.jz n
noncomputable def B (m n : Fin 21) := b.diff b.w m - b.diff b.w n
noncomputable def G (m n : Fin 21) := b.w m - b.w n

variable [IsAlgClosed K]
theorem weighted {m : Fin 21} (hm : b.Ray m) (h : b.Good η)
    (f F : ProfileCol K)
    (he : ∀ k, C.M k η * (f ⬝ᵥ C.T k) = C.E k η * (f ⬝ᵥ (d.V k *ᵥ C.W η) + F ⬝ᵥ C.V k)) :
    S (A := A) η * (f ⬝ᵥ b.jz m) - (A.N η + b.param m * b.slope η) * (f ⬝ᵥ b.w m) +
      (F ⬝ᵥ C.V A.r + b.param m * (F ⬝ᵥ c.first)) = 0 := by
  have hh := b.ray_eq hm h f F (he m)
  rw [Y,b.ray_v hm,dotProduct_smul,dotProduct_add,dotProduct_smul,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
  simp only [S,LinearMap.add_apply,jz,w,dotProduct_smul,smul_eq_mul]
  apply mul_left_cancel₀ hm.2.1
  rw [mul_add,mul_sub,mul_left_comm (b.u m) _ ((b.u m)⁻¹ * _),
    mul_inv_cancel_left₀ hm.2.1,mul_left_comm (b.u m) _ ((b.u m)⁻¹ * _),mul_inv_cancel_left₀ hm.2.1,
    mul_zero]
  exact hh

theorem direction {m : Fin 21} (hm : b.Mix m) (h : b.Good η)
    (f F : ProfileCol K)
    (he : ∀ k, C.M k η * (f ⬝ᵥ C.T k) = C.E k η * (f ⬝ᵥ (d.V k *ᵥ C.W η) + F ⬝ᵥ C.V k)) :
    S (A := A) η * (f ⬝ᵥ b.diff b.jz m) - A.N η * (f ⬝ᵥ b.diff b.w m) -
      b.slope η * (f ⬝ᵥ b.w m) + F ⬝ᵥ c.first = 0 := by
  have hh := b.weighted hm.1 h f F he
  have hr := b.weighted b.right.1 h f F he
  rw [b.right.2] at hr
  simp only [diff,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  apply mul_left_cancel₀ hm.2
  rw [mul_add,mul_sub,mul_sub,mul_left_comm (b.param m) _ ((b.param m)⁻¹ * _),
    mul_inv_cancel_left₀ hm.2,mul_left_comm (b.param m) _ ((b.param m)⁻¹ * _),mul_inv_cancel_left₀ hm.2]
  linear_combination hh - hr

theorem secant {m n : Fin 21} (hm : b.Mix m) (hn : b.Mix n) (h : b.Good η) :
    ∃ a : K, S (A := A) η • b.U m n - A.N η • b.B m n - b.slope η • b.G m n = a • η := by
  let s := b.point h
  have he (f F : ProfileCol K) (he : ∀ k, C.M k η * (f ⬝ᵥ C.T k) =
      C.E k η * (f ⬝ᵥ (d.V k *ᵥ C.W η) + F ⬝ᵥ C.V k)) :
      (S (A := A) η • b.U m n - A.N η • b.B m n - b.slope η • b.G m n) ⬝ᵥ f = 0 := by
    rw [dotProduct_comm]
    simp only [U,B,G,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    linear_combination b.direction hm h f F he - b.direction hn h f F he
  exact two_q_annihilators_detect_line η _ _ _ s.o.hn s.o.hp.1 s.o.hp.2.1 s.o.hp.2.2.1
    (he _ _ s.eh) (he _ _ s.ef)

theorem epsilon {m : Fin 21} (hm : b.Mix m) : e.last ⬝ᵥ b.w m = 0 := by
  have hh := not_ne_iff.mp (mt (support_read (d := d.rotate) e m).mp (b.off_e hm))
  change e.last ⬝ᵥ (d.V m *ᵥ e.first) = 0 at hh
  rw [w,T,dotProduct_smul,hh,smul_zero]

theorem epsilon_diff {m n : Fin 21} (hm : b.Mix m) (hn : b.Mix n)
    (he : b.param m ≠ b.param n) :
    e.last ⬝ᵥ b.G m n = 0 ∧ e.last ⬝ᵥ b.B m n ≠ 0 := by
  have hr : e.last ⬝ᵥ b.w A.r ≠ 0 := by
    rw [w,T,dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero b.right.1.2.1) ((support_read (d := d.rotate) e A.r).mpr A.hr)
  refine ⟨by rw [G,dotProduct_sub,b.epsilon hm,b.epsilon hn,sub_self],?_⟩
  simp only [B,diff,dotProduct_sub,dotProduct_smul,smul_eq_mul,b.epsilon hm,b.epsilon hn,zero_sub]
  rw [← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (mt inv_inj.mp he)) (neg_ne_zero.mpr hr)

end Axes
end Chart
end Coords
end R21.GD

