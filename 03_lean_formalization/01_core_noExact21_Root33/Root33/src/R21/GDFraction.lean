import R21.GDBasis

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

noncomputable def den (m : Fin 21) (η : ProfileCol K) :=
  if b.z m = 0 then (if b.u m = 0 then 1 else b.u m)
  else b.z m * (b.β ⬝ᵥ η) - b.u m * (b.δ ⬝ᵥ η)

noncomputable def num (m : Fin 21) (η : ProfileCol K) :=
  if b.z m = 0 then b.a m
  else b.z m * (b.α ⬝ᵥ η) - b.a m * (b.δ ⬝ᵥ η)

theorem balance (h : b.Good η) (m : Fin 21) :
    (b.z m * (b.β ⬝ᵥ η) - b.u m * (b.δ ⬝ᵥ η)) * C.M m η =
      b.slope η * (b.z m * (b.α ⬝ᵥ η) - b.a m * (b.δ ⬝ᵥ η)) * C.E m η := by
  let s := b.point h
  obtain ⟨hd,hr,_,hk⟩ := b.evaluate h
  have h1 := b.values s.D (C.V m) s.hD
  have h2 := b.values s.R (C.V m) s.hR
  rw [s.hDp,mul_zero,zero_add] at h1
  rw [hr,mul_zero,add_zero,← hk] at h2
  apply mul_right_cancel₀ hd
  unfold u z a
  linear_combination C.M m η * h1 - C.E m η * h2 - (b.δ ⬝ᵥ η) * s.eq m

theorem frac (h : b.Good η) (m : Fin 21) :
    b.den m η * (b.u m * C.M m η) =
      b.slope η * b.num m η * (b.u m * C.E m η) := by
  have hh := b.balance h m
  by_cases hz : b.z m = 0
  · rw [den,num,if_pos hz,if_pos hz]
    by_cases hu : b.u m = 0
    · simp [hu]
    rw [if_neg hu]
    rw [hz] at hh
    apply mul_left_cancel₀ h.2.1
    linear_combination -b.u m * hh
  rw [den,num,if_neg hz,if_neg hz]
  linear_combination b.u m * hh

theorem translate (m : Fin 21) (η : ProfileCol K) (k : K) :
    b.den m (η+k • c.first) = b.den m η ∧
    b.num m (η+k • c.first) = b.num m η + k * b.z m := by
  by_cases h : b.z m = 0
  · simp [den,num,h]
  simp only [den,num,if_neg h,dotProduct_add,dotProduct_smul,b.hα,b.hβ,b.hδ,smul_eq_mul]
  constructor <;> ring

theorem at_r (m : Fin 21) :
    b.den m (C.V A.r) ≠ 0 ∧ (b.z m ≠ 0 → b.den m (C.V A.r) = b.z m) := by
  by_cases h : b.z m = 0
  · by_cases hu : b.u m = 0 <;> simp [den,h,hu]
  simp [den,h,b.hβr,b.hδr]

theorem reg (m : Fin 21) : Regular (b.den m) ∧ Regular (b.num m) := by
  have rg (w : ProfileCol K) : Regular (fun v => w ⬝ᵥ v) := by
    exact Regular.lin (dotProductBilin K K w)
  by_cases hz : b.z m = 0
  · unfold den num
    simp only [if_pos hz]
    exact ⟨Regular.const _,Regular.const _⟩
  unfold den num
  simp only [if_neg hz]
  exact ⟨((Regular.const _).mul (rg b.β)).sub ((Regular.const _).mul (rg b.δ)),
    ((Regular.const _).mul (rg b.α)).sub ((Regular.const _).mul (rg b.δ))⟩

end Axes
end Chart
end Coords
end R21.GD

