import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MMRank23

/-- The coefficients of a binary quadratic vanish if it vanishes at three
vectors with nonzero pairwise determinants. -/
theorem binaryQuadratic_coefficients_eq_zero
    {K : Type*} [Field K]
    (a b c x₁ y₁ x₂ y₂ x₃ y₃ : K)
    (h₁ : a * x₁ ^ 2 + b * (x₁ * y₁) + c * y₁ ^ 2 = 0)
    (h₂ : a * x₂ ^ 2 + b * (x₂ * y₂) + c * y₂ ^ 2 = 0)
    (h₃ : a * x₃ ^ 2 + b * (x₃ * y₃) + c * y₃ ^ 2 = 0)
    (h₁₂ : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (h₁₃ : x₁ * y₃ - x₃ * y₁ ≠ 0)
    (h₂₃ : x₂ * y₃ - x₃ * y₂ ≠ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let q₁ := a * x₁ ^ 2 + b * (x₁ * y₁) + c * y₁ ^ 2
  let q₂ := a * x₂ ^ 2 + b * (x₂ * y₂) + c * y₂ ^ 2
  let q₃ := a * x₃ ^ 2 + b * (x₃ * y₃) + c * y₃ ^ 2
  let d₁₂ := x₁ * y₂ - x₂ * y₁
  let d₁₃ := x₁ * y₃ - x₃ * y₁
  let d₂₃ := x₂ * y₃ - x₃ * y₂
  let det := d₁₂ * d₁₃ * d₂₃
  have hdet : det ≠ 0 := mul_ne_zero (mul_ne_zero h₁₂ h₁₃) h₂₃
  have hq₁ : q₁ = 0 := h₁
  have hq₂ : q₂ = 0 := h₂
  have hq₃ : q₃ = 0 := h₃
  have ha : det * a = 0 := by
    calc
      det * a = (y₂ * y₃ * d₂₃) * q₁ - (y₁ * y₃ * d₁₃) * q₂
          + (y₁ * y₂ * d₁₂) * q₃ := by
        dsimp only [det, d₁₂, d₁₃, d₂₃, q₁, q₂, q₃]
        ring
      _ = 0 := by simp [hq₁, hq₂, hq₃]
  have hb : det * b = 0 := by
    calc
      det * b = -((x₂ * y₃ + x₃ * y₂) * d₂₃) * q₁
          + ((x₁ * y₃ + x₃ * y₁) * d₁₃) * q₂
          - ((x₁ * y₂ + x₂ * y₁) * d₁₂) * q₃ := by
        dsimp only [det, d₁₂, d₁₃, d₂₃, q₁, q₂, q₃]
        ring
      _ = 0 := by simp [hq₁, hq₂, hq₃]
  have hc : det * c = 0 := by
    calc
      det * c = (x₂ * x₃ * d₂₃) * q₁ - (x₁ * x₃ * d₁₃) * q₂
          + (x₁ * x₂ * d₁₂) * q₃ := by
        dsimp only [det, d₁₂, d₁₃, d₂₃, q₁, q₂, q₃]
        ring
      _ = 0 := by simp [hq₁, hq₂, hq₃]
  exact ⟨(mul_eq_zero.mp ha).resolve_left hdet,
    (mul_eq_zero.mp hb).resolve_left hdet, (mul_eq_zero.mp hc).resolve_left hdet⟩

#print axioms binaryQuadratic_coefficients_eq_zero

end MMRank23
