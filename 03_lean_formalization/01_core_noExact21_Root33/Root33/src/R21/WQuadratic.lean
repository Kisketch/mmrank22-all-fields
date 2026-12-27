import R21.WMinor
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)} {i : J}

namespace Slice
variable (s : Slice B H i)

theorem equation (m n w : J → K) 
    (h : (n i • m - m i • n) * w ∈ B * cut H i) :
    ∃ a b c d : K, ∀ j, Active (cut H i) j →
      (a + b * s.param j + c * s.param j ^ 2 + d * s.param j ^ 3) * (s.x j * s.c j) =
      (n i * m j - m i * n j) * w j := s.interpolate _ h

theorem reduce (h : s.Long) (w : J → K) (hw : w ∈ H) :
    ∃ a b : K, ∀ j, Active (cut H i) j →
      (s.y i ^ 2 - s.x i * s.z i) * w j = a * s.c j + b * s.b j := by
  let A := s.x i
  let B₁ := s.y i
  let C := s.z i
  obtain ⟨f,g,k⟩ := s.minors w hw
  obtain ⟨a,b,c,d,hp⟩ := s.equation s.x s.y w f
  obtain ⟨e,l,m,n,hq⟩ := s.equation s.x s.z w g
  obtain ⟨r,t,u,v,hr⟩ := s.equation s.y s.z w k
  have he (j : J) (hj : Active (cut H i) j) :
      (a + b * s.param j + c * s.param j ^ 2 + d * s.param j ^ 3) * s.c j =
        (B₁ - A * s.param j) * w j ∧
      (e + l * s.param j + m * s.param j ^ 2 + n * s.param j ^ 3) * s.c j =
        (C - A * s.param j ^ 2) * w j ∧
      (r + t * s.param j + u * s.param j ^ 2 + v * s.param j ^ 3) * s.c j =
        (C * s.param j - B₁ * s.param j ^ 2) * w j := by
    obtain ⟨_,h1,h2⟩ := s.values j hj
    have hx := s.nz s.d₃ s.unit j hj
    have h3 := hp j hj
    have h4 := hq j hj
    have h5 := hr j hj
    rw [h1] at h3
    rw [h2] at h4
    rw [h1,h2] at h5
    unfold A B₁ C
    refine ⟨mul_left_cancel₀ hx ?_,mul_left_cancel₀ hx ?_,mul_left_cancel₀ hx ?_⟩
    · linear_combination h3
    · linear_combination h4
    · linear_combination h5
  have h6 : -r = 0 ∧ e-t = 0 ∧ l-a-u = 0 ∧ m-b-v = 0 ∧ n-c = 0 ∧ -d = 0 := by
    apply s.dependence h
    intro j hj
    obtain ⟨h1,h2,h3⟩ := he j hj
    apply mul_right_cancel₀ (s.full j hj)
    rw [zero_mul]
    linear_combination s.param j * h2 - s.param j ^ 2 * h1 - h3
  have h7 : C*d-B₁*n+A*v = 0 := by
    have h8 := s.dependence h (C*a-B₁*e+A*r) (C*b-B₁*l+A*t)
      (C*c-B₁*m+A*u) (C*d-B₁*n+A*v) 0 0 (by
        intro j hj
        obtain ⟨h1,h2,h3⟩ := he j hj
        apply mul_right_cancel₀ (s.full j hj)
        rw [zero_mul]
        linear_combination C * h1 - B₁ * h2 + A * h3)
    exact h8.2.2.2.1
  obtain ⟨_,_,_,hmbv,hnc,hnd⟩ := h6
  have hd : d = 0 := neg_eq_zero.mp hnd
  have h8 : B₁*c+A*b-A*m = 0 := by
    linear_combination C * hd - h7 - B₁ * hnc - A * hmbv
  refine ⟨B₁*a - A*e,B₁*b + A*a - A*l,?_⟩
  intro j hj
  obtain ⟨h1,h2,_⟩ := he j hj
  rw [(s.values j hj).1]
  change (B₁^2-A*C) * w j = _
  linear_combination -(B₁+A*s.param j)*h1 + A*h2 +
    s.param j ^ 2 * s.c j * h8 - A*s.param j ^ 3*s.c j * hnc +
    (B₁+A*s.param j)*s.param j ^ 3*s.c j*hd

end Slice
end R21.W
