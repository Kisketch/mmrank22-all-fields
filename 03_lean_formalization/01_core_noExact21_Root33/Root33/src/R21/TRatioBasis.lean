import R21.TThreeRays
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

theorem make_basis (u v m : ProfileCol K) (L : Form K)
    (hu : L u = 0) (hv : L v = 0) (hm : L m ≠ 0)
    (hi : LinearIndependent K ![u,v]) :
    ∃ B : Basis (Fin 3) K (ProfileCol K), B 0 = u ∧ B 1 = v ∧ B 2 = m := by
  have h : LinearIndependent K ![u,v,m] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g he i
    change (∑ j, g j • ![u,v,m] j) = 0 at he
    simp [Fin.sum_univ_succ] at he
    have hz := congrArg L he
    simp only [map_add,map_smul,hu,hv,smul_zero,zero_add,map_zero,smul_eq_mul,mul_zero] at hz
    have h2 := (mul_eq_zero.mp hz).resolve_right hm
    rw [h2,zero_smul,add_zero] at he
    obtain ⟨h0,h1⟩ := LinearIndependent.pair_iff.mp hi _ _ he
    fin_cases i <;> assumption
  let B := basisOfLinearIndependentOfCardEqFinrank' ![u,v,m] h (by simp [ProfileCol])
  exact ⟨B,by simp [B],by simp [B],by simp [B]⟩

theorem expand_basis (B : Basis (Fin 3) K (ProfileCol K)) (t : ProfileCol K) :
    t = B.coord 0 t • B 0 + B.coord 1 t • B 1 + B.coord 2 t • B 2 := by
  simpa only [Fin.sum_univ_three,Basis.coord_apply] using (B.sum_repr t).symm

theorem eval_basis (B : Basis (Fin 3) K (ProfileCol K)) (r t : ProfileCol K) :
    r ⬝ᵥ t = B.coord 0 t * (r ⬝ᵥ B 0) + B.coord 1 t * (r ⬝ᵥ B 1) +
      B.coord 2 t * (r ⬝ᵥ B 2) := by
  have h := congrArg (fun t => r ⬝ᵥ t) (expand_basis B t)
  simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using h

theorem ratio_identity (X Y Z a b c A B C p q r s t : K) (hs : s ≠ 0)
    (h1 : X*p+Y*q+Z*r = 0) (h2 : X*s+Y*t = 0)
    (h3 : p+s*A = 0) (h4 : q+t*B = 0)
    (h5 : (a*p+b*q+c*r)+(a*s+b*t)*C = 0) :
    c*X*Y*(A-B) + a*Y*Z*(C-A) - b*X*Z*(C-B) = 0 := by
  apply mul_left_cancel₀ hs
  rw [mul_zero]
  linear_combination Y*Z*h5 - c*Y*h1 - (b*Z*(C-B)+c*Y*B)*h2 +
    (c*X*Y-a*Y*Z)*h3 + (c*Y*Y-b*Y*Z)*h4

#print axioms make_basis
#print axioms expand_basis
#print axioms ratio_identity
end R21.Pole
