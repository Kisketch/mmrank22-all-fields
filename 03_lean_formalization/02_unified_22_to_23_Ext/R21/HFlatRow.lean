import R21.HOffFlat
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]


include F in
theorem find_row : ∃ u : ProfileCol K, u ⬝ᵥ A.x = 1 ∧ u ⬝ᵥ e.first = 0 := by
  have hx : d.V i *ᵥ A.x ≠ 0 := by
    obtain ⟨r,hr,h⟩ := input_visible A
    rw [h];exact smul_ne_zero hr c.first_ne_zero
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ hx
  exact ⟨u ᵥ* d.V i,by rwa [← dotProduct_mulVec],by rw [← dotProduct_mulVec,F.pivot_zero,dotProduct_zero]⟩

noncomputable def rowCoeff (F : Plane A) (g : Form K) (u v : ProfileCol K) : K :=
  ∑ j, if F.Z (A.observed j) = 0 then 0 else
    A.primary j (F.B 1) * g (A.observed j) * (u ⬝ᵥ (d.W j *ᵥ v))

noncomputable def flatRow (A : Axes d c e ξ i) (t : ProfileCol K) :=
  A.primary i t • A.side t - (A.side t ⬝ᵥ (d.U i *ᵥ t)) • c.last

theorem flatRow_eval (t : ProfileCol K) (j : Fin 21) :
    flatRow A t ⬝ᵥ (d.U j *ᵥ t) = eval t (A.cleared j) := by
  rw [flatRow,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,cleared_eval]
  rfl

theorem scalar_test (u v t w : ProfileCol K) (hu : u ⬝ᵥ A.x = 1) (g : Form K) :
    g t * (w ⬝ᵥ v) =
      ∑ j, (w ⬝ᵥ (d.U j *ᵥ t)) * g (A.observed j) * (u ⬝ᵥ (d.W j *ᵥ v)) := by
  have hh := congrArg (fun M : Mat K => u ⬝ᵥ (M *ᵥ v)) (test_sum (A := A) t w g)
  rw [Matrix.sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,vecMulVec_mulVec,
    op_smul_eq_smul,dotProduct_smul,hu,smul_eq_mul,smul_eq_mul,mul_one] at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem flat_y_coeff (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed)
    (u v : ProfileCol K) (hu : u ⬝ᵥ A.x = 1) :
    F.rowCoeff F.Y u v = c.last ⬝ᵥ v := by
  have hh := scalar_test u v (F.B 1) c.last hu F.Y
  rw [show F.Y (F.B 1) = 1 by simp [Y,Basis.coord_apply],one_mul] at hh
  rw [hh,rowCoeff]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hz
  · by_cases hy : F.Y (A.observed j) = 0
    · rw [hy,mul_zero,zero_mul]
    have he : c.last ⬝ᵥ (d.U j *ᵥ F.B 1) = 0 := DFunLike.congr_fun (F.no_flat_y hd hn j hz hy) _
    rw [he,zero_mul,zero_mul]
  rfl

theorem row_test (t u v : ProfileCol K) (hu : u ⬝ᵥ A.x = 1)
    (r : K) (hr : ∀ j, F.Z (A.observed j) ≠ 0 → eval t (A.cleared j) = r * A.primary j (F.B 1))
    (g : Form K) (hv : ∀ j, F.Z (A.observed j) = 0 → eval t (A.cleared j) ≠ 0 →
      g (A.observed j) ≠ 0 → u ⬝ᵥ (d.W j *ᵥ v) = 0) :
    g t * (flatRow A t ⬝ᵥ v) = r * F.rowCoeff g u v := by
  rw [scalar_test u v t _ hu,rowCoeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [flatRow_eval]
  split_ifs with hz
  · by_cases h0 : eval t (A.cleared j) = 0
    · rw [h0,zero_mul,zero_mul,mul_zero]
    by_cases h1 : g (A.observed j) = 0
    · rw [h1,mul_zero,zero_mul,mul_zero]
    rw [hv j hz h0 h1,mul_zero,mul_zero]
  rw [hr j hz,mul_assoc,mul_assoc,mul_assoc]

#print axioms find_row
#print axioms flat_y_coeff
#print axioms row_test
end Plane
end Axes
end R21.Solo
