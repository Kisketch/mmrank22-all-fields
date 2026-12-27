import R21.WCount
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

open MvPolynomial

theorem directionOpen (d : Full K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧
      ∀ η, eval η p ≠ 0 → MatrixDirectionGeneric d.U η := by
  let R := Fin 21 × Fin 21 × Fin 3 × Fin 3
  let f : R → MvPolynomial (Fin 3) K := fun z =>
    matrixVectorPolynomial (d.U z.1) z.2.2.1 * matrixVectorPolynomial (d.U z.2.1) z.2.2.2 -
    matrixVectorPolynomial (d.U z.1) z.2.2.2 * matrixVectorPolynomial (d.U z.2.1) z.2.2.1
  obtain ⟨p,hp,ho⟩ := polynomial_open_finset (fun z : {z : R // f z ≠ 0} => f z.val)
    (fun z => z.property)
  refine ⟨p,hp,?_⟩
  intro η hη i j h x a b
  have hz : f (i,j,a,b) = 0 := by
    by_contra hn
    apply ho η hη ⟨(i,j,a,b),hn⟩
    simp only [f,map_sub,map_mul,matrixVectorPolynomial_eval,h a b,sub_self]
  have hh := congrArg (eval x) hz
  simpa only [f,map_sub,map_mul,matrixVectorPolynomial_eval,map_zero,sub_eq_zero] using hh

theorem direction_scale (d : Full K) (η : Col K) (hg : MatrixDirectionGeneric d.U η)
    (u : Fin 21 → Kˣ) : MatrixDirectionGeneric (d.rescale u).U η := by
  let s (i : Fin 21) := ((u i)⁻¹ : Kˣ).val
  have eq (i j : Fin 21) (x : Col K) (a b : Fin 3) :
      ((d.rescale u).U i *ᵥ x) a * ((d.rescale u).U j *ᵥ x) b =
      s i * s j * ((d.U i *ᵥ x) a * (d.U j *ᵥ x) b) := by
    change ((s i • d.U i) *ᵥ x) a * ((s j • d.U j) *ᵥ x) b = _
    rw [smul_mulVec,smul_mulVec,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  intro i j h x a b
  have hn : s i * s j ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have h0 (c e : Fin 3) : (d.U i *ᵥ η) c * (d.U j *ᵥ η) e =
      (d.U i *ᵥ η) e * (d.U j *ᵥ η) c := by
    apply mul_left_cancel₀ hn
    rw [← eq,← eq,h]
  rw [eq,eq,hg i j h0 x a b]

theorem chooseColumn [Infinite K] (d : Full K) (p : MvPolynomial (Fin 3) K) (hp : p ≠ 0) :
    ∃ (η : Col K) (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore),
      eval η p ≠ 0 ∧ c.F = coordinateHyperplane η ∧
      Good (d.rescale u) η ∧ MatrixDirectionGeneric (d.rescale u).U η := by
  have hn := d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl
  let R (i : Fin 21) := (d.V i).vecMulLinear.ker
  obtain ⟨q,hq,hgood⟩ := directionOpen d
  obtain ⟨w,hw,hwGood⟩ := polynomial_open_hyperplane_constraints R
    (fun _ : Unit => p*q) (fun _ => mul_ne_zero hp hq)
  obtain ⟨g,hg,hgGood⟩ := d.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => w) (fun _ => hw)
  obtain ⟨η,hηg⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨hη,hcol,ha,hb,hnz,hηw⟩ := hgGood η (hηg ())
  obtain ⟨_,_,hShrink,hηp⟩ := hwGood η (hηw ())
  have hG := w72_saturation_generic_of_shrink d η hη hShrink
  obtain ⟨u,c,hF⟩ := d.exists_rescale_normalized_hyperplane_of_supported hn η hη hcol ha hb hnz
  have hne := hηp ()
  rw [map_mul] at hne
  exact ⟨η,u,c,left_ne_zero_of_mul hne,hF,⟨hη,hF ▸ c.full_nz,hG⟩,
    direction_scale d η (hgood η (right_ne_zero_of_mul hne)) u⟩

end R21.W
