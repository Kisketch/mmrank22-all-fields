import R21.PNoLine
set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K]

theorem direction_open (d : Alg21 K) :
    ∃ g : MvPolynomial (Fin 3) K, g ≠ 0 ∧ ∀ η, MvPolynomial.eval η g ≠ 0 →
      MatrixDirectionGeneric d.U η := by
  let I := Fin 21 × Fin 21 × Fin 3 × Fin 3
  let p := fun t : I =>
    matrixVectorPolynomial (d.U t.1) t.2.2.1 * matrixVectorPolynomial (d.U t.2.1) t.2.2.2 -
    matrixVectorPolynomial (d.U t.1) t.2.2.2 * matrixVectorPolynomial (d.U t.2.1) t.2.2.1
  obtain ⟨g,hg,hok⟩ := polynomial_open_finset
    (fun t : {t : I // p t ≠ 0} => p t.val) (fun t => t.property)
  refine ⟨g,hg,?_⟩
  intro η hη i j he x a b
  have hz : p (i,j,a,b) = 0 := by
    by_contra hn
    apply hok η hη ⟨(i,j,a,b),hn⟩
    simp only [p,map_sub,map_mul,matrixVectorPolynomial_eval,he a b,sub_self]
  have hh := congrArg (MvPolynomial.eval x) hz
  simpa only [p,map_sub,map_mul,matrixVectorPolynomial_eval,map_zero,sub_eq_zero] using hh

theorem direction_units (d : Alg21 K) (η : ProfileCol K) (u : Fin 21 → Kˣ)
    (hg : MatrixDirectionGeneric d.U η) : MatrixDirectionGeneric (d.rescale u).U η := by
  intro i j he x a b
  have aux (t : ProfileCol K) (r s : Fin 3) :
      ((d.rescale u).U i *ᵥ t) r * ((d.rescale u).U j *ᵥ t) s =
        ((↑((u i)⁻¹) : K) * (↑((u j)⁻¹) : K)) * ((d.U i *ᵥ t) r * (d.U j *ᵥ t) s) := by
    simp only [ExactAlgorithm.rescale,Coefficients.rescale,Units.smul_def,smul_mulVec,
      Pi.smul_apply,smul_eq_mul]
    ring
  have h (r s : Fin 3) := he r s
  simp only [aux] at h
  have hm := mul_ne_zero (Units.ne_zero (u i)⁻¹) (Units.ne_zero (u j)⁻¹)
  rw [aux,aux,hg i j (fun r s => mul_left_cancel₀ hm (h r s)) x a b]

theorem high_units (d : Alg21 K) (u : Fin 21 → Kˣ) :
    highSpan (d.rescale u) = highSpan d := by
  have h : high (d.rescale u) = high d := by
    ext i
    unfold high
    rw [Finset.mem_filter,Finset.mem_filter]
    change (_ ∧ 2 ≤ ((↑((u i)⁻¹) : K) • d.U i).rank) ↔ _
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (Units.ne_zero (u i)⁻¹))]
  unfold highSpan
  rw [h]
  rfl

def Good (d : Alg21 K) (η : ProfileCol K) : Prop :=
  MatrixDirectionGeneric d.U η ∧ finrank K (sample (sliceSpace (highSpan d)) η).ker ≤ 3

theorem good_open (d : Alg21 K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, MvPolynomial.eval η p ≠ 0 → Good d η := by
  obtain ⟨p,hp,hg⟩ := direction_open d
  obtain ⟨q,hq,hm⟩ := high_open d
  refine ⟨p*q,mul_ne_zero hp hq,?_⟩
  intro η h
  rw [map_mul] at h
  exact ⟨hg η (left_ne_zero_of_mul h),hm η (right_ne_zero_of_mul h)⟩

theorem anchor_241 [IsAlgClosed K] (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : Good d η) (hc : AtColumn d η) (ht : profile d η = (2,4,1)) :
    Nonempty (PhysicalAtom d) := by
  obtain ⟨h72,_,u,c,hf,_⟩ := hc
  apply (anchor_or_line d η hn h72 u c hf ht).resolve_right
  apply no_line _ η hn ((w72_generic_rescale d u η).mpr h72)
    (direction_units d η u hg.1) c hf ((profile_preserved d η u).trans ht)
  rw [high_units]
  exact hg.2

#print axioms good_open
#print axioms anchor_241
end R21.Flat
