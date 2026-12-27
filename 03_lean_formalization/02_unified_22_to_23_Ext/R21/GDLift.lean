import R21.GDEquations

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem matrix_read (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hp : PairEq d η J a y h f ζ) (v : ProfileCol K) :
    d.toCoefficients.beta (vecMulVec (J.val *ᵥ v) h + (y ⬝ᵥ v) • vecMulVec (J.val *ᵥ a) f) =
      input d η v * ζ := by
  funext i
  change trace (d.V i * (vecMulVec (J.val *ᵥ v) h +
    (y ⬝ᵥ v) • vecMulVec (J.val *ᵥ a) f)) =
    d.toCoefficients.alpha (hyperplaneInput η v).val i * ζ i
  rw [Coefficients.alpha_hyperplaneInput_apply,Matrix.mul_add,Matrix.mul_smul,
    trace_add,trace_smul,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm _ h,dotProduct_comm _ f,smul_eq_mul]
  exact hp.2.2.2 i v

theorem in_second (hn : η ≠ 0) (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hp : PairEq d η J a y h f ζ) : ζ ∈ second d η := by
  apply MMRank.mem_conductor.mpr
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨v,hv⟩ := hyperplaneInput_surjective (P := Fin 3) η hn ⟨A,hA⟩
  have he : d.toCoefficients.alpha A = input d η v :=
    congrArg d.toCoefficients.alpha (congrArg Subtype.val hv.symm)
  rw [he]
  refine ⟨_,?_,matrix_read J a y h f ζ hp v⟩
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨r,rfl⟩
  change η ⬝ᵥ (r ᵥ* (vecMulVec (J.val *ᵥ v) h + (y ⬝ᵥ v) • vecMulVec (J.val *ᵥ a) f)) = 0
  rw [vecMul_add,vecMul_smul,vecMul_vecMulVec,vecMul_vecMulVec,dotProduct_add,dotProduct_smul,
    dotProduct_smul,dotProduct_smul,hp.1,hp.2.1,smul_zero,smul_zero,smul_zero,zero_add]

theorem axis_lift (hn : η ≠ 0) (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hya : y ⬝ᵥ a ≠ 0) (hp : PairEq d η J a y h f ζ) :
    ∃ (z : second d η) (t : ProfileCol K), z ≠ 0 ∧
      bundle d η z t = vecMulVec (J.val *ᵥ a) y := by
  let z : second d η := ⟨ζ,in_second hn J a y h f ζ hp⟩
  obtain ⟨_,t,_,_,hth,htf⟩ := two_independent_dual_rows h f hp.2.2.1
  have hB (v) : readB d η z v =
      vecMulVec (J.val *ᵥ v) h + (y ⬝ᵥ v) • vecMulVec (J.val *ᵥ a) f := by
    apply d.beta_injective
    rw [matrix_read J a y h f ζ hp]
    exact d.beta_secondConductorMatrix _ z (hyperplaneInput η v)
  have he (v : ProfileCol K) :
      bundle d η z t *ᵥ v = (y ⬝ᵥ v) • (J.val *ᵥ a) := by
    rw [← readB_apply,hB,add_mulVec,smul_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      dotProduct_comm h,dotProduct_comm f,hth,htf,op_smul_eq_smul,op_smul_eq_smul,
      zero_smul,one_smul,zero_add]
  refine ⟨z,t,?_,?_⟩
  · intro hz
    have hz' : readB d η z a = 0 := by
      apply d.beta_injective
      have hh := d.beta_secondConductorMatrix (coordinateHyperplane η) z (hyperplaneInput η a)
      rw [hz,Submodule.coe_zero,mul_zero] at hh
      rw [map_zero,hz]
      exact hh
    have hh := he a
    rw [← readB_apply,hz',zero_mulVec] at hh
    have hx := (smul_eq_zero.mp hh.symm).resolve_left hya
    have ha := (Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (hx.trans (mulVec_zero _).symm)
    exact hya (by rw [ha,dotProduct_zero])
  · ext i j
    have hh := he (Pi.single j 1)
    simpa [vecMulVec_apply,mul_comm] using congrFun hh i

theorem cost_four (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hya : y ⬝ᵥ a ≠ 0) (hp : PairEq d η J a y h f ζ)
    (u v : ProfileCol K) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0) :
    4 ≤ finrank K (pairWords d η u v) := by
  obtain ⟨z,t,hz,he⟩ := axis_lift hn J a y h f ζ hya hp
  have ha : a ≠ 0 := fun e => hya (by rw [e,dotProduct_zero])
  have hy : y ≠ 0 := fun e => hya (by rw [e,zero_dotProduct])
  have hx : J.val *ᵥ a ≠ 0 := fun e =>
    ha ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (e.trans (mulVec_zero _).symm))
  exact lift_cost d η hn core hf ht z hz t _ y hx hy he u v hu hv
end R21.GD
