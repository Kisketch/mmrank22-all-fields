import R21.TActualPole
set_option autoImplicit false
set_option maxHeartbeats 730000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem top_column (hn : η ≠ 0) (w : firstD d η)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (hy : y ≠ 0)
    (h : AxisForm d η J a y)
    (i : Fin 21) (hi : d.U i *ᵥ η ∈ Submodule.span K {y}) (hi0 : d.U i *ᵥ η ≠ 0) :
    d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a) ∈
      fixedColumnSpace (Q := Fin 3) (d.U i *ᵥ η) := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi
  have hr0 : r ≠ 0 := by intro h0;rw [h0,zero_smul] at hr;exact hi0 hr.symm
  obtain ⟨k,hk⟩ := block_top d η hn J a y hy h w
  have hh := congrArg (fun D : Mat K => D * (↑(J⁻¹) : Mat K)) hk
  simp only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.smul_mul,vecMulVec_mul] at hh
  rw [hh,← hr]
  refine ⟨(k / r) • (y ᵥ* (↑(J⁻¹) : Mat K)),?_⟩
  change vecMulVec (r • y) _ = _
  rw [smul_vecMulVec,vecMulVec_smul,smul_smul,mul_div_cancel₀ _ hr0]

theorem pin_one (c : PhysicalAtom d.rotate) (i : Fin 21) (C : Mat K)
    (h : ∀ j ∈ c.support, j ≠ i → d.toCoefficients.gamma C j = 0) :
    c.test * C = (d.toCoefficients.gamma C i * d.toCoefficients.alpha c.test i) • d.V i := by
  have hh := d.rotate.rotate.exact_formula C c.test
  change c.test * C = ∑ j, (d.toCoefficients.gamma C j * d.toCoefficients.alpha c.test j) • d.V j at hh
  rw [hh,Finset.sum_eq_single i]
  · intro j _ hji
    by_cases hj : j ∈ c.support
    · rw [h j hj hji,zero_mul,zero_smul]
    have hz : d.toCoefficients.alpha c.test j = 0 := not_ne_iff.mp hj
    rw [hz,mul_zero,zero_smul]
  · simp

theorem pin_trace (c : PhysicalAtom d.rotate) (i : Fin 21)
    (C : Mat K) (hc : C ∈ fixedColumnSpace (Q := Fin 3) (d.U i *ᵥ η))
    (h : ∀ j ∈ c.support, j ≠ i → d.toCoefficients.gamma C j = 0)
    (T : Mat K) :
    (c.last ⬝ᵥ (d.U i *ᵥ η)) • (trace (T*C) • c.first) =
      (d.toCoefficients.gamma C i * d.toCoefficients.alpha c.test i) •
        d.toCoefficients.physicalContraction η i T := by
  have he := congrArg (fun B : Mat K => B *ᵥ (T *ᵥ (d.U i *ᵥ η))) (pin_one c i C h)
  rw [smul_mulVec] at he
  refine Eq.trans ?_ he
  obtain ⟨r,hr⟩ := hc
  change vecMulVec (d.U i *ᵥ η) r = C at hr
  rw [← hr,mul_vecMulVec,trace_vecMulVec,PhysicalAtom.test,vecMulVec_mul_vecMulVec,
    vecMulVec_mulVec,op_smul_eq_smul,smul_dotProduct,smul_eq_mul,dotProduct_comm r,smul_smul]

theorem pivot_ratio (hn : η ≠ 0) (w : firstD d η) (a : ProfileCol K)
    (c : PhysicalAtom d.rotate) (i : Fin 21)
    (hC : d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a) ∈
      fixedColumnSpace (Q := Fin 3) (d.U i *ᵥ η))
    (h : ∀ j ∈ c.support, j ≠ i → a ⬝ᵥ (d.U j *ᵥ η) = 0)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η)) :
    let A := c.last ⬝ᵥ (d.U i *ᵥ η)
    let coefi := c.last ⬝ᵥ (d.U i *ᵥ c.first)
    ∀ j, A * (w.val j * (a ⬝ᵥ (d.U j *ᵥ c.first))) =
      if j = i then ((a ⬝ᵥ (d.U i *ᵥ η)) * w.val i) * coefi else 0 := by
  intro A coefi
  let C := d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)
  let Q := d.toCoefficients.physicalContraction η
  have hh (j) : d.toCoefficients.gamma C j = (a ⬝ᵥ (d.U j *ᵥ η)) * w.val j := by
    unfold C; rw [gamma_conductorMatrix,Pi.mul_apply,Coefficients.alpha_hyperplaneInput_apply]
  have hz (j) (hj : j ∈ c.support) (hne : j ≠ i) : d.toCoefficients.gamma C j = 0 := by
    rw [hh,h j hj hne,zero_mul]
  have hα (j) : d.toCoefficients.alpha (vecMulVec c.first a) j = a ⬝ᵥ (d.U j *ᵥ c.first) :=
    d.toCoefficients.alpha_hyperplaneInput_apply c.first a j
  let k := ((a ⬝ᵥ (d.U i *ᵥ η)) * w.val i) * coefi
  let z := fun j => A * (w.val j * (a ⬝ᵥ (d.U j *ᵥ c.first)))
  have hsum : ∑ j, z j • Q j = k • Q i := by
    apply LinearMap.ext
    intro T
    rw [LinearMap.sum_apply,LinearMap.smul_apply]
    have hread := d.physicalContraction_weighted_reconstruction η hn w a c.first T
    have ht := pin_trace (η := η) c i C hC hz T
    rw [hh,show d.toCoefficients.alpha c.test i = coefi from
      d.toCoefficients.alpha_hyperplaneInput_apply c.first c.last i] at ht
    simp_rw [hα] at hread
    refine Eq.trans ?_ ht
    rw [← show (∑ j, (w.val j * (a ⬝ᵥ (d.U j *ᵥ c.first))) • Q j T) =
      trace (T * C) • c.first from hread,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.smul_apply,smul_smul]
  have h0 : ∑ j, (z j - if j = i then k else 0) • Q j = 0 := by
    have hadd (j : Fin 21) : (z j - if j = i then k else 0) • Q j =
        z j • Q j - (if j = i then k else 0) • Q j := by
      apply LinearMap.ext
      intro T
      funext r
      simp only [LinearMap.smul_apply,LinearMap.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sub_mul]
    rw [Finset.sum_congr rfl (fun j _ => hadd j),Finset.sum_sub_distrib,hsum,sub_eq_zero,Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  exact fun j => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 j)

theorem fixed_axis (hn : η ≠ 0) (w : firstD d η)
    (hw : ∀ u, input d η u * w.val = 0 → u = 0)
    (a : ProfileCol K) (ha : a ≠ 0)
    (c : PhysicalAtom d.rotate) (i : Fin 21) (hi : i ∈ c.support)
    (hC : d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a) ∈
      fixedColumnSpace (Q := Fin 3) (d.U i *ᵥ η))
    (h : ∀ j ∈ c.support, j ≠ i → a ⬝ᵥ (d.U j *ᵥ η) = 0)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (hsi : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0) :
    let p := c.first
    let s := c.last
    let G := {j | w.val j ≠ 0 ∧ j ≠ i}
    a ⬝ᵥ (d.U i *ᵥ p) ≠ 0 ∧
    (s ⬝ᵥ (d.U i *ᵥ η)) * (a ⬝ᵥ (d.U i *ᵥ p)) =
      (a ⬝ᵥ (d.U i *ᵥ η)) * (s ⬝ᵥ (d.U i *ᵥ p)) ∧
    (∀ j ∈ G, a ⬝ᵥ (d.U j *ᵥ p) = 0) ∧
    (∀ r : ProfileCol K, (∀ j ∈ G, r ⬝ᵥ (d.U j *ᵥ p) = 0) → ∃ k : K, r = k • a) := by
  intro p s G
  have hh := pivot_ratio hn w a c i hC h hli
  have hg (j) (hj : j ∈ G) : a ⬝ᵥ (d.U j *ᵥ p) = 0 := by
    have he := hh j
    rw [if_neg hj.2] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hsi)).resolve_left hj.1
  have h0 : w.val i ≠ 0 ∧ a ⬝ᵥ (d.U i *ᵥ p) ≠ 0 := by
    by_contra hbad
    apply ha
    apply free_all_columns d η hn w hw p c.first_ne_zero
    intro j hj
    by_cases hji : j = i
    · subst j
      by_contra hh'
      exact hbad ⟨hj,hh'⟩
    exact hg j ⟨hj,hji⟩
  refine ⟨h0.2,?_,hg,?_⟩
  · apply mul_left_cancel₀ h0.1
    have ht := hh i
    rw [if_pos rfl] at ht
    unfold p s
    linear_combination ht
  intro r hr
  let k := (r ⬝ᵥ (d.U i *ᵥ p)) / (a ⬝ᵥ (d.U i *ᵥ p))
  refine ⟨k,sub_eq_zero.mp ?_⟩
  apply free_all_columns d η hn w hw p c.first_ne_zero
  intro j hj
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  by_cases hji : j = i
  · subst j;unfold k;rw [div_mul_cancel₀ _ h0.2,sub_self]
  rw [hr j ⟨hj,hji⟩,hg j ⟨hj,hji⟩,mul_zero,sub_zero]

#print axioms fixed_axis
#print axioms pivot_ratio
#print axioms top_column
#print axioms pin_trace
end R21.Pole
