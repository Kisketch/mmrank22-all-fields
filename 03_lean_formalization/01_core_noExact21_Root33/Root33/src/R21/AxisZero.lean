import R21.ZeroWord

set_option autoImplicit false
set_option maxHeartbeats 700000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem symmetric_axis_zero (A : Mat K) (hs : Aᵀ = A)
    (y : ProfileCol K) (i : Fin 3) (hi : y i ≠ 0)
    (hr : ∀ u, u ᵥ* A ∈ Submodule.span K {y})
    (hz : A i i = 0) : A = 0 := by
  have rows (j : Fin 3) : ∃ k : K, k • y = A j := by
    have h := hr (Pi.single j 1)
    rw [single_vecMul,one_smul] at h
    exact Submodule.mem_span_singleton.mp h
  have kill (j : Fin 3) (hj : A j i = 0) : A j = 0 := by
    obtain ⟨k,hk⟩ := rows j
    have ht : k * y i = 0 := (congrFun hk i).trans hj
    rw [(mul_eq_zero.mp ht).resolve_right hi,zero_smul] at hk
    exact hk.symm
  have hrow := kill i hz
  ext j l
  have hji : A j i = 0 := by
    change Aᵀ i j = 0
    rw [hs,hrow];rfl
  exact congrFun (kill j hji) l

def AxisForm (d : Alg21 K) (η : ProfileCol K) (J : (Mat K)ˣ)
    (a y : ProfileCol K) : Prop :=
  ∀ C : Mat K, d.toCoefficients.gamma C ∈
    (d.toCoefficients.alphaOn (coordinateHyperplane η)) *
      conductor d.toCoefficients.gamma.range
        (d.toCoefficients.alphaOn (coordinateHyperplane η)) →
      (C * J.val)ᵀ = C * J.val ∧
      (C * J.val) *ᵥ a ∈ Submodule.span K {y}

theorem axis_zero (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hf : AxisForm d η J a y)
    (hd : (profile d η).1 = 2) :
    let M := d.toCoefficients.alphaOn (coordinateHyperplane η)
    let D := conductor d.toCoefficients.gamma.range M
    let m := d.toCoefficients.alpha (hyperplaneInput η a).val
    m ∈ M ∧ m ≠ 0 ∧ ∃ w ∈ D, w ≠ 0 ∧ m * w = 0 := by
  intro M D m
  have hm : m ∈ M := ⟨_, (hyperplaneInput η a).property, rfl⟩
  have hmn : m ≠ 0 := by
    intro hz
    have he : (hyperplaneInput η a).val = 0 := d.alpha_injective (hz.trans (map_zero _).symm)
    exact ha (hyperplaneInput_injective η hn ((show hyperplaneInput η a = 0 from
      Subtype.ext he).trans (map_zero _).symm))
  refine ⟨hm,hmn,?_⟩
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by simpa [funext_iff] using hy
  let g : D →ₗ[K] Mat K := conductorLift d.toCoefficients.gamma d.gamma_injective M ⟨m,hm⟩
  let f : D →ₗ[K] K := {
    toFun := fun w => (g w * J.val) i i
    map_add' := by intros; simp [add_mul]
    map_smul' := by intros; simp [Matrix.smul_mul] }
  have hex : ∃ w : D, w ≠ 0 ∧ f w = 0 := by
    by_contra! h
    have hin : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro w hw
      exact Classical.byContradiction fun hw0 => h w hw0 hw
    have hh := LinearMap.finrank_le_finrank_of_injective hin
    change finrank K D = 2 at hd
    rw [hd,Module.finrank_self] at hh
    omega
  obtain ⟨w,hw,hfw⟩ := hex
  let C := fun u => d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η u)
  have form (u : ProfileCol K) : (C u * J.val)ᵀ = C u * J.val ∧
      (C u * J.val) *ᵥ a ∈ Submodule.span K {y} := by
    apply hf
    unfold C
    rw [gamma_conductorMatrix]
    exact Submodule.mul_mem_mul ⟨_,(hyperplaneInput η u).property,rfl⟩ w.property
  have hrow (u : ProfileCol K) : u ᵥ* (C a * J.val) ∈ Submodule.span K {y} := by
    have hr : u ᵥ* C a = a ᵥ* C u := d.conductorMatrix_hyperplane_reciprocity η hn w a u
    rw [← vecMul_vecMul,hr,vecMul_vecMul,← mulVec_transpose,(form u).1]
    exact (form u).2
  have hz : C a * J.val = 0 := symmetric_axis_zero _ (form a).1 y i hi hrow hfw
  have hzero : C a = 0 := by
    have e := congrArg (fun B : Mat K => B * (↑(J⁻¹) : Mat K)) hz
    simpa [Matrix.mul_assoc] using e
  refine ⟨w.val,w.property,fun h => hw (Subtype.ext h),?_⟩
  change m * w.val = 0
  exact (d.gamma_conductorMatrix _ w (hyperplaneInput η a)).symm.trans
    ((congrArg d.toCoefficients.gamma hzero).trans (map_zero _))

#print axioms symmetric_axis_zero
#print axioms axis_zero
end R21.Pure
