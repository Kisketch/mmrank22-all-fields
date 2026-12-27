import R21.TExceptional
import R21.TYLabel
set_option autoImplicit false
set_option maxHeartbeats 740000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem scalar_square (A : Mat K) (hs : Aᵀ = A) (y : ProfileCol K) (hy : y ≠ 0)
    (hr : ∀ u, u ᵥ* A ∈ Submodule.span K {y}) :
    ∃ c : K, A = c • vecMulVec y y := by
  have hrow (i : Fin 3) : ∃ r : K, r • y = A i := by
    have h := hr (Pi.single i 1)
    rw [single_one_vecMul] at h
    exact Submodule.mem_span_singleton.mp h
  choose x hx using hrow
  have he : vecMulVec x y = A := by ext i j;exact congrFun (hx i) j
  rw [← he,transpose_vecMulVec] at hs
  obtain ⟨k,hk⟩ := exists_smul_of_cross_products_zero y x hy (by
    intro i j
    apply sub_eq_zero.mpr
    simpa only [vecMulVec_apply,mul_comm] using congrFun (congrFun hs i) j)
  exact ⟨k,by rw [← he,hk,smul_vecMulVec]⟩

theorem top_test (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (w : firstD d η) (hw : ∀ u, input d η u * w.val = 0 → u = 0)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y) :
    let C := d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)
    ∃ c : K, c ≠ 0 ∧ ∀ T : Mat K, trace (T*C) =
      c * (((↑(J⁻¹) : Mat K) *ᵥ (T *ᵥ y)) ⬝ᵥ y) := by
  let A := fun u => d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η u)
  have hm (u : ProfileCol K) : A u ∈ envelope d η := by
    change d.toCoefficients.gamma (A u) ∈ (d.toCoefficients.alphaOn (coordinateHyperplane η)) * firstD d η
    unfold A
    rw [gamma_conductorMatrix]
    exact Submodule.mul_mem_mul ⟨_,(hyperplaneInput η u).property,rfl⟩ w.property
  have hrow (u : ProfileCol K) : u ᵥ* (A a * J.val) ∈ Submodule.span K {y} := by
    have hr : u ᵥ* A a = a ᵥ* A u := d.conductorMatrix_hyperplane_reciprocity η hn w a u
    rw [← vecMul_vecMul,hr,vecMul_vecMul,← mulVec_transpose,(h _ (hm u)).1]
    exact (h _ (hm u)).2
  obtain ⟨c,hc⟩ := scalar_square _ (h _ (hm a)).1 y hy hrow
  have he : A a = c • vecMulVec y (y ᵥ* (↑(J⁻¹) : Mat K)) := by
    have hh := congrArg (fun D : Mat K => D * (↑(J⁻¹) : Mat K)) hc
    simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.smul_mul,vecMulVec_mul] using hh
  refine ⟨c,?_,?_⟩
  · intro hz
    rw [hz,zero_smul] at he
    exact ha (hw a ((d.gamma_conductorMatrix _ w (hyperplaneInput η a)).symm.trans
      ((congrArg d.toCoefficients.gamma he).trans (map_zero _))))
  intro T
  change trace (T * A a) = _
  rw [he,Matrix.mul_smul,trace_smul,mul_vecMulVec,trace_vecMulVec,smul_eq_mul,
    dotProduct_comm (T *ᵥ y),← dotProduct_mulVec,dotProduct_comm y]

theorem separate_read (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (w : firstD d η) (a v : ProfileCol K)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (k : Fin 21)
    (h : ∀ T, d.toCoefficients.physicalContraction η k T =
      trace (T * d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)) • v) :
    a ⬝ᵥ (d.U k *ᵥ v) ≠ 0 ∧
      ∀ i, w.val i ≠ 0 → i ≠ k → a ⬝ᵥ (d.U i *ᵥ v) = 0 := by
  let Q := d.toCoefficients.physicalContraction η
  let c := fun i => w.val i * d.toCoefficients.alpha (vecMulVec v a) i
  have he : ∑ i, c i • Q i = Q k := by
    apply LinearMap.ext
    intro T
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact (d.physicalContraction_weighted_reconstruction η hn w a v T).trans (h T).symm
  have hz : ∑ i, (c i - if i = k then (1 : K) else 0) • Q i = 0 := by
    have hadd (i : Fin 21) : (c i - if i = k then (1 : K) else 0) • Q i =
        c i • Q i - (if i = k then (1 : K) else 0) • Q i := by
      apply LinearMap.ext
      intro T
      funext j
      simp only [LinearMap.smul_apply,LinearMap.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sub_mul]
    rw [Finset.sum_congr rfl (fun i _ => hadd i),Finset.sum_sub_distrib,he]
    rw [sub_eq_zero,Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hh (i : Fin 21) := Fintype.linearIndependent_iff.mp hli _ hz i
  have hc (i) : c i = w.val i * (a ⬝ᵥ (d.U i *ᵥ v)) := by
    exact congrArg (fun x => w.val i * x) (d.toCoefficients.alpha_hyperplaneInput_apply v a i)
  constructor
  · intro h0
    have ht := hh k
    simp [hc,h0] at ht
  · intro i hi hik
    have ht := hh i
    rw [if_neg hik,sub_zero,hc] at ht
    exact (mul_eq_zero.mp ht).resolve_left hi

#print axioms top_test
#print axioms separate_read
end R21.Joint
