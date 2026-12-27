import R21.EXUnit
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

theorem no_weight (d : Full K) (w : Word K) (hn : w ≠ 0)
    (h : ∀ A : Box K, Frame.readV d (w * d.toCoefficients.alpha A) = 0) : False := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change w i ≠ 0 at hi
  let r := (w i)⁻¹ • d.W i
  let e : Full K := {
    U := d.U
    V := d.V
    W := fun j => d.W j - w j • r
    exact_formula := by
      intro A B
      have hz : ∑ j, (w j * trace (d.U j * A)) * trace (d.V j * B) = 0 := by
        have ht := congrArg (fun X => trace (X * B)) (h A)
        simp only [Frame.readV,Fintype.linearCombination_apply,Pi.mul_apply,Matrix.sum_mul,
          Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Matrix.zero_mul,trace_zero] at ht
        exact ht
      rw [d.exact_formula]
      simp only [Coefficients.evaluate,smul_sub,Finset.sum_sub_distrib]
      symm
      apply sub_eq_self.mpr
      calc
        _ = ∑ j, (w j * trace (d.U j * A) * trace (d.V j * B)) • r := by
          apply Finset.sum_congr rfl
          intro j _
          rw [smul_smul]
          congr 1
          ring
        _ = 0 := by rw [← Finset.sum_smul,hz,zero_smul] }
  have nz := (e.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl i).2.2
  exact nz (show d.W i - w i • r = 0 by unfold r;rw [smul_smul,mul_inv_cancel₀ hi,one_smul,sub_self])

namespace Defect
variable (p : Defect d η)
theorem read_zero (m : Word K) (hm : m ∈ M d η) : Frame.readV d (p.k * m) = 0 := by
  obtain ⟨u,rfl⟩ := read_exists p.five.good.1 hm
  ext a b
  have hh := Frame.simple_read (d := d) (η := η) (Pi.single b 1) u p.k
  rw [show decode d η p.k = 0 from p.hk,LinearMap.zero_apply,Matrix.mulVec_single_one] at hh
  exact congrFun hh.symm a

theorem quadratic (A B C : Box K) (μ : Word K) (hμ : ∀ i ∈ p.highSet, μ i ≠ 0)
    (he : ∀ i ∈ p.highSet,
      μ i • d.U i = A + p.slice.param i • B + (p.slice.param i)^2 • C) : False := by
  let w : Word K := p.k * p.slice.x * μ
  have hn : w ≠ 0 := by
    obtain ⟨i,hi⟩ := p.high_nonempty
    have hx := p.slice.nz p.five.dimM p.five.one i (p.supp i hi)
    exact fun e => mul_ne_zero (mul_ne_zero hi hx) (hμ i hi) (congrFun e i)
  apply no_weight d w hn
  intro X
  let a := trace (A * X)
  let b := trace (B * X)
  let c := trace (C * X)
  have hxy : w * d.toCoefficients.alpha X =
      p.k * (a • p.slice.x + b • p.slice.y + c • p.slice.z) := by
    funext i
    change p.k i * p.slice.x i * μ i * trace (d.U i * X) =
      p.k i * (a * p.slice.x i + b * p.slice.y i + c * p.slice.z i)
    by_cases hi : i ∈ p.highSet
    · have h := congrArg (fun M => trace (M * X)) (he i hi)
      simp only [Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,smul_eq_mul] at h
      obtain ⟨_,hy,hz⟩ := p.slice.values i (p.supp i hi)
      rw [hy,hz,mul_assoc (p.k i * p.slice.x i),h]
      unfold a b c
      ring
    · have hz : p.k i = 0 := by simpa [highSet] using hi
      simp [hz]
  rw [hxy]
  exact p.read_zero _ ((M d η).add_mem ((M d η).add_mem ((M d η).smul_mem _ p.slice.hx)
    ((M d η).smul_mem _ p.slice.hy)) ((M d η).smul_mem _ p.slice.hz))
end Defect

theorem adj_expand (A B : Box K) (t : K) :
    (A + t • B).adjugate = A.adjugate +
      t • ((A+B).adjugate - A.adjugate - B.adjugate) + (t^2) • B.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> ring
end R21.W
