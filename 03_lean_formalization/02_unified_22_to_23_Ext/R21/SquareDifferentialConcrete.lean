import R21.SquareDifferentialComposed
import Mathlib.Tactic.Ring
import MMRank.NormalizedHyperplane
set_option autoImplicit false


open Matrix
open scoped BigOperators

namespace SquareDifferentialConcrete

set_option maxHeartbeats 2000000

variable {K A Q S I : Type*} [Field K] [Fintype A] [Fintype Q]
  [Fintype S] [Fintype I] [DecidableEq A] [DecidableEq Q]

/-- The coordinate-direction matrix has the expected actual product entry. -/
theorem coordinate_product (B : Matrix S Q K) (s : S) (j : Q) (b c : A) :
    (B * Matrix.single j b (1 : K)) s c = if b = c then B s j else 0 := by
  classical
  by_cases h : b = c
  · subst c
    simp [Matrix.mul_apply, Matrix.single_apply, eq_comm]
  · simp [Matrix.mul_apply, Matrix.single_apply, h]

/-- An observation rank-one matrix produces the corresponding output column. -/
theorem observation_product (B : Matrix S Q K) (η : Q → K) (s : S) (b c : A) :
    (B * (Matrix.of fun j k => if k = b then η j else 0)) s c =
      if b = c then (B.mulVec η) s else 0 := by
  classical
  by_cases h : b = c
  · subst c
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, h, Ne.symm h]

/-- The support nonzero-divisor condition forces injectivity of the actual
    finite family of matrix representatives. -/
theorem readout_injective_from_nonzero_divisors
    (repr : A → Matrix S Q K) (beta : Matrix S Q K →ₗ[K] (I → K))
    (z : I → K) (m : I → A → K)
    (read : ∀ i a, beta (repr a) i = z i * m i a)
    (nonzero_divisor : ∀ v : A → K, v ≠ 0 →
      ∃ i, z i ≠ 0 ∧ (∑ a, v a * m i a) ≠ 0) :
    Function.Injective (fun v : A → K =>
      fun x : S × Q => ∑ a, v a * repr a x.1 x.2) := by
  intro v w equal
  by_contra hne
  have hsub : v - w ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, hz, hm⟩ := nonzero_divisor (v - w) hsub
  have hmatrix : (∑ a, (v a - w a) • repr a) = 0 := by
    ext s j
    have h := congrFun equal (s,j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
      Matrix.zero_apply, sub_mul, Finset.sum_sub_distrib] 
    exact sub_eq_zero.mpr h
  have hbeta := congrFun (congrArg beta hmatrix) i
  simp only [map_sum, map_smul, LinearMap.map_zero, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, read] at hbeta
  apply hm
  apply (mul_eq_zero.mp ?_).resolve_left hz
  calc
    z i * (∑ a, (v-w) a * m i a) =
        ∑ a, (v a - w a) * (z i * m i a) := by
          simp only [Pi.sub_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = 0 := hbeta

/-- The concrete support condition follows from the normalized MMRank
    no-zero-divisors hypothesis, not from a second injectivity axiom. -/
theorem support_nonzero_from_normalized
    (alg : MMRank.ExactAlgorithm K A Q S I)
    (h : alg.NormalizedHyperplaneCore)
    (mL : (A → K) →ₗ[K] (I → K)) (m : I → A → K)
    (m_mem : ∀ v, mL v ∈ alg.toCoefficients.alphaOn h.F)
    (m_formula : ∀ v i, mL v i = ∑ a, v a * m i a)
    (m_injective : Function.Injective mL)
    (z : I → K) (z_mem : z ∈ alg.toCoefficients.beta.range) (z_nonzero : z ≠ 0) :
    ∀ v : A → K, v ≠ 0 → ∃ i, z i ≠ 0 ∧ (∑ a, v a * m i a) ≠ 0 := by
  intro v hv
  by_contra hn
  have hprod : mL v * z = 0 := by
    ext i
    simp only [Pi.mul_apply, Pi.zero_apply, m_formula]
    by_cases hz : z i = 0
    · simp [hz]
    · have hs : (∑ a, v a * m i a) = 0 := by
        by_contra hs
        exact hn ⟨i, hz, hs⟩
      simp [hs]
  rcases h.full_nz (mL v) (m_mem v) z z_mem hprod with hm | hz
  · apply hv
    apply m_injective
    simpa using hm
  · exact z_nonzero hz

/-- The conditional mixed-coefficient-kernel conclusion for actual exact
    multiplication with standard coordinate direction matrices. -/
theorem kernel_zero_from_normalized_coordinate_directions
    (alg : MMRank.ExactAlgorithm K A Q S I)
    (h : alg.NormalizedHyperplaneCore)
    (obs : A → Matrix Q A K) (repr : A → Matrix S Q K)
    (mL : (A → K) →ₗ[K] (I → K)) (m : I → A → K) (z : I → K)
    (q : A → A → K) (dq : S × Q → A → A → K)

    (m_mem : ∀ v, mL v ∈ alg.toCoefficients.alphaOn h.F)
    (m_formula : ∀ v i, mL v i = ∑ a, v a * m i a)
    (m_injective : Function.Injective mL)
    (z_mem : z ∈ alg.toCoefficients.beta.range) (z_nonzero : z ≠ 0)
    (alpha_obs : ∀ i b, trace (alg.U i * obs b) = m i b)
    (beta_repr : ∀ i a, trace (alg.V i * repr a) = z i * m i a)
    (killed : ∀ a b, repr a * obs b = 0)
    (differentiated : ∀ (x : S × Q) c,
      ∑ i, ∑ a, ∑ b,
        (dq x a b * (z i * alg.W i x.1 c * m i a * m i b) +
         q a b * (z i * alg.W i x.1 c * m i a *
          trace (alg.U i * Matrix.single x.2 b (1 : K)))) = 0) :
    ∀ a c, q a c = 0 := by
  let n : S × Q → I → A → K := fun x i b => trace (alg.U i * Matrix.single x.2 b (1 : K))
  let B : A → S × Q → K := fun a x => repr a x.1 x.2
  have hnz := support_nonzero_from_normalized alg h mL m m_mem m_formula m_injective z z_mem z_nonzero
  have hr : ∀ i a, alg.toCoefficients.beta (repr a) i = z i * m i a := by
    intro i a
    exact beta_repr i a
  have hinj := readout_injective_from_nonzero_divisors repr alg.toCoefficients.beta z m hr hnz
  apply SquareDifferentialComposed.kernel_zero_from_actual_algorithm alg obs
    (fun x b => Matrix.single x.2 b (1 : K)) repr (fun x => x.1) m n z q dq B
    alpha_obs (fun _ _ _ => rfl) beta_repr killed
  · intro x c a b
    exact coordinate_product (repr a) x.1 x.2 b c
  · exact hinj
  · exact differentiated

/-- The zero products now follow from annihilating the observation column. -/
theorem kernel_zero_from_standard_observation
    (alg : MMRank.ExactAlgorithm K A Q S I)
    (h : alg.NormalizedHyperplaneCore) (η : Q → K)
    (repr : A → Matrix S Q K)
    (mL : (A → K) →ₗ[K] (I → K)) (m : I → A → K) (z : I → K)
    (q : A → A → K) (dq : S × Q → A → A → K)

    (m_mem : ∀ v, mL v ∈ alg.toCoefficients.alphaOn h.F)
    (m_formula : ∀ v i, mL v i = ∑ a, v a * m i a)
    (m_injective : Function.Injective mL)
    (z_mem : z ∈ alg.toCoefficients.beta.range) (z_nonzero : z ≠ 0)
    (alpha_obs : ∀ i b,
      trace (alg.U i * (Matrix.of fun j k => if k = b then η j else 0)) = m i b)
    (beta_repr : ∀ i a, trace (alg.V i * repr a) = z i * m i a)
    (repr_kills : ∀ a, (repr a).mulVec η = 0)
    (differentiated : ∀ (x : S × Q) c,
      ∑ i, ∑ a, ∑ b,
        (dq x a b * (z i * alg.W i x.1 c * m i a * m i b) +
         q a b * (z i * alg.W i x.1 c * m i a *
          trace (alg.U i * Matrix.single x.2 b (1 : K)))) = 0) :
    ∀ a c, q a c = 0 := by
  apply kernel_zero_from_normalized_coordinate_directions alg h
    (fun b => Matrix.of fun j k => if k = b then η j else 0)
    repr mL m z q dq m_mem m_formula m_injective z_mem z_nonzero
    alpha_obs beta_repr
  · intro a b
    ext s c
    simp only [observation_product, repr_kills, Pi.zero_apply, ite_self, Matrix.zero_apply]
  · exact differentiated

end SquareDifferentialConcrete
