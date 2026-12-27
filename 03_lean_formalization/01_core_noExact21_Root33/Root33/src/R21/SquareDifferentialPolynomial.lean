import R21.SquareDifferentialPointwise
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false


set_option autoImplicit false

open Matrix Polynomial
open scoped BigOperators

namespace SquareDifferentialPolynomial

variable {K A Q S I : Type*} [Field K] [Fintype A] [Fintype Q]
  [Fintype S] [Fintype I] [DecidableEq A] [DecidableEq Q] [Nonempty S]

set_option maxHeartbeats 2000000

/-- Higher terms of a polynomial coefficient do not affect the first jet. -/
theorem coefficient_of_general_polynomial (P : K[X]) (m n p r : K) :
    (P * (C m + C n * X) * (C p + C r * X)).coeff 1 =
      P.coeff 1 * m * p + P.coeff 0 * n * p + P.coeff 0 * m * r := by
  have h : P * (C m + C n * X) * (C p + C r * X) =
      C (m*p)*P + C (n*p)*P*X + C (m*r)*P*X + C (n*r)*P*X*X := by
    simp only [map_mul]
    ring
  rw [h]
  simp only [coeff_add, coeff_mul_X, coeff_C_mul, coeff_mul_X_zero]
  ring


/-- The first coefficient uses q + transpose(q), including in characteristic two. -/
theorem polarized_coeff
    (P : A → A → K[X]) (q : A → A → K) (m n : A → K)
    (constant : ∀ a b, (P a b).coeff 0 = q a b)
    (identity : ∑ a, ∑ b, P a b * (C (m a) + C (n a) * X) *
      (C (m b) + C (n b) * X) = 0) :
    ∑ a, ∑ b, ((P a b).coeff 1 * m a * m b + (q a b + q b a) * m a * n b) = 0 := by
  have hp := congrArg (fun f : K[X] => f.coeff 1) identity
  simp only [finsetSum_coeff, coeff_zero, coefficient_of_general_polynomial,
    constant, Finset.sum_add_distrib] at hp
  have hswap : (∑ a, ∑ b, q a b * n a * m b) =
      ∑ a, ∑ b, q b a * m a * n b := by
    calc
      _ = ∑ b, ∑ a, q a b * n a * m b := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
  rw [hswap] at hp
  simpa only [Finset.sum_add_distrib, add_mul, add_assoc, add_comm, add_left_comm] using hp

/-- A triangular quadratic with zero polarization that vanishes on a spanning
    support is identically zero. No restriction on the characteristic. -/
theorem triangular_kernel_zero_of_polarization
    (q : Fin 3 → Fin 3 → K) (m : I → Fin 3 → K) (z : I → K)
    (upper : ∀ a b, b < a → q a b = 0)
    (pol : ∀ a b, q a b + q b a = 0)
    (constant : ∀ i, z i ≠ 0 → ∑ a, ∑ b, q a b * m i a * m i b = 0)
    (nz : ∀ v : Fin 3 → K, v ≠ 0 →
      ∃ i, z i ≠ 0 ∧ (∑ a, v a * m i a) ≠ 0) :
    ∀ a b, q a b = 0 := by
  classical
  have hoff : ∀ a b, a ≠ b → q a b = 0 := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simpa [upper b a hlt] using pol a b
    · exact upper a b hgt
  have hdiagconst : ∀ i, z i ≠ 0 → ∑ a, q a a * (m i a)^2 = 0 := by
    intro i hi
    have hrow (a : Fin 3) : ∑ b, q a b * m i a * m i b = q a a * (m i a)^2 := by
      calc
        _ = ∑ b : Fin 3, if b = a then q a a * (m i a)^2 else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases heq : b = a
          · subst b
            simp [pow_two, mul_assoc]
          · simp [heq, hoff a b (Ne.symm heq)]
        _ = _ := by simp
    simpa only [hrow] using constant i hi
  have hdiag : ∀ a, q a a = 0 := by
    -- Zero polarization makes the diagonal quadratic additive over every field.
    let T : Submodule K (Fin 3 → K) := {
      carrier := {w | ∑ a, q a a * (w a)^2 = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change (∑ a, q a a * (x a)^2) = 0 at hx
        change (∑ a, q a a * (y a)^2) = 0 at hy
        change (∑ a, q a a * (x a + y a)^2) = 0
        have hterm (a : Fin 3) :
            q a a * (x a + y a)^2 = q a a * (x a)^2 + q a a * (y a)^2 := by
          calc
            _ = q a a * (x a)^2 + q a a * (y a)^2 +
                (q a a + q a a) * (x a * y a) := by ring
            _ = _ := by rw [pol a a, zero_mul, add_zero]
        simp only [hterm, Finset.sum_add_distrib, hx, hy, add_zero]
      smul_mem' := by
        intro c x hx
        change (∑ a, q a a * (x a)^2) = 0 at hx
        change (∑ a, q a a * (c * x a)^2) = 0
        calc
          _ = c^2 * ∑ a, q a a * (x a)^2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
          _ = 0 := by rw [hx, mul_zero] }
    intro j
    have hmem : Pi.single j (1 : K) ∈ T := by
      by_contra hnot
      obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
      let v := (dotProductEquiv K (Fin 3)).symm φ
      have hv (w : Fin 3 → K) : v ⬝ᵥ w = φ w :=
        DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply φ) w
      have hv0 : v ≠ 0 := by
        intro heq
        apply hφ
        rw [← hv, heq, zero_dotProduct]
      obtain ⟨i, hi, hni⟩ := nz v hv0
      apply hni
      change v ⬝ᵥ m i = 0
      rw [hv]
      exact LinearMap.mem_ker.mp (hker (show m i ∈ T from hdiagconst i hi))
    change (∑ a, q a a * ((Pi.single j (1 : K) : Fin 3 → K) a)^2) = 0 at hmem
    simpa [Pi.single_apply, ite_pow, mul_ite] using hmem
  intro a b
  by_cases heq : a = b
  · subst b
    exact hdiag a
  · exact hoff a b heq

/-- A polynomial kernel on an actual conductor support is trivial for the
    six upper-triangular coefficients over a field. -/
theorem kernel_zero_from_polynomial_kernel
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (h : alg.NormalizedHyperplaneCore) (η : Q → K)
    (hη : η ≠ 0) (hF : h.F = MMRank.coordinateHyperplane η)
    (z : I → K)
    (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) (z_nonzero : z ≠ 0)
    (q : Fin 3 → Fin 3 → K) (P : Q → Fin 3 → Fin 3 → K[X])
    (upper : ∀ a b, b < a → q a b = 0)
    (constant : ∀ ξ a b, (P ξ a b).coeff 0 = q a b)
    (identity : ∀ ξ i, z i ≠ 0 →
      ∑ a, ∑ b, P ξ a b *
        (C (SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) i) +
          C (trace (alg.U i * Matrix.single ξ a (1 : K))) * X) *
        (C (SquareDifferentialFirstRead.firstRead alg η (Pi.single b 1) i) +
          C (trace (alg.U i * Matrix.single ξ b (1 : K))) * X) = 0) :
    ∀ a c, q a c = 0 := by
  let m := fun i a => SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) i
  have hpol : ∀ a b, q a b + q b a = 0 := by
    apply SquareDifferentialPointwise.kernel_zero_from_supportwise_first_order
      alg h η hη hF z hz z_nonzero (fun a b => q a b + q b a)
      (fun x a b => (P x.2 a b).coeff 1)
    intro x i hi
    exact polarized_coeff (P x.2) q (m i)
      (fun b => trace (alg.U i * Matrix.single x.2 b (1 : K)))
      (constant x.2) (identity x.2 i hi)
  have hbase : ∀ i, z i ≠ 0 → ∑ a, ∑ b, q a b * m i a * m i b = 0 := by
    obtain ⟨ξ, _⟩ : ∃ ξ, η ξ ≠ 0 := by
      by_contra! hh
      exact hη (funext hh)
    intro i hi
    have hc := congrArg (fun f : K[X] => f.eval 0) (identity ξ i hi)
    have heval (a b : Fin 3) : (P ξ a b).eval 0 = q a b := by
      rw [← coeff_zero_eq_eval_zero, constant]
    simpa only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_X, mul_zero,
      add_zero, eval_zero, heval, m] using hc
  have hnz := SquareDifferentialConcrete.support_nonzero_from_normalized alg h
    (SquareDifferentialFirstRead.firstRead alg η) m
    (fun v => by simpa only [hF] using SquareDifferentialFirstRead.firstRead_mem alg η v)
    (SquareDifferentialFirstRead.firstRead_basis_formula alg η)
    (SquareDifferentialFirstRead.firstRead_injective alg η hη)
    z (SquareDifferentialConductor.conductor_word_in_beta_range alg h z hz) z_nonzero
  exact triangular_kernel_zero_of_polarization q m z upper hpol hbase hnz

end SquareDifferentialPolynomial

#print axioms SquareDifferentialPolynomial.triangular_kernel_zero_of_polarization
#print axioms SquareDifferentialPolynomial.kernel_zero_from_polynomial_kernel
