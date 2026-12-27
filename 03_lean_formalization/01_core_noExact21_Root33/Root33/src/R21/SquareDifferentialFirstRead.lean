import R21.SquareDifferentialConductor
set_option autoImplicit false


open Matrix
open scoped BigOperators

namespace SquareDifferentialFirstRead

variable {K A Q S I : Type*} [Field K] [Fintype A] [Fintype Q]
  [Fintype S] [Fintype I] [DecidableEq A] [DecidableEq Q] [Nonempty S]

/-- Actual first-input coefficient reads from a standard observation column. -/
noncomputable def firstRead (alg : MMRank.ExactAlgorithm K A Q S I) (η : Q → K) :
    (A → K) →ₗ[K] (I → K) :=
  alg.toCoefficients.alpha.comp
    ((Submodule.subtype (MMRank.matricesKilling (P := A) (MMRank.coordinateHyperplane η))).comp
      (MMRank.hyperplaneInput η))

theorem firstRead_mem (alg : MMRank.ExactAlgorithm K A Q S I)
    (η : Q → K) (v : A → K) :
    firstRead alg η v ∈ alg.toCoefficients.alphaOn (MMRank.coordinateHyperplane η) := by
  exact ⟨(MMRank.hyperplaneInput η v).val, (MMRank.hyperplaneInput η v).property, rfl⟩

theorem firstRead_injective (alg : MMRank.ExactAlgorithm K A Q S I)
    (η : Q → K) (hη : η ≠ 0) : Function.Injective (firstRead alg η) := by
  intro v w heq
  apply MMRank.hyperplaneInput_injective η hη
  apply Subtype.ext
  apply alg.alpha_injective
  exact heq

theorem firstRead_basis_formula (alg : MMRank.ExactAlgorithm K A Q S I)
    (η : Q → K) (v : A → K) (i : I) :
    firstRead alg η v i = ∑ a, v a * firstRead alg η (Pi.single a 1) i := by
  have hv : v = ∑ a, v a • (Pi.single a (1 : K)) := by
    ext a
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem firstRead_basis_trace (alg : MMRank.ExactAlgorithm K A Q S I)
    (η : Q → K) (i : I) (b : A) :
    firstRead alg η (Pi.single b 1) i =
      trace (alg.U i * (Matrix.of fun j k => if k = b then η j else 0)) := by
  change trace (alg.U i * (MMRank.hyperplaneInput η (Pi.single b 1)).val) = _
  rw [MMRank.hyperplaneInput_val]
  congr 1
  ext j k
  simp [Matrix.vecMulVec, Pi.single_apply, eq_comm]

/-- From an actual normalized conductor and its first-order coordinate
    identity, the mixed coefficient kernel vanishes. -/
theorem kernel_zero_from_first_order_identity
    (alg : MMRank.ExactAlgorithm K A Q S I)
    (h : alg.NormalizedHyperplaneCore) (η : Q → K)
    (hη : η ≠ 0) (hF : h.F = MMRank.coordinateHyperplane η)
    (z : I → K)
    (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) (z_nonzero : z ≠ 0)
    (q : A → A → K) (dq : S × Q → A → A → K)
    (differentiated : ∀ (x : S × Q) c,
      ∑ i, ∑ a, ∑ b,
        (dq x a b * (z i * alg.W i x.1 c *
          firstRead alg η (Pi.single a 1) i * firstRead alg η (Pi.single b 1) i) +
         q a b * (z i * alg.W i x.1 c * firstRead alg η (Pi.single a 1) i *
          trace (alg.U i * Matrix.single x.2 b (1 : K)))) = 0) :
    ∀ a c, q a c = 0 := by
  apply SquareDifferentialConductor.kernel_zero_from_actual_conductor alg h η hF
    (firstRead alg η) (fun i a => firstRead alg η (Pi.single a 1) i) z q dq 
  · intro v
    simpa only [hF] using firstRead_mem alg η v
  · exact firstRead_basis_formula alg η
  · exact firstRead_injective alg η hη
  · exact hz
  · exact z_nonzero
  · intro i b
    exact (firstRead_basis_trace alg η i b).symm
  · exact differentiated

end SquareDifferentialFirstRead
