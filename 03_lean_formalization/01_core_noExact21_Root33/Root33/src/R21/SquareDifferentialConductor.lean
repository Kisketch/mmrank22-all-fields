import R21.SquareDifferentialConcrete
import MMRank.Conductor
set_option autoImplicit false


open scoped BigOperators

namespace SquareDifferentialConductor

variable {K A Q S I : Type*} [Field K] [Fintype A] [Fintype Q]
  [Fintype S] [Fintype I] [DecidableEq A] [DecidableEq Q]

/-- Normalization places each second-conductor word in the actual beta range. -/
theorem conductor_word_in_beta_range
    (alg : MMRank.ExactAlgorithm K A Q S I) (h : alg.NormalizedHyperplaneCore)
    (z : I → K)
    (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) :
    z ∈ alg.toCoefficients.beta.range := by
  have hb : z ∈ alg.toCoefficients.betaInto h.F :=
    MMRank.conductor_le_of_one_mem _ _ h.one_mem hz
  obtain ⟨B, _, hB⟩ := Submodule.mem_map.mp hb
  exact ⟨B, hB⟩

/-- Every basis read times an actual conductor word has a physical second
    input representative in the restricted input space. -/
theorem conductor_basis_representatives
    (alg : MMRank.ExactAlgorithm K A Q S I) (h : alg.NormalizedHyperplaneCore)
    (mL : (A → K) →ₗ[K] (I → K)) (m : I → A → K)
    (m_mem : ∀ v, mL v ∈ alg.toCoefficients.alphaOn h.F)
    (m_formula : ∀ v i, mL v i = ∑ a, v a * m i a)
    (z : I → K)
    (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) :
    ∃ repr : A → Matrix S Q K, ∀ a,
      repr a ∈ MMRank.matricesInto h.F ∧
      ∀ i, Matrix.trace (alg.V i * repr a) = z i * m i a := by
  classical
  have hrepr : ∀ a, ∃ B : Matrix S Q K,
      B ∈ MMRank.matricesInto h.F ∧
      ∀ i, Matrix.trace (alg.V i * B) = z i * m i a := by
    intro a
    have hm : (fun i => m i a) ∈ alg.toCoefficients.alphaOn h.F := by
      have ht := m_mem (Pi.single a (1 : K))
      have heq : mL (Pi.single a (1 : K)) = fun i => m i a := by
        funext i
        rw [m_formula]
        simp [Pi.single_apply]
      rwa [heq] at ht
    have hp := (MMRank.mem_conductor.mp hz) (fun i => m i a) hm
    obtain ⟨B, hB, hword⟩ := Submodule.mem_map.mp hp
    refine ⟨B, hB, ?_⟩
    intro i
    have hi := congrFun hword i
    change alg.toCoefficients.beta B i = z i * m i a
    simpa only [Pi.mul_apply, mul_comm] using hi
  choose repr hrepr using hrepr
  exact ⟨repr, hrepr⟩

/-- A restricted second input annihilates its defining observation column. -/
theorem restricted_representative_kills_observation
    (η : Q → K) (B : Matrix S Q K)
    (hB : B ∈ MMRank.matricesInto (MMRank.coordinateHyperplane η)) :
    B.mulVec η = 0 := by
  obtain ⟨rows, rfl⟩ := hB
  funext s
  have hr := (rows s).property
  change η ⬝ᵥ (rows s).val = 0 at hr
  change (∑ i, (rows s).val i * η i) = 0
  simpa [dotProduct, mul_comm] using hr

/-- The actual normalized conductor supplies the representatives and their
    observation annihilation before the coefficient elimination is applied. -/
theorem kernel_zero_from_actual_conductor
    (alg : MMRank.ExactAlgorithm K A Q S I)
    (h : alg.NormalizedHyperplaneCore) (η : Q → K)
    (hF : h.F = MMRank.coordinateHyperplane η)
    (mL : (A → K) →ₗ[K] (I → K)) (m : I → A → K) (z : I → K)
    (q : A → A → K) (dq : S × Q → A → A → K)

    (m_mem : ∀ v, mL v ∈ alg.toCoefficients.alphaOn h.F)
    (m_formula : ∀ v i, mL v i = ∑ a, v a * m i a)
    (m_injective : Function.Injective mL)
    (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) (z_nonzero : z ≠ 0)
    (alpha_obs : ∀ i b,
      Matrix.trace (alg.U i * (Matrix.of fun j k => if k = b then η j else 0)) = m i b)
    (differentiated : ∀ (x : S × Q) c,
      ∑ i, ∑ a, ∑ b,
        (dq x a b * (z i * alg.W i x.1 c * m i a * m i b) +
         q a b * (z i * alg.W i x.1 c * m i a *
          Matrix.trace (alg.U i * Matrix.single x.2 b (1 : K)))) = 0) :
    ∀ a c, q a c = 0 := by
  obtain ⟨repr, hrepr⟩ := conductor_basis_representatives alg h mL m m_mem m_formula z hz
  apply SquareDifferentialConcrete.kernel_zero_from_standard_observation alg h η repr
    mL m z q dq m_mem m_formula m_injective
    (conductor_word_in_beta_range alg h z hz) z_nonzero alpha_obs
  · intro i a
    exact (hrepr a).2 i
  · intro a
    apply restricted_representative_kills_observation η
    simpa only [hF] using (hrepr a).1
  · exact differentiated

end SquareDifferentialConductor
