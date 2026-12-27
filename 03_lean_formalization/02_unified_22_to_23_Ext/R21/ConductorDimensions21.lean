import R21.ConductorBranchArithmetic
import MMRank.CriticalConductorDimensionsDirect
import R21.MMRank21Bridge
set_option autoImplicit false




open Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm

variable {K I : Type*} [Field K] [Fintype I]

/-- Cyclic exact reconstruction, including for a restricted second input. -/
theorem reconstruct_left_from_beta_gamma
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (B C : Matrix (Fin 3) (Fin 3) K) :
    C * B = ∑ i, (alg.toCoefficients.beta B i * alg.toCoefficients.gamma C i) • alg.U i :=
  alg.rotate.exact_formula B C

/-- Dimensions and conditional product growth for the actual second conductor. -/
theorem second_conductor_product_bounds_of_normalized_core
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : NormalizedHyperplaneCore alg) :
    let M := alg.toCoefficients.alphaOn h.F
    let B := alg.toCoefficients.betaInto h.F
    let Z := conductor B M
    finrank K B = 6 ∧
      (0 < finrank K Z → 3 + finrank K Z ≤ finrank K (M * Z) + 1) ∧
      finrank K (M * Z) ≤ 6 := by
  let M := alg.toCoefficients.alphaOn h.F
  let B := alg.toCoefficients.betaInto h.F
  let Z := conductor B M
  change finrank K B = 6 ∧
    (0 < finrank K Z → 3 + finrank K Z ≤ finrank K (M * Z) + 1) ∧
    finrank K (M * Z) ≤ 6
  have hF : finrank K h.F = 2 := by
    have hh := h.codim_one
    simp only [Fintype.card_fin] at hh
    omega
  have hM : finrank K M = 3 := by
    simpa only [Fintype.card_fin, hF] using alg.finrank_alphaOn h.F
  have hB : finrank K B = 6 := by
    simpa only [Fintype.card_fin, hF] using alg.finrank_betaInto h.F
  refine ⟨hB, ?_, ?_⟩
  · intro hz
    have hm0 : M ≠ ⊥ := by
      intro hh
      rw [hh, finrank_bot] at hM
      omega
    have hz0 : Z ≠ ⊥ := by
      intro hh
      rw [hh, finrank_bot] at hz
      omega
    have hzB : Z ≤ B := conductor_le_of_one_mem B M h.one_mem
    have hh := coordinate_product_growth_of_noZeroDivisors M Z hm0 hz0
      (fun a ha z hza ↦ h.restricted_nz a ha z (hzB hza))
    simpa only [hM] using hh
  · have hh := Submodule.finrank_mono (mul_conductor_le M B)
    simpa only [hB] using hh

/-- In the maximal second-conductor case, the restricted beta space is
exactly the coordinate product. This is the initial product-code input. -/
theorem second_conductor_product_eq_beta_of_finrank_four
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : NormalizedHyperplaneCore alg) :
    let M := alg.toCoefficients.alphaOn h.F
    let B := alg.toCoefficients.betaInto h.F
    let Z := conductor B M
    finrank K Z = 4 → M * Z = B := by
  intro M B Z hz
  obtain ⟨hB, hgrowth, hle⟩ := alg.second_conductor_product_bounds_of_normalized_core h
  have hz_pos : 0 < finrank K Z := by omega
  have hg := hgrowth hz_pos
  apply Submodule.eq_of_le_of_finrank_eq (mul_conductor_le M B)
  change finrank K (M * Z) = finrank K B
  change finrank K B = 6 at hB
  change 3 + finrank K Z ≤ finrank K (M * Z) + 1 at hg
  change finrank K (M * Z) ≤ 6 at hle
  omega

/-- Orthogonality of \(M^2\) and \(NZ\) with no assumption on the dimension of \(NZ\). -/
theorem second_conductor_product_orthogonal_square
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) :
    let M := alg.toCoefficients.alphaOn F
    let B := alg.toCoefficients.betaInto F
    let N := alg.toCoefficients.gamma.range
    let Z := conductor B M
    M * M ≤ coordinateOrthogonal (Z * N) := by
  intro M B N Z
  have hn : M * B ≤ coordinateOrthogonal N := alg.restricted_product_le_orthogonal F
  have hb : M * (M * Z) ≤ M * B := by
    apply Submodule.mul_le.mpr
    intro m hm w hw
    exact Submodule.mul_mem_mul hm (mul_conductor_le M B hw)
  apply (le_coordinateOrthogonal_mul_iff Z (M * M) N).mpr
  calc
    Z * (M * M) = M * (M * Z) := by rw [mul_comm Z (M * M), mul_assoc]
    _ ≤ M * B := hb
    _ ≤ coordinateOrthogonal N := hn

/-- The numerical conductor entry for an actual normalized length-21 algorithm. -/
theorem conductor_numbers_mem_of_normalized_core [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : NormalizedHyperplaneCore alg) (hl : Fintype.card I = 21) :
    let M := alg.toCoefficients.alphaOn h.F
    let D := conductor alg.toCoefficients.gamma.range M
    let Z := conductor (alg.toCoefficients.betaInto h.F) M
    MMRank21Bridge.ConductorTriple.mk
        (finrank K D) (finrank K (M * D)) (finrank K Z) ∈
      MMRank21Bridge.conductorBranches := by
  classical
  let M := alg.toCoefficients.alphaOn h.F
  let B := alg.toCoefficients.betaInto h.F
  let D := conductor alg.toCoefficients.gamma.range M
  let Z := conductor B M
  change MMRank21Bridge.ConductorTriple.mk
    (finrank K D) (finrank K (M * D)) (finrank K Z) ∈ MMRank21Bridge.conductorBranches
  have hF : finrank K h.F = 2 := by
    have hh := h.codim_one
    simp only [Fintype.card_fin] at hh
    omega
  have hF' : finrank K h.F = Fintype.card (Fin 3) - 1 := by
    simpa only [Fintype.card_fin] using hF
  have hsum : 33 ≤ finrank K D + finrank K Z + 2 * (21 - 6) := by
    have hh := alg.restricted_two_conductor_dimension_sum_bound h.F 1
      (by decide) hF' h.one_mem (by decide)
    simpa only [Fintype.card_fin, hl] using hh
  have hsat : 9 + 2 * finrank K (M * D) ≤ 21 := by
    have hh := alg.saturated_physical_length_bound_of_hyperplane h.F h.codim_one
    simpa only [Fintype.card_fin, hl] using hh
  have horder : finrank K D ≤ finrank K (M * D) :=
    (alg.restricted_conductor_saturated_dimensions h.F h.one_mem).1
  have hzero (hd : finrank K D = 0) : finrank K (M * D) = 0 := by
    have hbot : D = ⊥ := Submodule.finrank_eq_zero.mp hd
    have hle : M * D ≤ ⊥ := by
      rw [hbot]
      apply Submodule.mul_le.mpr
      intro u _ w hw
      have hw0 : w = 0 := by simpa only [Submodule.mem_bot] using hw
      simp [hw0]
    have hdim := Submodule.finrank_mono hle
    rw [finrank_bot] at hdim
    omega
  obtain ⟨_, hgrowth, hprod⟩ := alg.second_conductor_product_bounds_of_normalized_core h
  have hhigh (hz : 3 ≤ finrank K Z) : finrank K (M * D) ≤ 1 := by
    obtain ⟨η, hη, hEq, _⟩ := h.generic_column
    have hz' : 3 ≤ finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) := hz
    have hh := alg.saturated_finrank_le_one_of_secondConductor_ge_three
      rfl rfl rfl η hη (hEq ▸ h.one_mem) (hEq ▸ h.restricted_nz) (hEq ▸ hz')
    rwa [← hEq] at hh
  have hpoint (hd : finrank K D = 1) (he : finrank K (M * D) = 1) :
      finrank K Z ≤ 3 := by
    have hd0 : D ≠ ⊥ := by
      intro hh
      rw [hh, finrank_bot] at hd
      omega
    obtain ⟨w, hw, hw0⟩ := D.ne_bot_iff.mp hd0
    have hwm : w ∈ M * D := le_mul_of_one_mem M D h.one_mem hw
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one he hwm hw0
    have hp : IsPointWord M w := by
      refine ⟨hw0, ?_⟩
      intro m hm
      have hh := Submodule.mul_mem_mul hm hw
      rw [hspan, Submodule.mem_span_singleton] at hh
      obtain ⟨a, ha⟩ := hh
      exact ⟨a, ha.symm⟩
    exact alg.secondConductor_finrank_le_three_of_point_word_direct h.F rfl hF
      (by simp [Fintype.card_fin, hF]) h.one_mem h.restricted_nz ⟨w, hw⟩ hp
  exact MMRank21Bridge.normalized_conductor_numbers_mem _ _ _ _
    hsum hsat horder hzero hgrowth hprod hhigh hpoint


end MMRank.ExactAlgorithm
