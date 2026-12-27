
import R21.SquareDifferentialLength21
import MMRank.ConductorOrthogonality
import MMRank.ConductorSupportInjection
set_option autoImplicit false


set_option autoImplicit false

open MMRank Module
open scoped BigOperators

namespace D4W70NZSupportBound

variable {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

/-- Every nonzero word in the second conductor `Z` has support size at least 6
    under support-wise square fullness. -/
theorem card_conductorSupport_ge_six
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore)
    (square : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (z : I → K)
    (hz : z ∈ conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F))
    (hz_ne : z ≠ 0) :
    6 ≤ (SquareDifferentialGenericFull.conductorSupport z).card ∧ 6 ≤ Fintype.card I := by
  let J := SquareDifferentialGenericFull.conductorSupport z
  let rest := SquareDifferentialRankBridge.labelRestrict (Subtype.val : ↥J → I) (K := K)
  let M_J := (alg.toCoefficients.alphaOn h.F).map rest
  have hsq : finrank K (M_J * M_J) = 6 := square z hz hz_ne
  have hle : finrank K (M_J * M_J) ≤ Fintype.card ↥J := by
    have ht := Submodule.finrank_le (M_J * M_J)
    simpa only [Module.finrank_pi] using ht
  have hcard : Fintype.card ↥J = J.card := Fintype.card_coe J
  have hJ : 6 ≤ J.card := by omega
  have hsub : J.card ≤ Fintype.card I := Finset.card_le_univ J
  exact ⟨hJ, hJ.trans hsub⟩

/-- Orthogonality of `M^2` and `Z * N` for arbitrary rectangular formats `(Fin 3, Q, S, I)`. -/
theorem second_conductor_product_orthogonal_square_rect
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

/-- Main tight `NZ` support bound: whenever `1 ≤ dim Z` under support-wise
    square fullness, there exists a full-support word `z₀ ∈ Z` (with `|supp Z| = |supp z₀|`)
    such that `dim(N * Z) + 6 ≤ |supp z₀| ≤ |I|`.
    In particular at length 22, `dim(N * Z) ≤ 16`, and at length 21, `dim(N * Z) ≤ 15`. -/
theorem finrank_N_mul_Z_add_six_le_support_card 
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore)
    (square : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hz_pos : 1 ≤ finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F))) :
    let M := alg.toCoefficients.alphaOn h.F
    let B := alg.toCoefficients.betaInto h.F
    let N := alg.toCoefficients.gamma.range
    let Z := conductor B M
    ∃ z₀ ∈ Z, z₀ ≠ 0 ∧
      finrank K (N * Z) + 6 ≤ (SquareDifferentialGenericFull.conductorSupport z₀).card ∧
      finrank K (N * Z) + 6 ≤ Fintype.card I := by
  classical
  let M := alg.toCoefficients.alphaOn h.F
  let B := alg.toCoefficients.betaInto h.F
  let N := alg.toCoefficients.gamma.range
  let Z := conductor B M
  obtain ⟨z₀, hz₀, hfull⟩ := exists_mem_support_eq Z
  have hZne : Z ≠ ⊥ := by
    intro hbot
    change 1 ≤ finrank K Z at hz_pos
    rw [hbot, finrank_bot] at hz_pos
    omega
  have hz₀ne : z₀ ≠ 0 := by
    obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hzne
    intro hzero
    exact ((hfull i).mpr ⟨z, hz, hi⟩) (congrFun hzero i)
  let T := SquareDifferentialGenericFull.conductorSupport z₀
  let rest := SquareDifferentialRankBridge.labelRestrict (Subtype.val : ↥T → I) (K := K)
  have houtside_Z : ∀ z ∈ Z, ∀ i, i ∉ T → z i = 0 := by
    intro z hz i hi
    by_contra hzi
    exact hi ((SquareDifferentialGenericFull.mem_conductorSupport z₀ i).mpr ((hfull i).mpr ⟨z, hz, hzi⟩))
  have houtside_ZN : ∀ w ∈ Z * N, ∀ i, i ∉ T → w i = 0 := by
    let zeroOut : Submodule K (I → K) := {
      carrier := { w : I → K | ∀ i, i ∉ T → w i = 0 }
      add_mem' := fun {a b} hx hy i hi => show a i + b i = 0 from by
        rw [hx i hi, hy i hi, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {a} hx i hi => show c * a i = 0 from by
        rw [hx i hi, mul_zero]
    }
    have hle_zero : Z * N ≤ zeroOut := by
      apply Submodule.mul_le.mpr
      intro z hz n _ i hi
      change z i * n i = 0
      rw [houtside_Z z hz i hi, zero_mul]
    intro w hw i hi
    exact hle_zero hw i hi
  have hinj : Function.Injective (rest.domRestrict (Z * N)) := by
    intro u v huv
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrFun huv ⟨i, hi⟩
    · rw [houtside_ZN u.val u.property i hi, houtside_ZN v.val v.property i hi]
  have hZN_dim : finrank K ((Z * N).map rest) = finrank K (Z * N) := by
    have hr := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at hr
    exact hr
  have horth : M * M ≤ coordinateOrthogonal (Z * N) :=
    second_conductor_product_orthogonal_square_rect alg h.F
  have horthT : (M.map rest) * (M.map rest) ≤ coordinateOrthogonal ((Z * N).map rest) := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
    have hm2 : m₁ * m₂ ∈ M * M := Submodule.mul_mem_mul hm₁ hm₂
    apply Submodule.mem_orthogonalBilin.mpr
    intro y hy
    obtain ⟨zn, hzn, rfl⟩ := Submodule.mem_map.mp hy
    have hdot_eq : dotProduct (rest m₁ * rest m₂) (rest zn) = dotProduct (m₁ * m₂) zn := by
      unfold dotProduct rest SquareDifferentialRankBridge.labelRestrict
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
      calc
        ∑ x : ↥T, m₁ x.val * m₂ x.val * zn x.val
            = ∑ i ∈ T, m₁ i * m₂ i * zn i := Finset.sum_coe_sort T (fun i => m₁ i * m₂ i * zn i)
        _ = ∑ i : I, m₁ i * m₂ i * zn i := by
              apply Finset.sum_subset (Finset.subset_univ T)
              intro i _ hiT
              rw [houtside_ZN zn hzn i hiT, mul_zero]
    change (dotProductBilin K K) (rest zn) (rest m₁ * rest m₂) = 0
    change rest zn ⬝ᵥ (rest m₁ * rest m₂) = 0
    rw [dotProduct_comm, hdot_eq, dotProduct_comm]
    exact (Submodule.mem_orthogonalBilin.mp (horth hm2) zn hzn)
  have hsub_fin := Submodule.finrank_mono horthT
  rw [finrank_coordinateOrthogonal, Fintype.card_coe, hZN_dim] at hsub_fin
  have hZN_le_T : finrank K (Z * N) ≤ T.card := by
    rw [← hZN_dim]
    have ht := Submodule.finrank_le ((Z * N).map rest)
    simpa only [Module.finrank_pi, Fintype.card_coe] using ht
  have hsq : finrank K (M.map rest * M.map rest) = 6 := square z₀ hz₀ hz₀ne
  have hcomm : N * Z = Z * N := mul_comm N Z
  have hTuniv : T.card ≤ Fintype.card I := Finset.card_le_univ T
  refine ⟨z₀, hz₀, hz₀ne, ?_, ?_⟩
  · change finrank K (N * Z) + 6 ≤ T.card
    rw [hcomm]
    omega
  · change finrank K (N * Z) + 6 ≤ Fintype.card I
    rw [hcomm]
    omega

/-- Specialization to length 22: if `1 ≤ dim Z` and square-fullness holds, then `dim(N * Z) ≤ 16`. -/
theorem finrank_NZ_le_sixteen_of_length_22 
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore)
    (square : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hl : Fintype.card I ≤ 22)
    (hz_pos : 1 ≤ finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F))) :
    finrank K (alg.toCoefficients.gamma.range *
      conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F)) ≤ 16 := by
  obtain ⟨_, _, _, _, hI⟩ := finrank_N_mul_Z_add_six_le_support_card alg h square hz_pos
  omega

/-- Specialization to length 21: if `1 ≤ dim Z` and square-fullness holds, then `dim(N * Z) ≤ 15`. -/
theorem finrank_NZ_le_fifteen_of_length_21 
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore)
    (square : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hl : Fintype.card I ≤ 21)
    (hz_pos : 1 ≤ finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F))) :
    finrank K (alg.toCoefficients.gamma.range *
      conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F)) ≤ 15 := by
  obtain ⟨_, _, _, _, hI⟩ := finrank_N_mul_Z_add_six_le_support_card alg h square hz_pos
  omega

end D4W70NZSupportBound
