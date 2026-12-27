import Cap.W64Thm595Close
import Cap.W64CrossAndH2

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section Wave64Closure

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- **Unconditional `≤ 8` Plane Capacity (`[Infinite K]`, zero leaf hypotheses)**:
    for any length-`21` exact decomposition of `⟨3, 3, 3⟩` over an infinite field `K`,
    every `2`-D physical column plane `F` supports at most `8` decomposition terms. -/
theorem plane_card_le_eight_unconditional [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 8 := by
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  have hle9 : G.ncard ≤ 9 :=
    plane_card_le_nine_of_exterior_budget alg hl F hF G (fun _ hi => hi)
  by_contra! hgt8
  change 9 ≤ G.ncard at hgt8
  have hG9 : G.ncard = 9 := by omega
  have hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3 :=
    alg.nine_plane_supportedTests_dim_eq_three hl F hF G (fun _ hi => hi) hG9
  rcases alg.nine_plane_supportedTestImage_dim_two_or_three F hF G (fun _ hi => hi) hT3 with hH2 | hH3
  · exact nine_plane_h2_excluded alg hl F hF G rfl hG9 hT3 hH2
  · exact alg.nine_plane_h3_three_line_decomposition_and_exclusion hl F hF G (fun _ hi => hi) hG9 hT3 hH3
      (nine_plane_h3_thm59_5_contradiction alg hl F hF hG9)
end Wave64Closure
end MMRank.ExactAlgorithm
