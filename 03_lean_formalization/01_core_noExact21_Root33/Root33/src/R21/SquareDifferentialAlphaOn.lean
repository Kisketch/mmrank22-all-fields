import R21.SquareDifferentialRankBridge
set_option autoImplicit false


namespace SquareDifferentialAlphaOn

variable {K Q S I T : Type*} [Field K] [Fintype Q] [Fintype S] [Fintype I]
  [DecidableEq Q] [Nonempty S]

/-- A nonzero observation parametrizes all actual first coefficients on its
    coordinate hyperplane. -/
theorem firstRead_range_eq_alphaOn
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (η : Q → K) (hη : η ≠ 0) :
    (SquareDifferentialFirstRead.firstRead alg η).range =
      alg.toCoefficients.alphaOn (MMRank.coordinateHyperplane η) := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    exact SquareDifferentialFirstRead.firstRead_mem alg η v
  · intro w hw
    obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨v, hv⟩ := MMRank.hyperplaneInput_surjective (P := Fin 3) η hη ⟨A, hA⟩
    exact ⟨v, congrArg (fun a => alg.toCoefficients.alpha a.val) hv⟩

/-- Restriction of the actual first-read image is restriction of `alphaOn`.
    The selector can be the inclusion of the exact conductor support. -/
theorem actualRestrictedRead_range_eq_alphaOn_map
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (η : Q → K) (hη : η ≠ 0)
    (F : Submodule K (Q → K)) (hF : F = MMRank.coordinateHyperplane η) (label : T → I) :
    (SquareDifferentialRankBridge.actualRestrictedRead alg η label).range =
      (alg.toCoefficients.alphaOn F).map (SquareDifferentialRankBridge.labelRestrict label) := by
  rw [SquareDifferentialRankBridge.actualRestrictedRead, LinearMap.range_comp,
    firstRead_range_eq_alphaOn alg η hη, hF]

end SquareDifferentialAlphaOn
