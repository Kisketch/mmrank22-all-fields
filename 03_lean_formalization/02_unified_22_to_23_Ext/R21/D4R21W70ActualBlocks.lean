import R21.D4R21W70BlockTranspose
import R21.D4R21W70AllCharR2
set_option autoImplicit false


set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm
private abbrev Vec (K : Type*) := Fin 3 → K
private abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K

/-- One output value of the actual second-conductor family in its target
    two-dimensional subspace. -/
noncomputable def w70BlockValue {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)))
    (a s : Vec K) : coordinateHyperplane η :=
  ⟨alg.hyperplaneSecondConductorFamily η z a s,
    alg.hyperplaneSecondConductorFamily_mem η z a s⟩

theorem w70BlockValue_add_input {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) (a b s : Vec K) :
    alg.w70BlockValue η z (a+b) s =
      alg.w70BlockValue η z a s + alg.w70BlockValue η z b s := by
  apply Subtype.ext
  simp [w70BlockValue, map_add]

theorem w70BlockValue_smul_input {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) (c : K) (a s : Vec K) :
    alg.w70BlockValue η z (c • a) s = c • alg.w70BlockValue η z a s := by
  apply Subtype.ext
  simp [w70BlockValue, map_smul]

/-- Actual block-linear map T_{αj}: P*→S in a basis of F and the selected
    real basis of Z. The output coordinates are read on the three physical
    coordinate rows of S. -/
noncomputable def w70ActualBlockLin {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (conductor
      (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))))
    (α j : Fin 2) : Vec K →ₗ[K] Vec K where
  toFun a s := f.repr (alg.w70BlockValue η (z j) a (Pi.single s 1)) α
  map_add' := by
    intro a b
    funext s
    rw [alg.w70BlockValue_add_input]
    simp
  map_smul' := by
    intro c a
    funext s
    rw [alg.w70BlockValue_smul_input]
    simp

noncomputable def w70ActualBlocks {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (conductor
      (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)))) :
    Fin 2 → Fin 2 → Mat K :=
  fun α j => LinearMap.toMatrix' (alg.w70ActualBlockLin η f z α j)

theorem w70ActualBlocks_mulVec {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (conductor
      (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))))
    (α j : Fin 2) (a : Vec K) :
    alg.w70ActualBlocks η f z α j *ᵥ a = alg.w70ActualBlockLin η f z α j a :=
  LinearMap.toMatrix'_mulVec _ _

/-- The no-zero-product law of the actual normalized decomposition is exactly
    the nonzero-family hypothesis of the abstract block-transpose theorem. -/
theorem w70ActualBlocks_nonzeroFamily {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a * b = 0 → a = 0 ∨ b = 0)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (conductor
      (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)))) :
    MMRank.W70.nonzeroFamily (alg.w70ActualBlocks η f z) := by
  classical
  intro a w hzero
  let z₀ := ∑ j, w j • z j
  have hcoord (s : Fin 3) :
      alg.w70BlockValue η z₀ a (Pi.single s 1) = 0 := by
    apply f.repr.injective
    ext α
    have hexpand : alg.w70BlockValue η z₀ a (Pi.single s 1) =
      ∑ j, w j • alg.w70BlockValue η (z j) a (Pi.single s 1) := by
      apply Subtype.ext
      simp [w70BlockValue,z₀,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    rw [hexpand,map_sum]
    have hh := congrFun (hzero α) s
    simp_rw [alg.w70ActualBlocks_mulVec] at hh
    simpa [w70ActualBlockLin, Finset.sum_apply, Finsupp.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hh
  have hfamily : alg.hyperplaneSecondConductorFamily η z₀ a = 0 := by
    apply LinearMap.ext
    intro s
    have hsum : ∑ j, s j • Pi.single j (1 : K) = s := by
      ext i
      simp [Pi.single_apply]
    have hsingle (j : Fin 3) : alg.hyperplaneSecondConductorFamily η z₀ a (Pi.single j 1) = 0 :=
      congrArg Subtype.val (hcoord j)
    rw [← hsum, map_sum]
    simp_rw [map_smul,hsingle,smul_zero]
    simp
  rcases alg.hyperplaneSecondConductorFamily_nz η hη h1 hnz z₀ a hfamily with hz | ha
  · right
    have hw := Fintype.linearIndependent_iff.mp z.linearIndependent w hz
    exact funext hw
  · exact Or.inl ha

end MMRank.ExactAlgorithm
