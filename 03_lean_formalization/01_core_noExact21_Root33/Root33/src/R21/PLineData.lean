import R21.PDeltaOne
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K]

def LineData (d : Alg21 K) (η r : ProfileCol K) (w : Fin 21 → K) (J : (Mat K)ˣ) : Prop :=
  r ≠ 0 ∧ r ⬝ᵥ η = 0 ∧
    ∀ u : ProfileCol K, d.toCoefficients.beta (vecMulVec (J.val *ᵥ u) r) =
      d.toCoefficients.alpha (vecMulVec η u) * w

theorem from_line (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (hs : finrank K (second d η) = 1) (h : finrank K (pencil d η) = 1) :
    ∃ (r : ProfileCol K) (w : Fin 21 → K) (J : (Mat K)ˣ), LineData d η r w J := by
  have hne : pencil d η ≠ ⊥ := by intro hh;rw [hh,finrank_bot] at h;omega
  obtain ⟨T,hT,h0⟩ := (pencil d η).ne_bot_iff.mp hne
  have he := eq_span_singleton_of_mem_of_finrank_eq_one h hT h0
  have hu : IsUnit T := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective T.mulVecLin
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply pencil_kernel d η hn c hf hs v
    intro A ha
    rw [he] at ha
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp ha
    change T *ᵥ v = 0 at hv
    rw [smul_mulVec,hv,smul_zero]
  have hp (p) : ∃ k : K, jointSymmetrizerBlocks (d.hyperplaneSecondConductorFamily η) p = k • T := by
    have hm : jointSymmetrizerBlocks (d.hyperplaneSecondConductorFamily η) p ∈ pencil d η :=
      Submodule.subset_span ⟨p,rfl⟩
    rw [he] at hm
    exact (Submodule.mem_span_singleton.mp hm).imp (fun _ hh => hh.symm)
  have h1 := c.one_mem
  have hnz := c.restricted_nz
  rw [hf] at h1 hnz
  obtain ⟨f,hfi,hfac⟩ := exists_injective_linear_factor_of_proportional_matrix_blocks
    (d.hyperplaneSecondConductorFamily η) T h0 hp
    (d.hyperplaneSecondConductorFamily_nz η hn h1 hnz)
  have hfF (z) : f z ∈ coordinateHyperplane η := by
    obtain ⟨v,hv⟩ : ∃ v, T *ᵥ v ≠ 0 := by
      by_contra! heq
      apply h0
      ext i j
      simpa using congrFun (heq (Pi.single j 1)) i
    obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ hv
    have hh := d.hyperplaneSecondConductorFamily_mem η z v s
    rwa [hfac,hs,one_smul] at hh
  let g := f.codRestrict (coordinateHyperplane η) hfF
  have hne' : second d η ≠ ⊥ := by intro hh;rw [hh,finrank_bot] at hs;omega
  obtain ⟨w,hw,hw0⟩ := (second d η).ne_bot_iff.mp hne'
  let z : second d η := ⟨w,hw⟩
  refine ⟨f z,w,hu.unit,?_,?_,?_⟩
  · intro hz
    exact hw0 (congrArg Subtype.val (hfi (hz.trans (map_zero _).symm)))
  · rw [dotProduct_comm]
    exact hfF z
  intro u
  have hh := d.beta_secondConductorMatrix (coordinateHyperplane η) z (hyperplaneInput η u)
  rw [d.secondConductorMatrix_eq_outer_of_factor η T.mulVecLin g hfac z u] at hh
  rw [hu.unit_spec]
  exact hh

#print axioms from_line
end R21.Flat
