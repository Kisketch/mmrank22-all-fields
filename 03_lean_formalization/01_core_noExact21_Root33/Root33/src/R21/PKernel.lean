import R21.PUnit
import MMRank.ConductorSeparableFactor

set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

noncomputable abbrev second (d : Alg21 K) (η : ProfileCol K) :=
  conductor (d.toCoefficients.betaInto (coordinateHyperplane η))
      (d.toCoefficients.alphaOn (coordinateHyperplane η))

noncomputable def bundle (d : Alg21 K) (η : ProfileCol K) (z : second d η) :
    ProfileCol K →ₗ[K] Mat K where
  toFun := fun v i j => v ⬝ᵥ (d.hyperplaneSecondConductorFamily η z (Pi.single j 1) (Pi.single i 1))
  map_add' := by intros; ext; simp [add_dotProduct];rfl
  map_smul' := by intros; ext; simp [smul_dotProduct];rfl

theorem pencil_small (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hs : finrank K (second d η) = 1) : finrank K (pencil d η) ≤ 2 := by
  have hne : second d η ≠ ⊥ := by intro h;rw [h,finrank_bot] at hs;omega
  obtain ⟨w,hw,h0⟩ := (second d η).ne_bot_iff.mp hne
  let z : second d η := ⟨w,hw⟩
  let f := bundle d η z
  have hz : f η = 0 := by
    ext i j
    exact d.hyperplaneSecondConductorFamily_mem η z (Pi.single j 1) (Pi.single i 1)
  have hle : pencil d η ≤ f.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,q⟩,rfl⟩
    have hw' := eq_span_singleton_of_mem_of_finrank_eq_one hs hw h0
    have hm : v.val ∈ second d η := v.property
    rw [hw'] at hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have he : v = c • z := Subtype.ext hc.symm
    change (v : second d η) = c • z at he
    subst v
    refine ⟨c • Pi.single q 1,?_⟩
    rw [map_smul]
    ext i j
    simp [f,bundle,jointSymmetrizerBlocks]
    left
    change (Pi.single q (1 : K)) ⬝ᵥ _ = _
    rw [single_dotProduct,one_mul]
  have hk : Submodule.span K {η} ≤ f.ker := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact hz
  have hk' := Submodule.finrank_mono hk
  rw [finrank_span_singleton hn] at hk'
  have hh := f.finrank_range_add_finrank_ker
  have h3 : finrank K (ProfileCol K) = 3 := by simp [ProfileCol]
  rw [h3] at hh
  exact (Submodule.finrank_mono hle).trans (by omega)

theorem pencil_kernel (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (hs : finrank K (second d η) = 1)
    (v : ProfileCol K) (hv : ∀ A ∈ pencil d η, A *ᵥ v = 0) : v = 0 := by
  have hne : second d η ≠ ⊥ := by intro h;rw [h,finrank_bot] at hs;omega
  obtain ⟨w,hw,h0⟩ := (second d η).ne_bot_iff.mp hne
  let z : second d η := ⟨w,hw⟩
  have h1 := c.one_mem
  have hnz := c.restricted_nz
  rw [hf] at h1 hnz
  apply d.hyperplaneSecondConductorFamily_injective_input η hn h1 hnz z
    (fun h => h0 (congrArg Subtype.val h))
  rw [map_zero]
  apply LinearMap.ext
  intro w'
  rw [LinearMap.pi_apply_eq_sum_univ]
  rw [LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hx : d.hyperplaneSecondConductorFamily η z v (Pi.single i 1) = 0 := by
    ext j
    have hm : jointSymmetrizerBlocks (d.hyperplaneSecondConductorFamily η) (z,j) ∈ pencil d η :=
      Submodule.subset_span ⟨(z,j),rfl⟩
    have hh := congrFun (hv _ hm) i
    rw [jointSymmetrizerBlocks_mulVec_apply] at hh
    simpa only [Pi.basisFun_apply,LinearMap.zero_apply,Pi.zero_apply] using hh
  have hpi : (fun j => if i = j then (1 : K) else 0) = Pi.single i 1 := by
    ext j; simp [Pi.single_apply,eq_comm]
  rw [hpi,hx,smul_zero]

#print axioms pencil_small
#print axioms pencil_kernel
end R21.Pure
