import R21.TAtom
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem full_relation (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hi : LinearIndependent K (d.toCoefficients.physicalContraction η)) :
    d.toCoefficients.alphaOn (coordinateHyperplane η) *
      d.toCoefficients.betaInto (coordinateHyperplane η) =
      coordinateOrthogonal d.toCoefficients.gamma.range := by
  let F := coordinateHyperplane η
  let P := d.toCoefficients.alphaOn F * d.toCoefficients.betaInto F
  let R := coordinateOrthogonal P
  let Q := d.toCoefficients.physicalContraction η
  let f := (Fintype.linearCombination K Q).domRestrict R
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro w hw
    apply Subtype.ext
    exact funext (Fintype.linearIndependent_iff.mp hi w.val hw)
  have hz (w : R) (z : ProfileCol K) (h : η ⬝ᵥ z = 0) (T : Mat K) :
      z ⬝ᵥ f w T = 0 := by
    let L := (dotProductBilin K K z).comp (f w)
    have hL : L = 0 := by
      apply Matrix.ext_linearMap
      intro i j
      apply LinearMap.ext_ring
      change z ⬝ᵥ f w (Matrix.single i j 1) = 0
      rw [Matrix.single_eq_single_vecMulVec_single]
      let x : ProfileCol K := Pi.single i 1
      let y : ProfileCol K := Pi.single j 1
      have hA : d.toCoefficients.alpha (vecMulVec η y) ∈ d.toCoefficients.alphaOn F :=
        ⟨_,(hyperplaneInput η y).property,rfl⟩
      have hB : d.toCoefficients.beta (vecMulVec x z) ∈ d.toCoefficients.betaInto F := by
        refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
        rintro _ ⟨u,rfl⟩
        rw [vecMulLinear_apply,vecMul_vecMulVec]
        exact F.smul_mem _ (show z ∈ F from h)
      have ht := w.property _ (Submodule.mul_mem_mul hA hB)
      change (d.toCoefficients.alpha (vecMulVec η y) * d.toCoefficients.beta (vecMulVec x z)) ⬝ᵥ w.val = 0 at ht
      change z ⬝ᵥ (∑ k, w.val k • Q k) (vecMulVec x y) = 0
      rw [LinearMap.sum_apply,dotProduct_sum]
      rw [← ht]
      apply Finset.sum_congr rfl
      intro k _
      rw [LinearMap.smul_apply,dotProduct_smul,smul_eq_mul,Pi.mul_apply,mul_comm (w.val k)]
      exact congrArg (fun c => c * w.val k) (d.toCoefficients.physicalContraction_rankOne η k x y z)
    exact DFunLike.congr_fun hL T
  have hmem (w : R) : (f w).range ≤ Submodule.span K {η} := by
    rintro _ ⟨T,rfl⟩
    by_contra hnot
    have hli : LinearIndependent K ![f w T,η] := by
      rw [linearIndependent_fin2]
      exact ⟨hn,fun a ha => hnot (Submodule.mem_span_singleton.mpr ⟨a,ha⟩)⟩
    obtain ⟨z,_,hz1,hz0,_,_⟩ := two_independent_dual_rows _ _ hli
    exact one_ne_zero (hz1.symm.trans (hz w z (by rw [dotProduct_comm];exact hz0) T))
  have hb := MMRank.finrank_le_annihilator_capacity (K := K) (V := Mat K)
    (W := ProfileCol K) (Z := ↥R) ⊥ (Submodule.span K {η}) f hf hmem (fun _ => bot_le)
  have h9 : finrank K (Mat K) = 9 := by simp [Mat,Module.finrank_matrix]
  rw [finrank_bot,h9,finrank_span_singleton hn,Nat.sub_zero,mul_one] at hb
  unfold R at hb
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at hb
  have hle : P ≤ coordinateOrthogonal d.toCoefficients.gamma.range := d.restricted_product_le_orthogonal F
  have hd : finrank K (coordinateOrthogonal d.toCoefficients.gamma.range) = 12 := by
    rw [finrank_coordinateOrthogonal,d.finrank_range_gamma,Fintype.card_fin,Fintype.card_fin]
  have hh := Submodule.finrank_mono hle
  have ht : finrank K P = finrank K (coordinateOrthogonal d.toCoefficients.gamma.range) := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle ht

#print axioms full_relation
end R21.Joint
