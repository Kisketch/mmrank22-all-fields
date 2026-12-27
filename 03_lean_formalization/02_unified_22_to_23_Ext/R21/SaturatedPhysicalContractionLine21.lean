import MMRank.PhysicalConductorBounds
import MMRank.RestrictedSupport
import MMRank.RankOneMatrixSpaces
import MMRank.GenericHyperplane
import MMRank.ConductorOrthogonality
import MMRank.NormalizedHyperplane
import R21.SaturationSmallEvaluations
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

private abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev Vec (K : Type*) := Fin 3 → K

/-- The matrix trace complement uses the bilinear trace, with no conjugation. -/
def traceComplement (E : Submodule K (Mat K)) : Submodule K (Mat K) :=
  (E.map matrixTracePairing).dualCoannihilator

theorem mem_traceComplement (E : Submodule K (Mat K)) (T : Mat K) :
    T ∈ traceComplement E ↔ ∀ C ∈ E, trace (T * C) = 0 := by
  rw [traceComplement, Submodule.mem_dualCoannihilator]
  constructor
  · intro h C hC
    exact h (matrixTracePairing C) (Submodule.mem_map_of_mem hC)
  · intro h f hf
    obtain ⟨C, hC, rfl⟩ := Submodule.mem_map.mp hf
    exact h C hC

set_option maxHeartbeats 800000 in
/-- A saturated length-21 algorithm has scalar sandwich outputs on the
orthogonal complement of its actual six-dimensional conductor image. -/
theorem physical_contraction_mem_observation_line_at_saturation
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (hE : finrank K (conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 6) :
    ∀ T ∈ traceComplement (conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))), ∀ i,
      alg.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η} := by
  classical
  let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
  let L := traceComplement E
  let H : Submodule K (Vec K) := Submodule.span K {η}
  let constrain : (Mat K →ₗ[K] Vec K) →ₗ[K] (L →ₗ[K] (Vec K ⧸ H)) :=
    { toFun := fun f ↦ H.mkQ.comp (f.comp L.subtype)
      map_add' := by intro f g; ext x; simp
      map_smul' := by intro t f; ext x; simp }
  let W := alg.toCoefficients.physicalContractionSpan η Set.univ
  let W' : Submodule K (Mat K →ₗ[K] Vec K) := W ⊓ constrain.ker
  have hline (C : Mat K) : separableMap matrixTracePairing η C ∈ W' := by
    refine ⟨alg.trace_separable_mem_physicalContractionSpan η C, ?_⟩
    apply LinearMap.mem_ker.mpr
    ext x
    change H.mkQ (separableMap matrixTracePairing η C x.val) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton.mpr ⟨trace (x.val * C), rfl⟩
  have hs (C : Mat K) (hC : C ∈ E) (v : Vec K) :
      separableMap matrixTracePairing v C ∈ W' := by
    refine ⟨alg.conductorPhysicalSpace_separable_mem η hη Set.univ
      (by intros; trivial) C hC v, ?_⟩
    apply LinearMap.mem_ker.mpr
    ext x
    change H.mkQ (separableMap matrixTracePairing v C x.val) = 0
    have hzero := (mem_traceComplement E x.val).mp x.property C hC
    have hz : separableMap matrixTracePairing v C x.val = 0 := by
      funext q
      rw [separableMap_apply, matrixTracePairing_apply, hzero, zero_mul]
      rfl
    rw [hz, map_zero]
  change finrank K E = 6 at hE
  have hLower : 21 ≤ finrank K W' := by
    have hb := finrank_le_of_separable_maps_and_line
      (K := K) (U := Mat K) (V := Mat K) (Q := Fin 3) matrixTracePairing
      matrixTracePairing_injective E W' η hη hline hs
    simpa only [Module.finrank_matrix, finrank_self, Fintype.card_fin, Nat.mul_one, hE]
      using hb
  have hUpper : finrank K W ≤ 21 := by
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, hl] using
      alg.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  have hW : W ≤ constrain.ker := by
    have hle : W' ≤ W := inf_le_left
    have hker : W' ≤ constrain.ker := inf_le_right
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      (Nat.le_antisymm (Submodule.finrank_mono hle) (hUpper.trans hLower))
    rwa [heq] at hker
  intro T hT i
  have hf : alg.toCoefficients.physicalContraction η i ∈ W :=
    Submodule.subset_span ⟨⟨i, Set.mem_univ i⟩, rfl⟩
  have hh := DFunLike.congr_fun (LinearMap.mem_ker.mp (hW hf)) ⟨T, hT⟩
  change H.mkQ (alg.toCoefficients.physicalContraction η i T) = 0 at hh
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh

/-- Any test space on which the actual sandwich values are scalar contains
no nonzero rank-one matrix under the full nonzero-product hypothesis. -/
theorem rank_le_one_eq_zero_of_scalar_contractions
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.beta.range, a * b = 0 → a = 0 ∨ b = 0)
    (T : Mat K) (hRank : T.rank ≤ 1)
    (hTest : ∀ i, alg.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η}) :
    T = 0 := by
  classical
  obtain ⟨w, u, rfl⟩ := exists_vecMulVec_of_rank_le_one T hRank
  by_contra hT
  have hw : w ≠ 0 := fun h ↦ hT (by simp [h])
  have hu : u ≠ 0 := fun h ↦ hT (by simp [h])
  have hFdim := finrank_coordinateHyperplane_add_one η hη
  have hFne : coordinateHyperplane η ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot, Fintype.card_fin] at hFdim
    omega
  obtain ⟨f, hf, hf0⟩ := (coordinateHyperplane η).ne_bot_iff.mp hFne
  change η ⬝ᵥ f = 0 at hf
  have hα : alg.toCoefficients.alpha (vecMulVec η u) ∈
      alg.toCoefficients.alphaOn (coordinateHyperplane η) :=
    Submodule.mem_map_of_mem (hyperplaneInput (P := Fin 3) η u).property
  have hβ : alg.toCoefficients.beta (vecMulVec w f) ∈ alg.toCoefficients.beta.range :=
    ⟨vecMulVec w f, rfl⟩
  have hprod : alg.toCoefficients.alpha (vecMulVec η u) *
      alg.toCoefficients.beta (vecMulVec w f) = 0 := by
    funext i
    have h := alg.toCoefficients.physicalContraction_rankOne η i w u f
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hTest i)
    rw [← hc, dotProduct_smul, dotProduct_comm f, hf, smul_zero] at h
    exact h.symm
  rcases hnz _ hα _ hβ hprod with ha | hb
  · apply (vecMulVec_ne_zero hη hu)
    exact alg.alpha_injective (by simpa only [map_zero] using ha)
  · apply (vecMulVec_ne_zero hw hf0)
    exact alg.beta_injective (by simpa only [map_zero] using hb)

set_option maxHeartbeats 800000 in
/-- Saturation is impossible for an exact length-21 algorithm at a column
with the stated generic evaluation conditions. Each actual second factor
has a two-dimensional evaluation image on the hyperplane, or its image is
disjoint from the observation line. -/
theorem saturated_conductor_finrank_le_five_at_column
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.beta.range, a * b = 0 → a = 0 ∨ b = 0)
    (hGeneric : ∀ i, 2 ≤ finrank K
      ((alg.V i).vecMulLinear.domRestrict (coordinateHyperplane η)).range ∨
      Disjoint ((alg.V i).mulVecLin.range) (Submodule.span K {η})) :
    finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
      conductor alg.toCoefficients.gamma.range
        (alg.toCoefficients.alphaOn (coordinateHyperplane η))) ≤ 5 := by
  classical
  let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
  let L := traceComplement E
  let L' := L.map Matrix.toLin'.toLinearMap
  let H : Submodule K (Vec K) := Submodule.span K {η}
  let F := coordinateHyperplane η
  let B (i : I) := ((alg.V i).vecMulLinear.domRestrict F).range
  let v (i : I) : Vec K := if 2 ≤ finrank K (B i) then alg.U i *ᵥ η else 0
  by_contra! hlarge
  have hbound := alg.saturated_physical_length_bound η hη
  have hdim := finrank_conductorPhysicalSpace _ alg.gamma_injective
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))
  change finrank K E = _ at hdim
  simp only [Fintype.card_fin, hl] at hbound
  have hE : finrank K E = 6 := by omega
  have hScalar (T : Mat K) (hT : T ∈ L) (i : I) :
      alg.toCoefficients.physicalContraction η i T ∈ H :=
    alg.physical_contraction_mem_observation_line_at_saturation η hη hl hE T hT i
  have hdL : finrank K L = 3 := by
    have hdu := Subspace.finrank_add_finrank_dualCoannihilator_eq (E.map matrixTracePairing)
    rw [← (Submodule.equivMapOfInjective matrixTracePairing matrixTracePairing_injective E).finrank_eq]
      at hdu
    change finrank K E + finrank K L = finrank K (Mat K) at hdu
    simp only [Module.finrank_matrix, finrank_self, Fintype.card_fin, Nat.mul_one] at hdu
    omega
  have hdL' : finrank K L' = 3 := (Matrix.toLin'.finrank_map_eq L).trans hdL
  have hNoRankOne (f : Vec K →ₗ[K] Vec K) (hf : f ∈ L')
      (hr : finrank K f.range ≤ 1) : f = 0 := by
    obtain ⟨T, ht, rfl⟩ := Submodule.mem_map.mp hf
    change finrank K (Matrix.toLin' T).range ≤ 1 at hr
    rw [Matrix.toLin'_apply',Matrix.finrank_range_mulVecLin] at hr
    have hz := alg.rank_le_one_eq_zero_of_scalar_contractions η hη hnz T hr (hScalar T ht)
    rw [hz, map_zero]
  have hSmall (i : I) : finrank K (SaturationSmallEvaluations.evaluate L' (v i)).range ≤ 1 := by
    by_cases hi : 2 ≤ finrank K (B i)
    · have hle : (SaturationSmallEvaluations.evaluate L' (v i)).range ≤
          coordinateOrthogonal (B i) := by
        rintro _ ⟨T', rfl⟩
        obtain ⟨T, ht, hT'⟩ := Submodule.mem_map.mp T'.property
        rintro _ ⟨f, rfl⟩
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hScalar T ht i)
        change f.val ᵥ* alg.V i ⬝ᵥ T'.val (v i) = 0
        change Matrix.toLin' T = T'.val at hT'
        rw [← hT', show v i = alg.U i *ᵥ η from ite_eq_left hi, Matrix.toLin'_apply,
          ← dotProduct_mulVec]
        change f.val ⬝ᵥ alg.toCoefficients.physicalContraction η i T = 0
        have hf := f.property
        change η ⬝ᵥ f.val = 0 at hf
        rw [← ha, dotProduct_smul, dotProduct_comm f.val, hf, smul_zero]
      have hd := Submodule.finrank_mono hle
      rw [finrank_coordinateOrthogonal, Fintype.card_fin] at hd
      omega
    · have hz : SaturationSmallEvaluations.evaluate L' (v i) = 0 := by
        apply LinearMap.ext
        intro f
        change f.val (v i) = 0
        rw [show v i = 0 from ite_eq_right hi, map_zero]
      rw [hz, LinearMap.range_zero, finrank_bot]
      omega
  have hVec : finrank K (Vec K) = 3 := by simp [Vec]
  obtain ⟨f, hf, hfn, hv⟩ := SaturationSmallEvaluations.nonzero_map_annihilating_small_evaluations
    L' hVec hdL' hNoRankOne v hSmall
  obtain ⟨T, ht, hT⟩ := Submodule.mem_map.mp hf
  have hZero (i : I) : alg.toCoefficients.physicalContraction η i T = 0 := by
    by_cases hi : 2 ≤ finrank K (B i)
    · have hz := hv i
      change Matrix.toLin' T = f at hT
      rw [← hT, show v i = alg.U i *ᵥ η from ite_eq_left hi, Matrix.toLin'_apply] at hz
      rw [Coefficients.physicalContraction_apply, hz, mulVec_zero]
    · have hDisjoint := (hGeneric i).resolve_left hi
      have hImage : alg.toCoefficients.physicalContraction η i T ∈ (alg.V i).mulVecLin.range :=
        ⟨T *ᵥ (alg.U i *ᵥ η), rfl⟩
      exact Submodule.disjoint_def.mp hDisjoint _ hImage (hScalar T ht i)
  obtain ⟨z, hz⟩ := exists_dotProduct_eq_one η hη
  have hrec := alg.physicalContraction_reconstruction η T z
  simp only [hZero, dotProduct_zero, zero_smul, Finset.sum_const_zero, hz, one_smul] at hrec
  apply hfn
  change Matrix.toLin' T = f at hT
  rw [← hT, ← hrec, map_zero]

/-- General columns can be chosen before rescaling to retain full
no-zero-products and enforce the non-saturation conclusion. -/
theorem exists_normalized_conductor_finrank_le_five [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (hn : alg.toCoefficients.NonzeroTerms) :
    ∃ u : I → Kˣ, ∃ h : NormalizedHyperplaneCore (alg.rescale u),
      let a := alg.rescale u
      let M := a.toCoefficients.alphaOn h.F
      finrank K (M * conductor a.toCoefficients.gamma.range M) ≤ 5 := by
  classical
  let R (i : I) := (alg.V i).vecMulLinear.ker
  obtain ⟨p, hp, hpGood⟩ := polynomial_open_hyperplane_constraints R
    (fun i : Fin 0 ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  obtain ⟨g, hg, hgGood⟩ := alg.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit ↦ p) (fun _ ↦ hp)
  obtain ⟨η, hηg⟩ := exists_eval_all_ne_zero (fun _ : Unit ↦ g) (fun _ ↦ hg)
  obtain ⟨hη, hcol, ha, hb, hnz, hηp⟩ := hgGood η (hηg ())
  obtain ⟨_, hFdim, hShrink, _⟩ := hpGood η (hηp ())
  let F := coordinateHyperplane η
  have hGeneric (i : I) : 2 ≤ finrank K ((alg.V i).vecMulLinear.domRestrict F).range ∨
      Disjoint ((alg.V i).mulVecLin.range) (Submodule.span K {η}) := by
    by_cases hSmall : finrank K (R i) ≤ 1
    · left
      have hdim := ((alg.V i).vecMulLinear.domRestrict F).finrank_range_add_finrank_ker
      rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq F,
        Submodule.map_comap_subtype] at hdim
      change finrank K ((alg.V i).vecMulLinear.domRestrict F).range +
        finrank K (F ⊓ R i : Submodule K (Vec K)) = finrank K F at hdim
      rw [show finrank K (F ⊓ R i : Submodule K (Vec K)) = finrank K (R i) - 1
        from hShrink i] at hdim
      change finrank K F + 1 = Fintype.card (Fin 3) at hFdim
      rw [Fintype.card_fin] at hFdim
      omega
    · right
      have hAvoid : η ∉ (alg.V i).mulVecLin.range := by
        rintro ⟨x, hx⟩
        have hle : R i ≤ F := by
          intro f hf
          change f ᵥ* alg.V i = 0 at hf
          change η ⬝ᵥ f = 0
          change alg.V i *ᵥ x = η at hx
          rw [dotProduct_comm η, ← hx, dotProduct_mulVec, hf, zero_dotProduct]
        have hh := hShrink i
        change finrank K (F ⊓ R i : Submodule K (Vec K)) = finrank K (R i) - 1 at hh
        rw [inf_eq_right.mpr hle] at hh
        have hpos : 0 < finrank K (R i) := lt_trans (by decide : 0 < 1) (Nat.lt_of_not_ge hSmall)
        exact (Nat.sub_lt hpos (by decide)).ne hh.symm
      apply Submodule.disjoint_def.mpr
      intro y hy hLine
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hLine
      by_cases hc : c = 0
      · rw [hc, zero_smul]
      · exfalso
        apply hAvoid
        simpa only [inv_smul_smul₀ hc] using (alg.V i).mulVecLin.range.smul_mem c⁻¹ hy
  obtain ⟨u, h, hF⟩ := alg.exists_rescale_normalized_hyperplane_of_supported
    hn η hη hcol ha hb hnz
  refine ⟨u, h, ?_⟩
  have hnz' := h.full_nz
  rw [hF] at hnz' ⊢
  exact (alg.rescale u).saturated_conductor_finrank_le_five_at_column η hη hl hnz' hGeneric

end MMRank.ExactAlgorithm

