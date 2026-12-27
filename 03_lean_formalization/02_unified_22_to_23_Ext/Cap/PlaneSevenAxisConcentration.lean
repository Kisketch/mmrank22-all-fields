import Cap.PlaneEightCommonAxis
import MMRank.CollinearSimplePairs

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def axisPair (alg : ExactAlgorithm K P Q S I) (G : Set I) (z : S → K) (i : I) :
    alg.toCoefficients.supportedTests G →ₗ[K] (Q → K) :=
  ((LinearMap.proj i).comp (alg.toCoefficients.gamma.domRestrict
    (alg.toCoefficients.supportedTests G))).smulRight (alg.V i *ᵥ z)

theorem axis_pair_budget (alg : ExactAlgorithm K P Q S I) (G : Set I) (z : S → K)
    (hz : ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0) :
    finrank K (Submodule.span K (alg.axisPair G z '' G)) +
      Fintype.card Q * finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤
      G.ncard := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let E := Submodule.span K (alg.toCoefficients.testPair G '' G)
  let readAxis : (T →ₗ[K] Matrix Q S K) →ₗ[K] (T →ₗ[K] (Q → K)) := {
    toFun := fun f ↦ {
      toFun := fun C ↦ f C *ᵥ z
      map_add' := fun C D ↦ by simp only [map_add, Matrix.add_mulVec]
      map_smul' := fun a C ↦ by simp only [map_smul, Matrix.smul_mulVec, RingHom.id_apply] }
    map_add' := fun f g ↦ by ext C q; change ((f C + g C) *ᵥ z) q = _; rw [Matrix.add_mulVec]; rfl
    map_smul' := fun a f ↦ by ext C q; change ((a • f C) *ᵥ z) q = _; rw [Matrix.smul_mulVec]; rfl }
  have hzero : (leftTestSlices (Q := Q) T).range ≤ readAxis.ker := by
    rintro _ ⟨A, rfl⟩
    ext C q
    change ((A * C.val) *ᵥ z) q = 0
    rw [← Matrix.mulVec_mulVec, hz C C.property, Matrix.mulVec_zero]
    rfl
  have hspan : Submodule.span K (alg.axisPair G z '' G) ≤ E.map readAxis := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨alg.toCoefficients.testPair G i, Submodule.subset_span ⟨i, hi, rfl⟩, ?_⟩
    ext C q
    simp [readAxis, axisPair, Coefficients.testPair, Matrix.smul_mulVec]
  have hbudget := finrank_map_add_le_of_le_ker readAxis E (leftTestSlices (Q := Q) T).range
    (alg.leftTestSlices_le_testPair_span G) hzero
  have hdim : finrank K E ≤ G.ncard := by
    have hspanCard : finrank K E ≤ (alg.toCoefficients.testPair G '' G).ncard := by
      simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
        (finrank_span_le_card (R := K) (alg.toCoefficients.testPair G '' G))
    exact hspanCard.trans Set.ncard_image_le
  rw [finrank_leftTestSlices] at hbudget
  exact (Nat.add_le_add_right (Submodule.finrank_mono hspan) _).trans (hbudget.trans hdim)

theorem seven_axis_pair_collinear (alg : ExactAlgorithm K P (Fin 3) (Fin 3) I)
    (G : Set I) (z : Fin 3 → K)
    (hcard : G.ncard = 7)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2)
    (hz : ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0)
    (i j : I) (hi : i ∈ G) (hj : j ∈ G)
    (hiz : alg.V i *ᵥ z ≠ 0) (hjz : alg.V j *ᵥ z ≠ 0)
    (C D : alg.toCoefficients.supportedTests G) :
    alg.toCoefficients.gamma C.val i * alg.toCoefficients.gamma D.val j =
      alg.toCoefficients.gamma D.val i * alg.toCoefficients.gamma C.val j := by
  classical
  let a : G → alg.toCoefficients.supportedTests G →ₗ[K] K := fun i ↦
    (LinearMap.proj i.val).comp (alg.toCoefficients.gamma.domRestrict _)
  let b : G → (Fin 3 → K) := fun i ↦ alg.V i.val *ᵥ z
  have hs : Set.range (fun i : G ↦ (a i).smulRight (b i)) = alg.axisPair G z '' G := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hd : finrank K (Submodule.span K (Set.range (fun i : G ↦ (a i).smulRight (b i)))) ≤ 1 := by
    rw [hs]
    have hb := alg.axis_pair_budget G z hz
    simp only [Fintype.card_fin, hcol, hcard] at hb
    omega
  exact MMRank.linearForms_collinear_of_smulRight_span_le_one a b hd ⟨i, hi⟩ ⟨j, hj⟩ hiz hjz C D

end MMRank.ExactAlgorithm
