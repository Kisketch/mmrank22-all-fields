import R21.SaturatedPhysicalContractionLine21
import MMRank.LargeSaturationExclusion
import MMRank.MatrixSubspaceGeneric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import R21.ActualExternalEvaluation
import R21.ConductorDimensions21
import MMRank.PointWordPhysical
set_option autoImplicit false




open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm

private theorem w72_nullity (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Module.Finite k X] (f : X →ₗ[k] Y) :
    finrank k f.range + finrank k f.ker = finrank k X := f.finrank_range_add_finrank_ker

private abbrev W72Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev W72Vec (K : Type*) := Fin 3 → K

/-- The quotient of the physical sandwich on the trace complement. -/
noncomputable def w72Constrain {K : Type*} [Field K]
    (E : Submodule K (W72Mat K)) (η : W72Vec K) :
    (W72Mat K →ₗ[K] W72Vec K) →ₗ[K]
      (traceComplement E →ₗ[K] (W72Vec K ⧸ Submodule.span K {η})) where
  toFun f := (Submodule.span K {η}).mkQ.comp (f.comp (traceComplement E).subtype)
  map_add' := by intro f g; ext x; simp
  map_smul' := by intro t f; ext x; simp

set_option maxHeartbeats 800000 in
/-- The actual physical sandwich span pays for both E and its quotient defect. -/
theorem w72_quotient_defect_budget {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : W72Vec K) (hη : η ≠ 0) :
    let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
    let W := alg.toCoefficients.physicalContractionSpan η Set.univ
    9 + 2 * finrank K E + finrank K (W.map (w72Constrain E η)) ≤ Fintype.card I := by
  classical
  let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
  let H : Submodule K (W72Vec K) := Submodule.span K {η}
  let constrain := w72Constrain E η
  let W := alg.toCoefficients.physicalContractionSpan η Set.univ
  let W' : Submodule K (W72Mat K →ₗ[K] W72Vec K) := W ⊓ constrain.ker
  change 9 + 2 * finrank K E + finrank K (W.map constrain) ≤ Fintype.card I
  have hline (C : W72Mat K) : separableMap matrixTracePairing η C ∈ W' := by
    refine ⟨alg.trace_separable_mem_physicalContractionSpan η C, ?_⟩
    apply LinearMap.mem_ker.mpr
    ext x
    change H.mkQ (separableMap matrixTracePairing η C x.val) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton.mpr ⟨trace (x.val * C), rfl⟩
  have hs (C : W72Mat K) (hC : C ∈ E) (v : W72Vec K) :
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
  have hLower : 9 + 2 * finrank K E ≤ finrank K W' := by
    have hb := finrank_le_of_separable_maps_and_line
      (K := K) (U := W72Mat K) (V := W72Mat K) (Q := Fin 3) matrixTracePairing
      matrixTracePairing_injective E W' η hη hline hs
    simpa only [Module.finrank_matrix, finrank_self, Fintype.card_fin, Nat.mul_one] using hb
  have hUpper : finrank K W ≤ Fintype.card I := by
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
      alg.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  have hRange : (constrain.domRestrict W).range = W.map constrain := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact Submodule.mem_map.mpr ⟨w.val, w.property, rfl⟩
    · intro hx
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨⟨w, hw⟩, rfl⟩
  have hK : ((constrain.domRestrict W).ker.map W.subtype) = W' := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨w.property, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hw)⟩
    · intro hx
      exact Submodule.mem_map.mpr ⟨⟨x, hx.1⟩,
        LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx.2), rfl⟩
  have hKdim : finrank K (constrain.domRestrict W).ker = finrank K W' := by
    rw [← Submodule.finrank_map_subtype_eq W, hK]
  have hdim := w72_nullity K W _ (constrain.domRestrict W)
  rw [hRange, hKdim] at hdim
  change finrank K (W.map constrain) + finrank K W' = finrank K W at hdim
  calc
    9 + 2 * finrank K E + finrank K (W.map constrain)
      ≤ finrank K W' + finrank K (W.map constrain) := Nat.add_le_add_right hLower _
    _ = finrank K W := (Nat.add_comm _ _).trans hdim
    _ ≤ Fintype.card I := hUpper

set_option maxHeartbeats 800000 in
/-- Five joint symmetrizers and any nonzero second conductor force
    the two factors, with the second factor injective, not necessarily onto. -/
theorem w72_factor_of_large_saturation {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : W72Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a * b = 0 → a = 0 ∨ b = 0)
    (hE : 5 ≤ finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
      conductor alg.toCoefficients.gamma.range
        (alg.toCoefficients.alphaOn (coordinateHyperplane η))))
    (hZ : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)) ≠ ⊥) :
    ∃ L : W72Vec K ≃ₗ[K] W72Vec K,
      ∃ f : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
        (alg.toCoefficients.alphaOn (coordinateHyperplane η)) →ₗ[K] coordinateHyperplane η,
        Function.Injective f ∧ ∀ z u s,
          alg.hyperplaneSecondConductorFamily η z u s = (s ⬝ᵥ L u) • (f z).val := by
  classical
  let : Nontrivial (conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))) := Submodule.nontrivial_iff_ne_bot.mpr hZ
  have hF : finrank K (coordinateHyperplane η) < 3 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    simp only [Fintype.card_fin] at hh
    omega
  obtain ⟨L, f, hf, hfac⟩ := exists_abstract_factor_of_five_jointSymmetrizers
    (alg.hyperplaneSecondConductorFamily η) (by simp [W72Vec, Module.finrank_pi])
    (by simp [W72Vec, Module.finrank_pi])
    (coordinateHyperplane η) hF (alg.hyperplaneSecondConductorFamily_mem η)
    (hE.trans (alg.saturated_finrank_le_jointSymmetrizer η hη))
    (alg.hyperplaneSecondConductorFamily_nz η hη h1 hnz)
  refine ⟨L.trans (dotProductEquiv K (Fin 3)).symm, f, hf, ?_⟩
  intro z u s
  have hh := DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply (L u)) s
  change ((dotProductEquiv K (Fin 3)).symm (L u) ⬝ᵥ s) = L u s at hh
  rw [hfac, ← hh, dotProduct_comm]
  rfl

/-- Actual span of image spaces for a set of labels. -/
noncomputable def w72ImageSpan {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (S : Set I) :
    Submodule K (W72Vec K) := ⨆ i : S, (alg.V i.val).mulVecLin.range

/-- The 3-column adjugate minor, as a polynomial in the observation column. -/
noncomputable def w72AdjMinorPolynomial {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (idx : Fin 3 → I) :
    MvPolynomial (Fin 3) K :=
  (Matrix.of fun a b : Fin 3 => matrixVectorPolynomial ((alg.V (idx b)).adjugate) a).det

theorem w72AdjMinorPolynomial_eval {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (idx : Fin 3 → I) (q : W72Vec K) :
    MvPolynomial.eval q (w72AdjMinorPolynomial alg idx) =
      (Matrix.of fun a b : Fin 3 => ((alg.V (idx b)).adjugate *ᵥ q) a).det := by
  let ev : MvPolynomial (Fin 3) K →+* K := MvPolynomial.eval₂Hom (RingHom.id K) q
  change ev ((Matrix.of fun a b : Fin 3 =>
    matrixVectorPolynomial ((alg.V (idx b)).adjugate) a).det) = _
  rw [RingHom.map_det ev]
  apply congrArg Matrix.det
  ext a b
  exact matrixVectorPolynomial_eval ((alg.V (idx b)).adjugate) a q

/-- The two additional open conditions required by the W72 read comparisons. -/
def W72Generic {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W72Vec K) : Prop :=
  (∀ S : Set I, w72ImageSpan alg S ≠ ⊤ → η ∉ w72ImageSpan alg S) ∧
  (∀ idx : Fin 3 → I, MvPolynomial.eval η (w72AdjMinorPolynomial alg idx) = 0 →
    w72AdjMinorPolynomial alg idx = 0)

theorem w72_generic_open {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) :
    ∃ g : MvPolynomial (Fin 3) K, g ≠ 0 ∧
      ∀ η, MvPolynomial.eval η g ≠ 0 → W72Generic alg η := by
  classical
  obtain ⟨g₁, hg₁, hgood₁⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : W72Mat K)) (w72ImageSpan alg)
  let GoodMinor := {idx : Fin 3 → I // w72AdjMinorPolynomial alg idx ≠ 0}
  obtain ⟨g₂, hg₂, hgood₂⟩ := polynomial_open_finset
    (fun idx : GoodMinor => w72AdjMinorPolynomial alg idx.val) (fun idx => idx.property)
  refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
  intro η hη
  have hpair := mul_ne_zero_iff.mp
    (show MvPolynomial.eval η g₁ * MvPolynomial.eval η g₂ ≠ 0 by simpa using hη)
  constructor
  · intro S hS hηS
    apply hS
    apply top_unique
    intro x _
    have hη' : (1 : W72Mat K) *ᵥ η ∈ w72ImageSpan alg S := by simpa using hηS
    have hx := hgood₁ η hpair.1 S () hη' x
    simpa using hx
  · intro idx hzero
    by_contra hne
    exact (hgood₂ η hpair.2 ⟨idx, hne⟩) hzero

theorem w72_generic_rescale {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (u : I → Kˣ)
    (η : W72Vec K) : W72Generic (alg.rescale u) η ↔ W72Generic alg η := Iff.rfl

/-- The genuine normalization and W72's additional open requirements coexist
    on a single observation column of one actual decomposition. -/
theorem exists_w72_normalized_core {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hn : alg.toCoefficients.NonzeroTerms) :
    ∃ (u : I → Kˣ) (η : W72Vec K) (core : NormalizedHyperplaneCore (alg.rescale u)),
      η ≠ 0 ∧ core.F = coordinateHyperplane η ∧ W72Generic (alg.rescale u) η := by
  classical
  obtain ⟨P, hP, hgeneric⟩ := w72_generic_open alg
  obtain ⟨R, hR, hgood⟩ := alg.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => P) (fun _ => hP)
  obtain ⟨η, hηR⟩ := exists_eval_all_ne_zero (fun _ : Unit => R) (fun _ => hR)
  obtain ⟨hη, hcol, ha, hb, hfull, hPη⟩ := hgood η (hηR ())
  obtain ⟨u, core, hF⟩ := alg.exists_rescale_normalized_hyperplane_of_supported hn η hη hcol ha hb hfull
  exact ⟨u, η, core, hη, hF, (w72_generic_rescale alg u η).mpr (hgeneric η (hPη ()))⟩

/-- The additional open condition really propagates a vanishing adjugate
    minor to every test column, including columns outside the open set. -/
theorem w72_generic_adj_minor_transfer {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : W72Vec K) (hg : W72Generic alg η) (idx : Fin 3 → I)
    (hzero : (Matrix.of fun a b : Fin 3 =>
      ((alg.V (idx b)).adjugate *ᵥ η) a).det = 0) (q : W72Vec K) :
    (Matrix.of fun a b : Fin 3 =>
      ((alg.V (idx b)).adjugate *ᵥ q) a).det = 0 := by
  have hp := hg.2 idx (by rw [w72AdjMinorPolynomial_eval, hzero])
  rw [← w72AdjMinorPolynomial_eval, hp, map_zero]

end MMRank.ExactAlgorithm

namespace MMRank.W72

private abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev Vec (K : Type*) := Fin 3 → K

/-- The alternating 3-by-3 matrix whose action is the cross product by t. -/
def skew {K : Type*} [CommRing K] (t : Vec K) : Mat K :=
  !![0, -t 2, t 1; t 2, 0, -t 0; -t 1, t 0, 0]

@[simp] theorem skew_mulVec {K : Type*} [CommRing K] (t f : Vec K) :
    skew t *ᵥ f = crossProduct t f := by
  ext i
  fin_cases i <;>
    simp [skew, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem skew_injective {K : Type*} [CommRing K] :
    Function.Injective (skew (K := K)) := by
  intro t s h
  ext i
  fin_cases i
  · simpa [skew] using congrArg (fun A : Mat K => A 2 1) h
  · simpa [skew] using congrArg (fun A : Mat K => A 0 2) h
  · simpa [skew] using congrArg (fun A : Mat K => A 1 0) h

def skewLinear (K : Type*) [CommRing K] : Vec K →ₗ[K] Mat K where
  toFun := skew
  map_add' := by
    intro t s
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew] <;> ring
  map_smul' := by
    intro c t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew] <;> ring

/-- Characteristic-free trace orthogonality of symmetric and alternating
    three-dimensional matrices. This proof never divides by two. -/
theorem trace_skew_mul_symm {K : Type*} [CommRing K]
    (t : Vec K) (A : Mat K) (hA : A.IsSymm) : trace (skew t * A) = 0 := by
  simp [skew, trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
    hA.apply (0 : Fin 3) 1, hA.apply (0 : Fin 3) 2,
    hA.apply (1 : Fin 3) 2] <;> ring

theorem skew_covariance {K : Type*} [CommRing K] (A : Mat K) (t : Vec K) :
    A * skew t * Aᵀ = skew (A.adjugateᵀ *ᵥ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, Matrix.adjugate_fin_three, Matrix.mul_apply, mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Equation (5) after clearing the potentially zero coefficient ζ. -/
theorem weighted_sandwich_read {K : Type*} [CommRing K]
    (V J : Mat K) (v f l t : Vec K) (ζ : K)
    (hrow : f ᵥ* (V * J) = ζ • v) :
    ζ * (l ⬝ᵥ (V *ᵥ ((J * skew t) *ᵥ v))) =
      t ⬝ᵥ (J.adjugate *ᵥ (V.adjugate *ᵥ (crossProduct f l))) := by
  let A := V * J
  have hA : Aᵀ *ᵥ f = ζ • v := by
    simpa only [Matrix.mulVec_transpose, A] using hrow
  have hrhs : ((A * skew t * Aᵀ) *ᵥ f) =
      ζ • (V *ᵥ ((J * skew t) *ᵥ v)) := by
    calc
      _ = (A * skew t) *ᵥ (Aᵀ *ᵥ f) := (Matrix.mulVec_mulVec f (A * skew t) Aᵀ).symm
      _ = ζ • (V *ᵥ ((J * skew t) *ᵥ v)) := by
        rw [hA, Matrix.mulVec_smul]
        simp only [A, Matrix.mulVec_mulVec, mul_assoc]
  calc
    _ = l ⬝ᵥ ((A * skew t * Aᵀ) *ᵥ f) := by
      rw [hrhs, dotProduct_smul, smul_eq_mul]
    _ = (A.adjugateᵀ *ᵥ t) ⬝ᵥ (crossProduct f l) := by
      rw [skew_covariance, skew_mulVec, triple_product_permutation]
    _ = t ⬝ᵥ (A.adjugate *ᵥ (crossProduct f l)) := by
      rw [dotProduct_comm (A.adjugateᵀ *ᵥ t), dotProduct_mulVec,
        vecMul_transpose, dotProduct_comm]
    _ = _ := by
      simp [A, Matrix.adjugate_mul_distrib]

end MMRank.W72


namespace MMRank.W72
open Matrix Module
open scoped BigOperators

/-- A family of vectors in three dimensions whose every three-column
    determinant vanishes spans a space of dimension at most two. -/
theorem span_le_two_of_all_minors_zero {K I : Type*} [Field K]
    (v : I → Vec K) (S : Set I)
    (h : ∀ idx : Fin 3 → I, (∀ k, idx k ∈ S) →
      (Matrix.of fun a b : Fin 3 => v (idx b) a).det = 0) :
    finrank K (Submodule.span K (v '' S)) ≤ 2 := by
  classical
  by_contra! hlarge
  obtain ⟨w, hw, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (v '' S)
  have hlarge' : 3 ≤ finrank K (Submodule.span K (v '' S)) := by omega
  let inc : Fin 3 → Fin (finrank K (Submodule.span K (v '' S))) :=
    fun k => ⟨k.val, lt_of_lt_of_le k.isLt hlarge'⟩
  have hi : Function.Injective inc := by
    intro k l hkl
    have hh := congrArg (fun j : Fin (finrank K (Submodule.span K (v '' S))) => j.val) hkl
    change k.val = l.val at hh
    exact Fin.ext hh
  choose idx hs he using fun k : Fin 3 => hw (inc k)
  let A : Mat K := Matrix.of fun a b : Fin 3 => v (idx b) a
  have hcol : A.col = w ∘ inc := by
    funext j a
    exact congrFun (he j) a
  have hli' : LinearIndependent K A.col := by
    rw [hcol]
    exact hli.comp inc hi
  have hunit : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.mp hli'
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero (h idx hs)

theorem all_minors_zero_of_span_le_two {K I : Type*} [Field K]
    (v : I → Vec K) (S : Set I)
    (h : finrank K (Submodule.span K (v '' S)) ≤ 2)
    (idx : Fin 3 → I) (hs : ∀ k, idx k ∈ S) :
    (Matrix.of fun a b : Fin 3 => v (idx b) a).det = 0 := by
  classical
  let A : Mat K := Matrix.of fun a b : Fin 3 => v (idx b) a
  change A.det = 0
  by_contra hdet
  have hli : LinearIndependent K A.col := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hsub : Submodule.span K (Set.range A.col) ≤ Submodule.span K (v '' S) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨idx j, hs j, rfl⟩
  have hcard : finrank K (Submodule.span K (Set.range A.col)) = 3 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hli
  have hthree : 3 ≤ finrank K (Submodule.span K (v '' S)) := by
    calc
      3 = finrank K (Submodule.span K (Set.range A.col)) := hcard.symm
      _ ≤ finrank K (Submodule.span K (v '' S)) := Submodule.finrank_mono hsub
  exact (by omega : ¬ (3 ≤ (2 : Nat))) (hthree.trans h)

/-- Algebraic transfer of the two-dimensional adjugate span from the generic
    observation column to every column, without moving the fixed support. -/
theorem adjugate_span_transfer {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η q : Vec K) (hg : ExactAlgorithm.W72Generic alg η) (S : Set I)
    (h : finrank K (Submodule.span K
      ((fun i => (alg.V i).adjugate *ᵥ η) '' S)) ≤ 2) :
    finrank K (Submodule.span K ((fun i => (alg.V i).adjugate *ᵥ q) '' S)) ≤ 2 := by
  apply span_le_two_of_all_minors_zero
  intro idx hs
  exact ExactAlgorithm.w72_generic_adj_minor_transfer alg η hg idx
    (all_minors_zero_of_span_le_two (fun i => (alg.V i).adjugate *ᵥ η) S h idx hs) q

theorem adjugate_mulVec_isEquiv {K : Type*} [Field K] (J : (Mat K)ˣ) :
    ∃ A : Vec K ≃ₗ[K] Vec K, ∀ x, A x = (↑J : Mat K).adjugate *ᵥ x := by
  let A := (↑J : Mat K).adjugate
  have hdetJ : det (↑J : Mat K) ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (↑J : Mat K)).mp J.isUnit).ne_zero
  have hdetA : A.det ≠ 0 := by
    dsimp [A]
    rw [Matrix.det_adjugate]
    exact pow_ne_zero _ hdetJ
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdetA)
  exact ⟨LinearEquiv.ofBijective A.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hunit,
     Matrix.mulVec_surjective_iff_isUnit.mpr hunit⟩, fun _ => rfl⟩

/-- Reweighting by nonzero scalars does not affect the dimension of a family,
    even when the family is further transformed by an invertible map. -/
theorem span_le_two_of_injective_scaled_reads {K I : Type*} [Field K]
    (A : Vec K ≃ₗ[K] Vec K) (v w : I → Vec K) (S : Set I) (ζ : I → K)
    (c : K) (hc : c ≠ 0) (T : Submodule K (Vec K))
    (hT : finrank K T ≤ 2)
    (hw : ∀ i ∈ S, w i ∈ T)
    (hread : ∀ i ∈ S, ζ i • w i = c • A (v i)) :
    finrank K (Submodule.span K (v '' S)) ≤ 2 := by
  let M := Submodule.span K (v '' S)
  have hmap : M.map A.toLinearMap ≤ T := by
    change (Submodule.span K (v '' S)).map A.toLinearMap ≤ T
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    have hmem : c • (A (v i)) ∈ T := by
      rw [← hread i hi]
      exact T.smul_mem _ (hw i hi)
    have hh := T.smul_mem c⁻¹ hmem
    simpa [smul_smul, hc] using hh
  have hm := Submodule.finrank_mono hmap
  rw [LinearEquiv.finrank_map_eq] at hm
  exact hm.trans hT

theorem exists_transverse_read {K : Type*} [Field K]
    (η f : Vec K) (hη : η ≠ 0) (hf : f ≠ 0)
    (hfF : f ∈ coordinateHyperplane η) :
    ∃ (l : Vec K) (c : K), η ⬝ᵥ l = 0 ∧ c ≠ 0 ∧
      crossProduct f l = c • η := by
  classical
  let F := coordinateHyperplane η
  have hFdim : finrank K F = 2 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    simp only [Fintype.card_fin] at hh
    change finrank K F + 1 = 3 at hh
    omega
  have hle : Submodule.span K {f} ≤ F := (Submodule.span_singleton_le_iff_mem f F).mpr hfF
  have hne : Submodule.span K {f} ≠ F := by
    intro h
    have hdim : finrank K (Submodule.span K {f}) = 1 := finrank_span_singleton (K := K) hf
    rw [h, hFdim] at hdim
    omega
  obtain ⟨l, hlF, hlnot⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle hne)
  have hli : LinearIndependent K ![f,l] := by
    apply (LinearIndependent.pair_iff' hf).mpr
    intro c h
    exact hlnot (Submodule.mem_span_singleton.mpr ⟨c, h⟩)
  have hc0 : crossProduct f l ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hli
  obtain ⟨c, hc⟩ := two_q_annihilators_detect_line η f l (crossProduct f l)
    hη hfF hlF hli
    (by rw [dotProduct_comm, dot_self_cross])
    (by rw [dotProduct_comm, dot_cross_self])
  refine ⟨l, c, hlF, ?_, hc⟩
  intro hz
  exact hc0 (by rw [hc, hz, zero_smul])

set_option maxHeartbeats 1200000 in
/-- A nonzero separable second-conductor word forces at least three dimensions
    in the physical sandwich quotient, over any field. The two structural
    equations are supplied by the five-joint-symmetrizer factor theorem. -/
theorem quotient_defect_ge_three_of_separable {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (hg : ExactAlgorithm.W72Generic alg η)
    (J : (Mat K)ˣ) (f : Vec K) (hf : f ≠ 0) (hfF : f ∈ coordinateHyperplane η)
    (ζ : I → K)
    (hrow : ∀ i, f ᵥ* (alg.V i * (↑J : Mat K)) = ζ i • (alg.U i *ᵥ η))
    (hsymm : ∀ C ∈ conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)),
        (C * (↑J : Mat K)).IsSymm) :
    let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
    let W := alg.toCoefficients.physicalContractionSpan η Set.univ
    3 ≤ finrank K (W.map (ExactAlgorithm.w72Constrain E η)) := by
  classical
  let E := conductorPhysicalSpace alg.toCoefficients.gamma
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))
  let W := alg.toCoefficients.physicalContractionSpan η Set.univ
  let constrain := ExactAlgorithm.w72Constrain E η
  change 3 ≤ finrank K (W.map constrain)
  by_contra! hsmall
  let H : Submodule K (Vec K) := Submodule.span K {η}
  let X := ExactAlgorithm.traceComplement E
  let T (t : Vec K) := (↑J : Mat K) * skew t
  let Q (i : I) := alg.toCoefficients.physicalContraction η i
  let S : Set I := {i | ζ i ≠ 0}
  have hT (t : Vec K) : T t ∈ X := by
    apply (ExactAlgorithm.mem_traceComplement E _).mpr
    intro C hC
    change trace ((↑J : Mat K) * skew t * C) = 0
    calc
      _ = trace (C * ((↑J : Mat K) * skew t)) := trace_mul_comm _ _
      _ = trace (skew t * (C * (↑J : Mat K))) := by
        rw [← Matrix.mul_assoc, trace_mul_comm (C * (↑J : Mat K)) (skew t)]
      _ = 0 := trace_skew_mul_symm t _ (hsymm C hC)
  obtain ⟨l₀, c, hl₀, hc, hcross⟩ := exists_transverse_read η f hη hf hfF
  obtain ⟨A, hA⟩ := adjugate_mulVec_isEquiv J
  let evalvec : (X →ₗ[K] (Vec K ⧸ H)) →ₗ[K] Vec K :=
    { toFun := fun g j =>
        Submodule.liftQSpanSingleton η (dotProductBilin K K l₀)
          (by change l₀ ⬝ᵥ η = 0; rwa [dotProduct_comm])
          (g ⟨T (Pi.single j 1), hT _⟩)
      map_add' := by intro g₁ g₂; ext j; simp
      map_smul' := by intro r g; ext j; simp }
  let R := (W.map constrain).map evalvec
  let w (i : I) : Vec K := fun j =>
    l₀ ⬝ᵥ Q i (T (Pi.single j 1))
  have hR : finrank K R ≤ 2 := by
    have hh := Submodule.finrank_map_le evalvec (W.map constrain)
    change finrank K R ≤ finrank K (W.map constrain) at hh
    omega
  have hwi (i : I) : w i ∈ R := by
    have hEq : w i = evalvec (constrain (Q i)) := rfl
    rw [hEq]
    apply Submodule.mem_map.mpr
    refine ⟨constrain (Q i), Submodule.mem_map.mpr ⟨Q i, ?_, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨i, Set.mem_univ i⟩, rfl⟩
  have hread (i : I) :
      ζ i • w i = c • A ((alg.V i).adjugate *ᵥ η) := by
    ext j
    change ζ i * (l₀ ⬝ᵥ (alg.V i *ᵥ
      (((↑J : Mat K) * skew (Pi.single j 1)) *ᵥ (alg.U i *ᵥ η)))) =
        (c • A ((alg.V i).adjugate *ᵥ η)) j
    rw [weighted_sandwich_read (alg.V i) (↑J : Mat K) _ f l₀ _ (ζ i) (hrow i)]
    simp only [hcross, Matrix.mulVec_smul, single_dotProduct, one_mul,
      Pi.smul_apply, smul_eq_mul, hA]
  have hAdj : finrank K (Submodule.span K ((fun i => (alg.V i).adjugate *ᵥ η) '' S)) ≤ 2 :=
    span_le_two_of_injective_scaled_reads A _ w S ζ c hc R hR
      (fun i _ => hwi i) (fun i _ => hread i)
  let Sc : Set I := Sᶜ
  let Y := ExactAlgorithm.w72ImageSpan alg Sc
  have hYle : Y ≤ coordinateHyperplane f := by
    change (⨆ i : Sc, (alg.V i.val).mulVecLin.range) ≤ coordinateHyperplane f
    apply iSup_le
    intro i
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr J.isUnit) x
    change (↑J : Mat K) *ᵥ y = x at hy
    have hz : ζ i.val = 0 := by
      by_contra hne
      exact i.property (show i.val ∈ S from hne)
    change f ⬝ᵥ (alg.V i.val *ᵥ x) = 0
    rw [← hy, Matrix.mulVec_mulVec, dotProduct_mulVec, hrow, hz, zero_smul, zero_dotProduct]
  have hYne : Y ≠ ⊤ := by
    intro hY
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
    have he : Pi.single j 1 ∈ Y := by rw [hY]; exact Submodule.mem_top
    have hh := hYle he
    change f ⬝ᵥ Pi.single j 1 = 0 at hh
    exact hj (by simpa [dotProduct_single] using hh)
  obtain ⟨φ, hφ, hφY⟩ := Submodule.exists_le_ker_of_notMem (hg.1 Sc hYne)
  let l₁ := (dotProductEquiv K (Fin 3)).symm φ
  have hl₁ (x : Vec K) : l₁ ⬝ᵥ x = φ x := by
    have hh := DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply φ) x
    exact hh
  have hηl₁ : l₁ ⬝ᵥ η ≠ 0 := by rw [hl₁]; exact hφ
  let q := crossProduct f l₁
  let M := Submodule.span K ((fun i => (alg.V i).adjugate *ᵥ q) '' S)
  have hM : finrank K M ≤ 2 := adjugate_span_transfer alg η q hg S hAdj
  let N := M.map A.toLinearMap
  have hN : finrank K N ≤ 2 := by
    change finrank K (M.map A.toLinearMap) ≤ 2
    rw [LinearEquiv.finrank_map_eq]
    exact hM
  have hNortho : coordinateOrthogonal N ≠ ⊥ := by
    intro hbot
    have hh := finrank_coordinateOrthogonal N
    rw [hbot, finrank_bot, Fintype.card_fin] at hh
    change 0 = 3 - finrank K N at hh
    have hp : 0 < 3 - finrank K N := Nat.sub_pos_of_lt (Nat.lt_succ_of_le hN)
    exact (Nat.ne_of_gt hp) hh.symm
  obtain ⟨t, ht, ht0⟩ := (coordinateOrthogonal N).ne_bot_iff.mp hNortho
  have hAllRead (i : I) : l₁ ⬝ᵥ Q i (T t) = 0 := by
    by_cases hi : i ∈ S
    · have hNm : A ((alg.V i).adjugate *ᵥ q) ∈ N :=
        Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨i, hi, rfl⟩, rfl⟩
      have hzero := (Submodule.mem_orthogonalBilin.mp ht) _ hNm
      change A ((alg.V i).adjugate *ᵥ q) ⬝ᵥ t = 0 at hzero
      have hzero' : t ⬝ᵥ ((↑J : Mat K).adjugate *ᵥ ((alg.V i).adjugate *ᵥ q)) = 0 := by
        rw [← hA, dotProduct_comm]
        exact hzero
      have hw := weighted_sandwich_read (alg.V i) (↑J : Mat K)
        (alg.U i *ᵥ η) f l₁ t (ζ i) (hrow i)
      change ζ i * (l₁ ⬝ᵥ Q i (T t)) =
        t ⬝ᵥ ((↑J : Mat K).adjugate *ᵥ ((alg.V i).adjugate *ᵥ q)) at hw
      rw [hzero'] at hw
      exact (mul_eq_zero.mp hw).resolve_left hi
    · have hY : Q i (T t) ∈ Y := by
        change
          alg.V i *ᵥ (T t *ᵥ (alg.U i *ᵥ η)) ∈
            (⨆ j : Sc, (alg.V j.val).mulVecLin.range)
        exact (le_iSup (fun j : Sc => (alg.V j.val).mulVecLin.range) ⟨i, hi⟩)
          ⟨T t *ᵥ (alg.U i *ᵥ η), rfl⟩
      rw [hl₁]
      exact LinearMap.mem_ker.mp (hφY hY)
  have hrec := alg.physicalContraction_reconstruction η (T t) l₁
  change (∑ i, (l₁ ⬝ᵥ Q i (T t)) • alg.W i) = (l₁ ⬝ᵥ η) • T t at hrec
  simp only [hAllRead, zero_smul, Finset.sum_const_zero] at hrec
  have hTzero : T t = 0 := (smul_eq_zero.mp hrec.symm).resolve_left hηl₁
  have hskt : skew t = 0 := by
    calc
      _ = (↑(J⁻¹) : Mat K) * T t := by simp [T, ← Matrix.mul_assoc]
      _ = 0 := by rw [hTzero, mul_zero]
  apply ht0
  apply skew_injective
  rw [hskt]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

end MMRank.W72


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- Row identity and simultaneous physical symmetrization from an actual
    nonzero second-conductor word, rather than from an assumed chart. -/
theorem w72_actual_separable_equations {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : W72Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a * b = 0 → a = 0 ∨ b = 0)
    (hE : 5 ≤ finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
      conductor alg.toCoefficients.gamma.range
        (alg.toCoefficients.alphaOn (coordinateHyperplane η))))
    (hZ : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)) ≠ ⊥) :
    ∃ (J : (W72Mat K)ˣ) (f : W72Vec K) (ζ : I → K),
      f ≠ 0 ∧ f ∈ coordinateHyperplane η ∧
      (∀ i, f ᵥ* (alg.V i * (↑J : W72Mat K)) = ζ i • (alg.U i *ᵥ η)) ∧
      (∀ C ∈ conductorPhysicalSpace alg.toCoefficients.gamma
        (alg.toCoefficients.alphaOn (coordinateHyperplane η)),
          (C * (↑J : W72Mat K)).IsSymm) := by
  classical
  obtain ⟨L, fMap, hfMap, hfac⟩ := w72_factor_of_large_saturation alg η hη h1 hnz hE hZ
  let F := coordinateHyperplane η
  let Z := conductor (alg.toCoefficients.betaInto F) (alg.toCoefficients.alphaOn F)
  obtain ⟨ζ, hzmem, hz0⟩ := Z.ne_bot_iff.mp hZ
  let z : Z := ⟨ζ, hzmem⟩
  have hz : z ≠ 0 := by
    intro he
    exact hz0 (congrArg Subtype.val he)
  let f : W72Vec K := (fMap z).val
  have hf : f ≠ 0 := by
    intro hh
    apply hz
    apply hfMap
    rw [map_zero]
    exact Subtype.ext hh
  have hfF : f ∈ F := (fMap z).property
  let Jm := LinearMap.toMatrix' L.toLinearMap
  have hJm (u : W72Vec K) : Jm *ᵥ u = L u := LinearMap.toMatrix'_mulVec L.toLinearMap u
  have hJu : IsUnit Jm := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro u v huv
    apply L.injective
    rw [← hJm, ← hJm]
    exact huv)
  let J := hJu.unit
  have hJ (u : W72Vec K) : (↑J : W72Mat K) *ᵥ u = L u := by
    change (↑hJu.unit : W72Mat K) *ᵥ u = L u
    rw [hJu.unit_spec]
    exact hJm u
  refine ⟨J, f, ζ, hf, hfF, ?_, ?_⟩
  · intro i
    ext k
    let u : W72Vec K := Pi.single k 1
    have hβ := congrFun (alg.beta_secondConductorMatrix F z (hyperplaneInput η u)) i
    rw [alg.secondConductorMatrix_eq_outer_of_factor η L.toLinearMap fMap hfac z u] at hβ
    change trace (alg.V i * vecMulVec (L u) f) =
      alg.toCoefficients.alpha (hyperplaneInput η u).val i * ζ i at hβ
    rw [← hJ u, Coefficients.alpha_hyperplaneInput_apply, mul_vecMulVec, trace_vecMulVec,
      Matrix.mulVec_mulVec, dotProduct_comm _ f, dotProduct_mulVec] at hβ
    simpa [u, dotProduct_single, single_dotProduct, mul_comm, Pi.smul_apply,
      smul_eq_mul] using hβ
  · intro C hC
    have hmem := alg.conductorPhysicalSpace_le_jointSymmetrizer η hη
      (Submodule.mem_map_of_mem hC)
    obtain ⟨q,hq⟩ := Function.ne_iff.mp hf
    apply Matrix.IsSymm.ext
    intro i j
    let u : W72Vec K := Pi.single i 1
    let v : W72Vec K := Pi.single j 1
    have hh := hmem z u v
    rw [hfac, hfac] at hh
    have hscalar : (rowLinearEquiv C v) ⬝ᵥ (L u) =
        (rowLinearEquiv C u) ⬝ᵥ (L v) := by
      apply mul_right_cancel₀ hq
      exact congrFun hh q
    have hcalc (a b : W72Vec K) :
        (rowLinearEquiv C b) ⬝ᵥ L a = b ⬝ᵥ ((C * (↑J : W72Mat K)) *ᵥ a) := by
      rw [← hJ a, rowLinearEquiv_apply, Matrix.vecMulLinear_apply,
        ← dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [hcalc, hcalc] at hscalar
    change (C * (↑J : W72Mat K)) j i = (C * (↑J : W72Mat K)) i j
    simp only [u, v, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hscalar
    change (C * (↑J : W72Mat K)) j i = (C * (↑J : W72Mat K)) i j at hscalar
    exact hscalar

/-- Length 21 is incompatible with e >= 5 and a positive-dimensional second
    conductor at a W72 generic normalized observation. -/
theorem w72_large_e_nonzero_z_impossible {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (η : W72Vec K) (hη : η ≠ 0) (hg : W72Generic alg η)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a * b = 0 → a = 0 ∨ b = 0)
    (hE : 5 ≤ finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
      conductor alg.toCoefficients.gamma.range
        (alg.toCoefficients.alphaOn (coordinateHyperplane η))))
    (hZ : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)) ≠ ⊥) : False := by
  classical
  obtain ⟨J, f, ζ, hf, hfF, hrow, hsymm⟩ :=
    w72_actual_separable_equations alg η hη h1 hnz hE hZ
  have hρ := MMRank.W72.quotient_defect_ge_three_of_separable alg η hη hg
    J f hf hfF ζ hrow hsymm
  have hb := alg.w72_quotient_defect_budget η hη
  dsimp only at hb hρ
  rw [finrank_conductorPhysicalSpace _ alg.gamma_injective, hl] at hb
  omega
end MMRank.ExactAlgorithm
namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators

/-- The kernel-shrink observations used in the legacy saturation theorem.
    This small interface allows several open sets to be selected together. -/
theorem w72_saturation_generic_of_shrink {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Fin 3 → K) (hη : η ≠ 0)
    (hShrink : ∀ i, finrank K (coordinateHyperplane η ⊓
        (alg.V i).vecMulLinear.ker : Submodule K (Fin 3 → K)) =
          finrank K (alg.V i).vecMulLinear.ker - 1) :
    ∀ i, 2 ≤ finrank K ((alg.V i).vecMulLinear.domRestrict (coordinateHyperplane η)).range ∨
          Disjoint ((alg.V i).mulVecLin.range) (Submodule.span K {η}) := by
  classical
  let R (i : I) := (alg.V i).vecMulLinear.ker
  let F := coordinateHyperplane η
  have hFdim := finrank_coordinateHyperplane_add_one η hη
  intro i
  by_cases hSmall : finrank K (R i) ≤ 1
  · left
    have hdim := ((alg.V i).vecMulLinear.domRestrict F).finrank_range_add_finrank_ker
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq F,
      Submodule.map_comap_subtype] at hdim
    change finrank K ((alg.V i).vecMulLinear.domRestrict F).range +
      finrank K (F ⊓ R i : Submodule K (Fin 3 → K)) = finrank K F at hdim
    rw [show finrank K (F ⊓ R i : Submodule K (Fin 3 → K)) = finrank K (R i) - 1
      from hShrink i] at hdim
    change finrank K F + 1 = Fintype.card (Fin 3) at hFdim
    rw [Fintype.card_fin] at hFdim
    have hFtwo : finrank K F = 2 := by omega
    rw [Nat.sub_eq_zero_of_le hSmall, add_zero, hFtwo] at hdim
    change 2 ≤ finrank K ((alg.V i).vecMulLinear.domRestrict F).range
    exact Nat.le_of_eq hdim.symm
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
      change finrank K (F ⊓ R i : Submodule K (Fin 3 → K)) = finrank K (R i) - 1 at hh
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

/-- Saturation avoidance and W72 avoidance are imposed before the common
    observation and normalization are selected, not on different cores. -/
theorem exists_w72_saturated_normalized_core {K I : Type*} [Field K] [Infinite K]
    [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hn : alg.toCoefficients.NonzeroTerms) (hl : Fintype.card I = 21) :
    ∃ (u : I → Kˣ) (η : Fin 3 → K) (core : NormalizedHyperplaneCore (alg.rescale u)),
      η ≠ 0 ∧ core.F = coordinateHyperplane η ∧ W72Generic (alg.rescale u) η ∧
      (let A := alg.rescale u
       let M := A.toCoefficients.alphaOn core.F
       finrank K (M * conductor A.toCoefficients.gamma.range M) ≤ 5) := by
  classical
  let R (i : I) := (alg.V i).vecMulLinear.ker
  obtain ⟨P, hP, hW72⟩ := w72_generic_open alg
  obtain ⟨p, hp, hpGood⟩ := polynomial_open_hyperplane_constraints R
    (fun _ : Unit => P) (fun _ => hP)
  obtain ⟨g, hg, hgGood⟩ := alg.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => p) (fun _ => hp)
  obtain ⟨η, hηg⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨hη, hcol, ha, hb, hnz, hηp⟩ := hgGood η (hηg ())
  obtain ⟨_, _, hShrink, hηP⟩ := hpGood η (hηp ())
  have hGeneric := w72_saturation_generic_of_shrink alg η hη hShrink
  obtain ⟨u, h, hF⟩ := alg.exists_rescale_normalized_hyperplane_of_supported
    hn η hη hcol ha hb hnz
  have hW72' := (w72_generic_rescale alg u η).mpr (hW72 η (hηP ()))
  refine ⟨u, η, h, hη, hF, hW72', ?_⟩
  have hnz' := h.full_nz
  rw [hF] at hnz' ⊢
  exact (alg.rescale u).saturated_conductor_finrank_le_five_at_column η hη hl hnz' hGeneric
end MMRank.ExactAlgorithm