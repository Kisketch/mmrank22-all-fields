import R21.D4R21W72AllCharR6
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
private abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev Vec (K : Type*) := Fin 3 → K

section
open SaturationSmallEvaluations
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]

theorem small_pair (L : Submodule K (X →ₗ[K] Y))
    (hX : finrank K X = 3) (hL : 3 ≤ finrank K L)
    (hRank : ∀ f ∈ L, finrank K (LinearMap.range f) ≤ 1 → f = 0)
    (v w : X) (hv : finrank K (evaluate L v).range ≤ 1)
    (hw : finrank K (evaluate L w).range ≤ 1) :
    ¬ LinearIndependent K ![v, w] := by
  intro hind
  let E := (evaluate L v).ker
  let F := (evaluate L w).ker
  have hdv := (evaluate L v).finrank_range_add_finrank_ker
  have hdw := (evaluate L w).finrank_range_add_finrank_ker
  have hsv := Submodule.finrank_sup_add_finrank_inf_eq E F
  have hu := Submodule.finrank_le (E ⊔ F)
  change finrank K (evaluate L v).range + finrank K E = finrank K L at hdv
  change finrank K (evaluate L w).range + finrank K F = finrank K L at hdw
  have hnonbot : E ⊓ F ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsv
    omega
  obtain ⟨g, hg, hg0⟩ := (E ⊓ F).ne_bot_iff.mp hnonbot
  have hSpan : Submodule.span K (Set.range (![v, w] : Fin 2 → X)) ≤ g.val.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hg.1
    · exact hg.2
  have hDim := finrank_span_eq_card hind
  have hKer := Submodule.finrank_mono hSpan
  have hSum := g.val.finrank_range_add_finrank_ker
  simp only [Fintype.card_fin] at hDim
  exact hg0 (Subtype.ext (hRank g.val g.property (by omega)))

/-- A family of small evaluations cannot distinguish every member of `L`.
The index set need not be finite. -/
theorem small_common (L : Submodule K (X →ₗ[K] Y))
    (hX : finrank K X = 3) (hL : 3 ≤ finrank K L)
    (hRank : ∀ f ∈ L, finrank K (LinearMap.range f) ≤ 1 → f = 0)
    {I : Type*} (v : I → X) (hSmall : ∀ i, finrank K (evaluate L (v i)).range ≤ 1) :
    ∃ f ∈ L, f ≠ 0 ∧ ∀ i, f (v i) = 0 := by
  classical
  by_cases h : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hDim := (evaluate L (v i)).finrank_range_add_finrank_ker
    have hn : (evaluate L (v i)).ker ≠ ⊥ := by
      intro hz
      rw [hz, finrank_bot] at hDim
      have hSmalli := hSmall i
      omega
    obtain ⟨f, hf, hf0⟩ := (evaluate L (v i)).ker.ne_bot_iff.mp hn
    refine ⟨f.val, f.property, fun hzero ↦ hf0 (Subtype.ext hzero), ?_⟩
    intro j
    have hd := small_pair L hX hL hRank
      (v i) (v j) (hSmall i) (hSmall j)
    rw [LinearIndependent.pair_iff' hi, not_forall] at hd
    obtain ⟨a, ha⟩ := hd
    change f.val (v i) = 0 at hf
    rw [← not_not.mp ha, map_smul, hf, smul_zero]
  · have hn : L ≠ ⊥ := by
      intro hz
      rw [hz, finrank_bot] at hL
      omega
    obtain ⟨f, hf, hf0⟩ := L.ne_bot_iff.mp hn
    refine ⟨f, hf, hf0, ?_⟩
    intro i
    have hi : v i = 0 := by
      by_contra hv
      exact h ⟨i, hv⟩
    rw [hi, map_zero]

end

private theorem dimParts (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Module.Finite k X] (f : X →ₗ[k] Y) :
    finrank k f.range + finrank k f.ker = finrank k X := f.finrank_range_add_finrank_ker

theorem paid_defect {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) :
    let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
    let W := alg.toCoefficients.physicalContractionSpan η Set.univ
    9 + 2 * finrank K E + finrank K (W.map (w72Constrain E η)) ≤ finrank K W := by
  classical
  let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
  let H : Submodule K (Vec K) := Submodule.span K {η}
  let constrain := w72Constrain E η
  let W := alg.toCoefficients.physicalContractionSpan η Set.univ
  let W' : Submodule K (Mat K →ₗ[K] Vec K) := W ⊓ constrain.ker
  change 9 + 2 * finrank K E + finrank K (W.map constrain) ≤ finrank K W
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
  have hLower : 9 + 2 * finrank K E ≤ finrank K W' := by
    have hb := finrank_le_of_separable_maps_and_line
      (K := K) (U := Mat K) (V := Mat K) (Q := Fin 3) matrixTracePairing
      matrixTracePairing_injective E W' η hη hline hs
    simpa only [Module.finrank_matrix, finrank_self, Fintype.card_fin, Nat.mul_one] using hb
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
  have hdim := dimParts K W _ (constrain.domRestrict W)
  rw [hRange, hKdim] at hdim
  change finrank K (W.map constrain) + finrank K W' = finrank K W at hdim
  calc
    9 + 2 * finrank K E + finrank K (W.map constrain)
      ≤ finrank K W' + finrank K (W.map constrain) := Nat.add_le_add_right hLower _
    _ = finrank K W := (Nat.add_comm _ _).trans hdim

variable {K I : Type*} [Field K] [Fintype I]
theorem no_scalar_three
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.beta.range, a * b = 0 → a = 0 ∨ b = 0)
    (hGeneric : ∀ i, 2 ≤ finrank K
      ((alg.V i).vecMulLinear.domRestrict (coordinateHyperplane η)).range ∨
      Disjoint ((alg.V i).mulVecLin.range) (Submodule.span K {η}))
    (L : Submodule K (Mat K)) (hdL : 3 ≤ finrank K L)
    (hScalar : ∀ T ∈ L, ∀ i, alg.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η}) :
    False := by
  classical
  let L' := L.map Matrix.toLin'.toLinearMap
  let H : Submodule K (Vec K) := Submodule.span K {η}
  let F := coordinateHyperplane η
  let B (i : I) := ((alg.V i).vecMulLinear.domRestrict F).range
  let v (i : I) : Vec K := if 2 ≤ finrank K (B i) then alg.U i *ᵥ η else 0
  have hdL' : 3 ≤ finrank K L' := by rw [Matrix.toLin'.finrank_map_eq L]; exact hdL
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
  obtain ⟨f, hf, hfn, hv⟩ := small_common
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

end R21.W
