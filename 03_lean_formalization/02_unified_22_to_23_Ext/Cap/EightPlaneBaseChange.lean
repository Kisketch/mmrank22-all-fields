import MMRank.BaseChange
import MMRank.RestrictedInputs
import MMRank.AlgorithmReflection
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank

open Matrix Module

universe u v

section PlaneExtension

variable {K : Type u} {L : Type v} [Field K] [Field L] (φ : K →+* L)

/-- Coordinatewise pushforward of `v : Fin 3 → K` along `φ : K →+* L`. -/
def mapVec3 (v : Fin 3 → K) : Fin 3 → L :=
  fun j => φ (v j)

@[simp] theorem mapVec3_apply (v : Fin 3 → K) (j : Fin 3) :
    mapVec3 φ v j = φ (v j) := rfl

theorem mapVec3_add (u w : Fin 3 → K) :
    mapVec3 φ (u + w) = mapVec3 φ u + mapVec3 φ w := by
  ext j; simp [mapVec3]

theorem mapVec3_smul (c : K) (u : Fin 3 → K) :
    mapVec3 φ (c • u) = φ c • mapVec3 φ u := by
  ext j; simp [mapVec3]

/-- Extension of a `K`-subspace `F ≤ (Fin 3 → K)` to an `L`-subspace of `Fin 3 → L`. -/
def extendPlane3 (F : Submodule K (Fin 3 → K)) : Submodule L (Fin 3 → L) :=
  Submodule.span L (mapVec3 φ '' (F : Set (Fin 3 → K)))

/-- Every `2`-dimensional subspace `F ≤ (Fin 3 → K)` extends to a `2`-dimensional subspace of
    `Fin 3 → L` along any field homomorphism `φ : K →+* L` (division-free in char `2` and `3`). -/
theorem finrank_extendPlane3_eq_two
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    finrank L (extendPlane3 φ F) = 2 := by
  let b : Basis (Fin 2) K F := Module.finBasisOfFinrankEq K F hF
  let u0 : Fin 3 → K := (b 0 : Fin 3 → K)
  let u1 : Fin 3 → K := (b 1 : Fin 3 → K)
  have hspan_eq :
      extendPlane3 φ F = Submodule.span L (Set.range ![mapVec3 φ u0, mapVec3 φ u1]) := by
    apply le_antisymm
    · rw [extendPlane3, Submodule.span_le]
      rintro _ ⟨w, hwF, rfl⟩
      have hrepr : (⟨w, hwF⟩ : F) = (b.repr ⟨w, hwF⟩ 0) • b 0 + (b.repr ⟨w, hwF⟩ 1) • b 1 := by
        have h := (b.sum_repr ⟨w, hwF⟩).symm
        rwa [Fin.sum_univ_two] at h
      have hw_eq : w = (b.repr ⟨w, hwF⟩ 0) • u0 + (b.repr ⟨w, hwF⟩ 1) • u1 :=
        congrArg Subtype.val hrepr
      rw [hw_eq, mapVec3_add, mapVec3_smul, mapVec3_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact Submodule.subset_span ⟨u0, (b 0).2, rfl⟩
      · exact Submodule.subset_span ⟨u1, (b 1).2, rfl⟩
  have hliK : ∀ c0 c1 : K, c0 • u0 + c1 • u1 = 0 → c0 = 0 ∧ c1 = 0 := by
    intro c0 c1 hc
    have hF0 : c0 • b 0 + c1 • b 1 = 0 := Subtype.ext hc
    have h0 := congrArg (fun x : F => b.repr x 0) hF0
    have h1 := congrArg (fun x : F => b.repr x 1) hF0
    simp only [map_add, map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Basis.repr_self, smul_eq_mul,
      Finsupp.single_eq_same] at h0 h1
    have h0' : c0 = 0 := by
      simpa [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using h0
    have h1' : c1 = 0 := by
      simpa [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using h1
    exact ⟨h0', h1'⟩
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    have h10 := (hliK 1 0 (by simp [h0])).1
    exact one_ne_zero h10
  obtain ⟨j0, hj0⟩ : ∃ j : Fin 3, u0 j ≠ 0 := Function.ne_iff.mp hu0_ne
  have hminor : ∃ j1 : Fin 3, u0 j0 * u1 j1 - u0 j1 * u1 j0 ≠ 0 := by
    by_contra hno
    have hno' : ∀ j1 : Fin 3, u0 j0 * u1 j1 - u0 j1 * u1 j0 = 0 := fun j1 =>
      Classical.not_not.mp fun hne => hno ⟨j1, hne⟩
    have hrel : (-u1 j0) • u0 + (u0 j0) • u1 = 0 := by
      ext j1
      have hm := hno' j1
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      linear_combination hm
    exact hj0 (hliK (-u1 j0) (u0 j0) hrel).2
  obtain ⟨j1, hdet_ne⟩ := hminor
  have hliL : LinearIndependent L ![mapVec3 φ u0, mapVec3 φ u1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • mapVec3 φ u0 + g 1 • mapVec3 φ u1 = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have heq0 := congrFun hg' j0
    have heq1 := congrFun hg' j1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mapVec3_apply] at heq0 heq1
    have hdetL : g 1 * φ (u0 j0 * u1 j1 - u0 j1 * u1 j0) = 0 := by
      rw [map_sub, map_mul, map_mul]
      linear_combination φ (u0 j0) * heq1 - φ (u0 j1) * heq0
    have hφ_det : φ (u0 j0 * u1 j1 - u0 j1 * u1 j0) ≠ 0 := fun hz =>
      hdet_ne (φ.injective (hz.trans (map_zero φ).symm))
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hdetL).resolve_right hφ_det
    have hφ_u0 : φ (u0 j0) ≠ 0 := fun hz =>
      hj0 (φ.injective (hz.trans (map_zero φ).symm))
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_mul, add_zero] at heq0
      exact (mul_eq_zero.mp heq0).resolve_right hφ_u0
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  rw [hspan_eq, finrank_span_eq_card hliL, Fintype.card_fin]

theorem mem_matricesInto_extendPlane3
    {S : Type*} [Fintype S]
    (F : Submodule K (Fin 3 → K)) (M : Matrix S (Fin 3) K)
    (hM : M ∈ matricesInto (S := S) F) :
    M.map φ ∈ matricesInto (S := S) (extendPlane3 φ F) := by
  rcases hM with ⟨b, rfl⟩
  refine ⟨fun s => ⟨mapVec3 φ (b s : Fin 3 → K),
    Submodule.subset_span ⟨(b s : Fin 3 → K), (b s).2, rfl⟩⟩, ?_⟩
  ext s j
  rfl

theorem transpose_mem_matricesInto_extendPlane3
    {S : Type*} [Fintype S]
    (F : Submodule K (Fin 3 → K)) (M : Matrix (Fin 3) S K)
    (hM : M.transpose ∈ matricesInto (S := S) F) :
    (M.map φ).transpose ∈ matricesInto (S := S) (extendPlane3 φ F) := by
  have htr : (M.map φ).transpose = M.transpose.map φ := by ext r c; rfl
  rw [htr]
  exact mem_matricesInto_extendPlane3 φ F M.transpose hM

end PlaneExtension

namespace ExactAlgorithm

/-- **Universal `K ↪ AlgebraicClosure K` Transfer**:
    Once `≤ 7` column-plane capacity is proved over algebraically closed fields in universe `u`,
    it holds unconditionally over **every** `[Field K]` (`K : Type u`) of any characteristic
    (`0`, `2`, `3`, `p`), finite or infinite. -/
theorem column_plane_card_le_seven_of_algClosed
    {K : Type u} [Field K]
    {I : Type v} [Fintype I]
    (hAlgClosed :
      ∀ (L : Type u) [Field L] [IsAlgClosed L]
        (algL : ExactAlgorithm L (Fin 3) (Fin 3) (Fin 3) I),
        Fintype.card I = 21 →
        ∀ (FL : Submodule L (Fin 3 → L)), finrank L FL = 2 →
          {i : I | (algL.U i).transpose ∈ matricesInto (S := Fin 3) FL}.ncard ≤ 7)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 := by
  let L : Type u := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  let algL : ExactAlgorithm L (Fin 3) (Fin 3) (Fin 3) I := alg.map φ
  let FL : Submodule L (Fin 3 → L) := extendPlane3 φ F
  have hFL : finrank L FL = 2 := finrank_extendPlane3_eq_two φ F hF
  have hsub :
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} ⊆
      {i : I | (algL.U i).transpose ∈ matricesInto (S := Fin 3) FL} :=
    fun i hi => transpose_mem_matricesInto_extendPlane3 φ F (alg.U i) hi
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hAlgClosed L algL hl FL hFL)

section AllOrientations

variable {K : Type u} [Field K] {I : Type v} [Fintype I]

/-- Symmetric `U`-row plane capacity `≤ 7` deduced from column-plane capacity via `alg.reflect`. -/
theorem row_plane_U_card_le_seven_of_col_cap
    (hcol : ∀ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (E : Submodule K (Fin 3 → K)), finrank K E = 2 →
        {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) E}.ncard ≤ 7)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | alg.U i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 := by
  have hset : {i : I | alg.U i ∈ matricesInto (S := Fin 3) F} =
      {i : I | (alg.reflect.U i).transpose ∈ matricesInto (S := Fin 3) F} := by
    ext i
    change alg.U i ∈ matricesInto (S := Fin 3) F ↔
      ((alg.U i).transpose).transpose ∈ matricesInto (S := Fin 3) F
    rw [Matrix.transpose_transpose]
  rw [hset]
  exact hcol alg.reflect hl F hF

/-- Symmetric `V`-column plane capacity `≤ 7` via `alg.rotate`. -/
theorem col_plane_V_card_le_seven_of_col_cap
    (hcol : ∀ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (E : Submodule K (Fin 3 → K)), finrank K E = 2 →
        {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) E}.ncard ≤ 7)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | (alg.V i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 :=
  hcol alg.rotate hl F hF

/-- Symmetric `V`-row plane capacity `≤ 7` via `alg.rotate.reflect`. -/
theorem row_plane_V_card_le_seven_of_col_cap
    (hcol : ∀ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (E : Submodule K (Fin 3 → K)), finrank K E = 2 →
        {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) E}.ncard ≤ 7)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | alg.V i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 := by
  have hset : {i : I | alg.V i ∈ matricesInto (S := Fin 3) F} =
      {i : I | (alg.rotate.reflect.U i).transpose ∈ matricesInto (S := Fin 3) F} := by
    ext i
    change alg.V i ∈ matricesInto (S := Fin 3) F ↔
      ((alg.V i).transpose).transpose ∈ matricesInto (S := Fin 3) F
    rw [Matrix.transpose_transpose]
  rw [hset]
  exact hcol alg.rotate.reflect hl F hF

/-- Symmetric `W`-column plane capacity `≤ 7` via `alg.rotate.rotate`. -/
theorem col_plane_W_card_le_seven_of_col_cap
    (hcol : ∀ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (E : Submodule K (Fin 3 → K)), finrank K E = 2 →
        {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) E}.ncard ≤ 7)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | (alg.W i).transpose ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 :=
  hcol alg.rotate.rotate hl F hF

/-- Symmetric `W`-row plane capacity `≤ 7` via `alg.rotate.rotate.reflect`. -/
theorem row_plane_W_card_le_seven_of_col_cap
    (hcol : ∀ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (E : Submodule K (Fin 3 → K)), finrank K E = 2 →
        {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) E}.ncard ≤ 7)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) :
    {i : I | alg.W i ∈ matricesInto (S := Fin 3) F}.ncard ≤ 7 := by
  have hset : {i : I | alg.W i ∈ matricesInto (S := Fin 3) F} =
      {i : I | (alg.rotate.rotate.reflect.U i).transpose ∈ matricesInto (S := Fin 3) F} := by
    ext i
    change alg.W i ∈ matricesInto (S := Fin 3) F ↔
      ((alg.W i).transpose).transpose ∈ matricesInto (S := Fin 3) F
    rw [Matrix.transpose_transpose]
  rw [hset]
  exact hcol alg.rotate.rotate.reflect hl F hF

/-- Dual covector nonvanishing bound (`physical_plane_capacity_seven.md` §1 L16):
    for every nonzero covector `x : Fin 3 → K`, at least `14` labels satisfy `x ᵥ* alg.U i ≠ 0`. -/
theorem fourteen_le_vecMul_U_ne_zero_of_col_cap
    (hcol : ∀ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I),
      Fintype.card I = 21 →
      ∀ (E : Submodule K (Fin 3 → K)), finrank K E = 2 →
        {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) E}.ncard ≤ 7)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (x : Fin 3 → K) (hx : x ≠ 0) :
    14 ≤ {i : I | x ᵥ* alg.U i ≠ 0}.ncard := by
  let φx : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun v => x ⬝ᵥ v
      map_add' := fun u w => dotProduct_add x u w
      map_smul' := fun c u => by simp [dotProduct_smul] }
  obtain ⟨j0, hj0⟩ : ∃ j : Fin 3, x j ≠ 0 := Function.ne_iff.mp hx
  have hsurj : Function.Surjective φx := fun c =>
    ⟨Pi.single j0 ((x j0)⁻¹ * c), by
      change x ⬝ᵥ Pi.single j0 ((x j0)⁻¹ * c) = c
      rw [dotProduct, Finset.sum_eq_single j0
        (fun k _ hk => by simp [hk])
        (fun hm => False.elim (hm (Finset.mem_univ j0)))]
      simp [← mul_assoc, mul_inv_cancel₀ hj0]⟩
  have hker2 : finrank K φx.ker = 2 := by
    have hrk := φx.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    omega
  have hzero_sub :
      {i : I | x ᵥ* alg.U i = 0} ⊆
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) φx.ker} := by
    intro i hi
    refine ⟨fun c => ⟨fun r => alg.U i r c, ?_⟩, by ext c r; rfl⟩
    change x ⬝ᵥ (fun r => alg.U i r c) = 0
    simpa [Matrix.vecMul, dotProduct] using congrFun hi c
  have hle7 : {i : I | x ᵥ* alg.U i = 0}.ncard ≤ 7 :=
    (Set.ncard_le_ncard hzero_sub (Set.toFinite _)).trans (hcol alg hl φx.ker hker2)
  have hcompl : {i : I | x ᵥ* alg.U i ≠ 0} = {i : I | x ᵥ* alg.U i = 0}ᶜ := by
    ext i; simp
  have hsum := Set.ncard_add_ncard_compl {i : I | x ᵥ* alg.U i = 0}
  rw [Nat.card_eq_fintype_card, hl, ← hcompl] at hsum
  omega

end AllOrientations

end ExactAlgorithm

end MMRank
