import Cap.LowVisibleRankOne

set_option autoImplicit false


namespace MMRank

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Rank-nullity on a subspace, expressed in the ambient space. -/
theorem finrank_map_add_inf_ker_eq
    (f : V →ₗ[K] V) (S : Submodule K V) :
    finrank K (S.map f) + finrank K (S ⊓ f.ker : Submodule K V) = finrank K S := by
  have hh := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hh
  rw [← Submodule.finrank_map_subtype_eq S (Submodule.comap S.subtype f.ker),
    Submodule.map_comap_subtype] at hh
  exact hh

/-- The dimension mechanism behind square-zero diagonal compression. -/
theorem compression_subspace_dimension_bound
    (D P : V →ₗ[K] V) (L W : Submodule K V)
    (hDL : L.map D ≤ W ⊓ P.ker)
    (hLker : L ⊓ D.ker ≤ W.map P) :
    finrank K L ≤ finrank K W := by
  have h1 := finrank_map_add_inf_ker_eq D L
  have h2 := finrank_map_add_inf_ker_eq P W
  have h3 := Submodule.finrank_mono hDL
  have h4 := Submodule.finrank_mono hLker
  omega

/-- A square-zero compression through a diagonalisable kernel projection
    costs at least its rank in the complementary ambient dimension. -/
theorem square_zero_compression_rank_bound
    {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (A : V →ₗ[K] U) (B : U →ₗ[K] V) (D P : V →ₗ[K] V) (N : U →ₗ[K] U)
    (hAB : A.comp B = LinearMap.id)
    (hN : N = A.comp (D.comp B))
    (hN2 : N.comp N = 0)
    (hPD : P.comp D = 0)
    (hPfix : ∀ x, D x = 0 → P x = x) :
    finrank K N.range + finrank K U ≤ finrank K V := by
  have hABx (x : U) : A (B x) = x := by
    simpa using DFunLike.congr_fun hAB x
  have hNx (x : U) : N x = A (D (B x)) := by
    simpa using DFunLike.congr_fun hN x
  have hN2x (x : U) : N (N x) = 0 := by
    simpa using DFunLike.congr_fun hN2 x
  have hPDx (x : V) : P (D x) = 0 := by
    simpa using DFunLike.congr_fun hPD x
  let W := A.ker
  let L := N.range.map B
  have hDL : L.map D ≤ W ⊓ P.ker := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨x, rfl⟩ := hu
    constructor
    · change A (D (B (N x))) = 0
      rw [← hNx (N x)]
      exact hN2x x
    · change P (D (B (N x))) = 0
      exact hPDx _
  have hLker : L ⊓ D.ker ≤ W.map P := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hv.1
    obtain ⟨x, rfl⟩ := hu
    let w := B (N x) - D (B x)
    refine ⟨w, ?_, ?_⟩
    · change A (B (N x) - D (B x)) = 0
      rw [map_sub, hABx, ← hNx, sub_self]
    · change P (B (N x) - D (B x)) = B (N x)
      rw [map_sub, hPDx, sub_zero]
      exact hPfix _ hv.2
  have hB : Function.Injective B := by
    intro x y h
    have hh := congrArg A h
    simpa only [hABx] using hh
  have hdim : finrank K L = finrank K N.range :=
    (Submodule.equivMapOfInjective B hB N.range).finrank_eq.symm
  have hbound := compression_subspace_dimension_bound D P L W hDL hLker
  rw [hdim] at hbound
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr (fun x ↦ ⟨B x, hABx x⟩)
  have hr := A.finrank_range_add_finrank_ker
  rw [hA, finrank_top] at hr
  change finrank K N.range ≤ finrank K A.ker at hbound
  omega

end MMRank

namespace MMRank

open Module

variable {K U I : Type*} [Field K] [Fintype I]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- The real-label diagonal map on a finite coordinate space. -/
def coordinateDiagonal (d : I → K) : (I → K) →ₗ[K] (I → K) where
  toFun x i := d i * x i
  map_add' := by intro x y; ext i; simp [mul_add]
  map_smul' := by intro a x; ext i; simp [mul_left_comm]

/-- Coordinate projection onto the zero diagonal entries. -/
noncomputable def coordinateZeroProjection (d : I → K) : (I → K) →ₗ[K] (I → K) := by
  classical
  exact
    { toFun := fun x i ↦ if d i = 0 then x i else 0
      map_add' := by intro x y; ext i; by_cases h : d i = 0 <;> simp [h]
      map_smul' := by intro a x; ext i; by_cases h : d i = 0 <;> simp [h] }

/-- Square-zero compression with a genuine finite coordinate diagonal. -/
theorem square_zero_diagonal_compression_rank_bound
    (A : (I → K) →ₗ[K] U) (B : U →ₗ[K] (I → K)) (d : I → K) (N : U →ₗ[K] U)
    (hAB : A.comp B = LinearMap.id)
    (hN : N = A.comp ((coordinateDiagonal d).comp B))
    (hN2 : N.comp N = 0) :
    finrank K N.range + finrank K U ≤ Fintype.card I := by
  classical
  have hPD : (coordinateZeroProjection d).comp (coordinateDiagonal d) = 0 := by
    ext x i
    by_cases h : d i = 0 <;> simp [coordinateZeroProjection, coordinateDiagonal, h]
  have hfix : ∀ x, coordinateDiagonal d x = 0 → coordinateZeroProjection d x = x := by
    intro x hx
    ext i
    by_cases h : d i = 0
    · simp [coordinateZeroProjection, h]
    · have hz : d i * x i = 0 := by
        have hh := congrFun hx i
        simpa [coordinateDiagonal] using hh
      have hxi : x i = 0 := (mul_eq_zero.mp hz).resolve_left h
      simp [coordinateZeroProjection, h, hxi]
  have hb := square_zero_compression_rank_bound A B (coordinateDiagonal d)
    (coordinateZeroProjection d) N hAB hN hN2 hPD hfix
  simpa only [Module.finrank_fintype_fun_eq_card] using hb

end MMRank
