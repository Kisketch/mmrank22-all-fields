import R21.CRankOne
import MMRank.NonsingularBilinear

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem SliceCover.full_four [Infinite K] (h : SliceCover U V W T J)
    (hd : finrank K T = 4) (hs : FullSides T) : 12 ≤ J.card := by
  by_contra! hn
  have hw : ∃ X ∈ T, 3 ≤ X.rank := by
    by_contra! he
    have := h.singular_lower hs (fun X hx => by have := he X hx; omega)
    omega
  obtain ⟨X,hx,hr⟩ := hw
  have hi : IsUnit X := by
    apply (Matrix.mulVec_surjective_iff_isUnit).mp
    apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    have hh := X.rank_le_card_height
    rw [Fintype.card_fin] at hh ⊢
    omega
  let P := hi.unit
  have hp : (P : Mat K) ∈ T := hx
  have hm (A : Mat K) (ha : A ∈ T) (B : Mat K) (hb : B ∈ T) :
      (crossDiff P A B).rank ≤ 1 := by
    have := h.commutator_bound P A B hp ha hb
    omega
  rcases small_cross_read T hd P hp hm with ⟨S,v,Q,hs',h3,hz,hq,hne⟩ | ⟨S,v,Q,hs',h3,hz,hq,hne⟩
  · exact hn.not_ge (h.four_with_read S hs' v hz Q hq hne h3)
  · exact hn.not_ge (h.dual.four_with_read S hs' v hz Q hq hne h3)

def NoRightNull (T : Submodule K (Mat K)) : Prop :=
  ∀ v : Fin 3 → K, v ≠ 0 → ∃ X ∈ T, X *ᵥ v ≠ 0

theorem no_read_two (hd : finrank K T = 4) (hn : ¬OneRead T) (hr : NoRightNull T)
    (v : Fin 3 → K) (hv : v ≠ 0) : 2 ≤ finrank K (evalOn T v).range := by
  obtain ⟨P,hp,hp'⟩ := hr v hv
  let f := evalOn T v
  have hne : f.range ≠ ⊥ := f.range.ne_bot_iff.mpr ⟨_,⟨⟨P,hp⟩,rfl⟩,hp'⟩
  have hpos : finrank K f.range ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  change 2 ≤ finrank K f.range
  by_contra! hlt
  exact hn (read_of_image hd v P hp hp' (show finrank K f.range = 1 by omega)
    (fun A ha => ⟨⟨A,ha⟩,rfl⟩))

theorem common_plane {B : Mat K} (hb : B ≠ 0) (hz : ∀ X ∈ T, B * X = 0) :
    ∃ F : Submodule K (Fin 3 → K), finrank K F = 2 ∧ ∀ X ∈ T, ∀ v, X *ᵥ v ∈ F := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  change B i ≠ 0 at hi
  have hd := finrank_coordinateHyperplane_add_one _ hi
  rw [Fintype.card_fin] at hd
  refine ⟨coordinateHyperplane (B i),by omega,?_⟩
  intro X hx v
  change B i ⬝ᵥ (X *ᵥ v) = 0
  change (B *ᵥ (X *ᵥ v)) i = 0
  rw [Matrix.mulVec_mulVec,hz X hx, Matrix.zero_mulVec]
  rfl

theorem plane_columns (F : Submodule K (Fin 3 → K))
    (hf : ∀ X ∈ T, ∀ v, X *ᵥ v ∈ F) (X : Mat K) (hx : X ∈ T) :
    X.transpose ∈ matricesInto F := by
  rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  simpa using hf X hx (Pi.single j 1)

theorem plane_no_null (hd : finrank K T = 4) (hn : ¬CornerFour T)
    (F : Submodule K (Fin 3 → K)) (hf : finrank K F = 2)
    (hcol : ∀ X ∈ T, ∀ v, X *ᵥ v ∈ F) : NoRightNull T := by
  intro v hv
  by_contra! hh
  have he := finrank_coordinateHyperplane_add_one _ hv
  rw [Fintype.card_fin] at he
  apply hn
  refine ⟨hd,F,coordinateHyperplane v,hf,by omega,plane_columns F hcol,?_⟩
  intro X hx
  rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  change v ⬝ᵥ X i = 0
  rw [dotProduct_comm]
  exact congrFun (hh X hx) i

end R21
