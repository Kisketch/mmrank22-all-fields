import R21.SField
import R21.PlaneLink
import R21.D0FinalAll

set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
universe u
namespace R21

theorem S2.plane (K : Type u) [Field K] : S2.Plane K :=
  fun U V W h x hx => Outside.all_plane_seven U V W h x hx

theorem S2.meet (K : Type u) [Field K] : S2.Meet K := by
  intro U V W h p s q t hp hs hq ht
  have h1 : S2.supp U p s = {i | s ⬝ᵥ (U i *ᵥ p) ≠ 0} := by
    ext i
    simp [S2.supp,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  have h2 : S2.supp V q t = {i | t ⬝ᵥ (V i *ᵥ q) ≠ 0} := by
    ext i
    simp [S2.supp,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rw [h1,h2]
  exact D4R21.raw_strict_mixed_intersection U V W h p s q t hp hs hq ht

theorem Exact21.no_three_four {K : Type u} [Field K] {U V W : Terms K}
    (h : Exact21 U V W) (p s q t : Fin 3 → K)
    (hp : p ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hind : ∀ k : K, q ≠ k • p) :
    let I := {i : Fin 21 | trace (W i * vecMulVec p s) ≠ 0}
    let J := {i : Fin 21 | trace (W i * vecMulVec q t) ≠ 0}
    Disjoint I J → I.ncard = 3 → J.ncard = 4 →
    (∀ i ∈ I, ∃ v : Fin 3 → K, vecMulVec p v = U i) →
    (∀ i ∈ J, ∃ v : Fin 3 → K, vecMulVec q v = U i) → False := by
  intro I J hdis h3 h4 hu hv
  let d : S2.Config U V W := ⟨h,p,q,s,t,hp,hq,hs,ht,hind,hdis,h3,h4,hu,hv⟩
  exact d.reduce (S2.plane _) (S2.meet _)

theorem no_three_four_configuration (K : Type u) [Field K] :
    ¬ ∃ (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K) (p s q t : Fin 3 → K),
      (∀ A B : Matrix (Fin 3) (Fin 3) K, B * A =
        ∑ i : Fin 21, (trace (U i * A) * trace (V i * B)) • W i) ∧
      p ≠ 0 ∧ s ≠ 0 ∧ q ≠ 0 ∧ t ≠ 0 ∧ (∀ k : K, q ≠ k • p) ∧
      Disjoint {i | trace (W i * vecMulVec p s) ≠ 0} {i | trace (W i * vecMulVec q t) ≠ 0} ∧
      {i | trace (W i * vecMulVec p s) ≠ 0}.ncard = 3 ∧
      {i | trace (W i * vecMulVec q t) ≠ 0}.ncard = 4 ∧
      (∀ i : Fin 21, trace (W i * vecMulVec p s) ≠ 0 → ∃ v : Fin 3 → K, vecMulVec p v = U i) ∧
      (∀ i : Fin 21, trace (W i * vecMulVec q t) ≠ 0 → ∃ v : Fin 3 → K, vecMulVec q v = U i) := by
  rintro ⟨U,V,W,p,s,q,t,h,hp,hs,hq,ht,hind,hdis,h3,h4,hu,hv⟩
  have he : Exact21 U V W := h
  exact he.no_three_four p s q t hp hs hq ht hind hdis h3 h4 hu hv

end R21
