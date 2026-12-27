import R21.CThree
import R21.Outside
import R21.Length

set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem test_bound {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x y₀ : Vec K) (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (hj : 13 ≤ J.card) : finrank K (readout J U W x y₀).ker ≤ 2 := by
  have hs : SliceCover W U V (readout J U W x y₀).ker Jᶜ := by
    intro C hC A
    rw [h.cyclic.cyclic C A]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj0
    have hj' : j ∈ J := by simpa using hj0
    have hb := congrFun (LinearMap.mem_ker.mp hC) (⟨j,hj'⟩ : J)
    change form x (U j) y₀ * Matrix.trace (W j * C) = 0 at hb
    rw [(mul_eq_zero.mp hb).resolve_left (hon ⟨j,hj'⟩),zero_mul,zero_smul]
  by_contra! hgt
  have hc := hs.three_lower hgt
  rw [Finset.card_compl,Fintype.card_fin] at hc
  omega

theorem tests_in_plane {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x y₀ : Vec K) (hoff : ∀ i ∉ J, x ᵥ* U i = 0)
    (hon : ∀ j : J, form x (U j) y₀ ≠ 0) :
    (readout J U W x y₀).ker ≤ (rows x).ker := by
  intro C hC
  have hs := exterior_identity U V W h J x y₀ hoff hon C (fun _ => 1)
  rw [LinearMap.mem_ker.mp hC, show Split.diag (alpha J U x y₀) (fun _ => 1) 0 = 0 by
      ext; simp [Split.diag],map_zero] at hs
  change x ᵥ* C = 0
  funext j
  have he := congrArg (fun M : Mat K => M 0 j) hs
  simpa [vecMulVec] using he.symm

theorem rank_of_two_tests {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x y₀ : Vec K) (hoff : ∀ i ∉ J, x ᵥ* U i = 0)
    (hon : ∀ j : J, form x (U j) y₀ ≠ 0) (hj : J.card = 14)
    (C : Fin 2 → Mat K) (hli : LinearIndependent K C)
    (hs : ∀ b, ∀ j : J, Matrix.trace (W j * C b) = 0) :
    finrank K ((readout J U W x y₀).comp (rows x).ker.subtype).ker = 2 := by
  let L := readout J U W x y₀
  have hle : Submodule.span K (Set.range C) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    change form x (U j) y₀ * Matrix.trace (W j * C b) = 0
    rw [hs,mul_zero]
  have hlo := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli,Fintype.card_fin] at hlo
  have he := le_antisymm (test_bound U V W h J x y₀ hon (by omega)) hlo
  let P := (rows x).ker
  change finrank K (L.domRestrict P).ker = 2
  rw [LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq P,
    Submodule.map_comap_subtype,inf_eq_right.mpr (tests_in_plane U V W h J x y₀ hoff hon)]
  exact he

#print axioms test_bound
#print axioms rank_of_two_tests
end R21.Outside
