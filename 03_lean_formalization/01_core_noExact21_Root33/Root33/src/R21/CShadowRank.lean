import R21.CShadowKer

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {X : Fin 5 → Mat K}

def RowLoss (X : Fin 5 → Mat K) : Prop :=
  X 1 1 0 = 0 ∧ X 1 1 1 = 0 ∧ X 4 1 0 = 0 ∧ X 4 1 1 = X 3 1 0 ∧ X 3 1 1 = 0

def ColLoss (X : Fin 5 → Mat K) : Prop :=
  X 1 1 1 = 0 ∧ X 3 1 1 = 0 ∧ X 3 0 1 = 0 ∧ X 2 0 1 = 0 ∧ X 2 1 1 = X 1 0 1

theorem top_rels (y : ZSpace X) :
    let z := y.val
    (X 1 1 0 * z 6 + X 1 1 1 * z 9 = 0) ∧
    (X 4 1 0 * z 6 + X 4 1 1 * z 9 - (X 3 1 0 * z 9 + X 3 1 1 * z 10) = 0) := by
  have h0 : y.val 0 = 0 := by simpa using zrow5 y.property
  have h1 : y.val 1 = 0 := by simpa using zrow8 y.property
  have h7 : y.val 7 = y.val 9 := by linear_combination zrow17 y.property
  constructor
  · have e := zrow4 y.property
    rw [h0,h1,h7] at e
    linear_combination -e
  · have hh := zrow16 y.property
    rw [h7] at hh
    linear_combination hh

theorem top_surj_loss (ht : Function.Surjective (topCode X)) : RowLoss X := by
  have hw (a b c : K) : (X 1 1 0 * a + X 1 1 1 * b = 0) ∧
      (X 4 1 0 * a + X 4 1 1 * b - (X 3 1 0 * b + X 3 1 1 * c) = 0) := by
    obtain ⟨y,hy⟩ := ht ![a,b,c]
    have h6 : y.val 6 = a := congrFun hy 0
    have h9 : y.val 9 = b := congrFun hy 1
    have h10 : y.val 10 = c := congrFun hy 2
    simpa only [h6,h9,h10] using top_rels y
  have e := hw 1 0 0
  have f := hw 0 1 0
  have g := hw 0 0 1
  simp [sub_eq_zero] at e f g
  exact ⟨e.1,f.1,e.2,f.2,g⟩

theorem bottom_surj_loss (ht : Function.Surjective (bottomCode X)) : ColLoss X := by
  have hw (a b c : K) :
      (-(X 3 1 1 * a) + X 1 1 1 * c = 0) ∧
      (-(X 3 0 1 * b) + X 2 0 1 * c = 0) ∧
      (X 3 0 1 * a - X 3 1 1 * b + (X 2 1 1 - X 1 0 1) * c = 0) := by
    obtain ⟨y,hy⟩ := ht ![0,a,b,c]
    have h19 : y.val.val 19 = a := congrFun hy 1
    have h25 : y.val.val 25 = b := congrFun hy 2
    have h28 : y.val.val 28 = c := congrFun hy 3
    simpa only [h19,h25,h28] using bottom_rels y
  have e := hw 1 0 0
  have f := hw 0 1 0
  have g := hw 0 0 1
  simp [sub_eq_zero] at e f g
  exact ⟨g.1,e.1,e.2,g.2.1,g.2.2⟩

theorem shadow_low (h : (koszul (shadow X)).rank ≤ 24) : RowLoss X ∨ ColLoss X := by
  by_cases ht : Function.Surjective (topCode X)
  · exact Or.inl (top_surj_loss ht)
  by_cases hb : Function.Surjective (bottomCode X)
  · exact Or.inr (bottom_surj_loss hb)
  have ht' := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp ht))
  have hb' := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hb))
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at ht'
  rw [LinearMap.finrank_range_of_inj (bottom_inj X),finrank_top,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hb'
  have hk := (topCode X).finrank_range_add_finrank_ker
  have he := (koszul (shadow X)).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  change (koszul (shadow X)).rank + finrank K (ZSpace X) = 30 at he
  omega

end R21
