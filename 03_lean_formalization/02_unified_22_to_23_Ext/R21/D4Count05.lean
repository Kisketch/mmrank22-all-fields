import R21.D4TailBase05

set_option autoImplicit false

namespace Kernel21.D0

theorem binary_disjoint05 {K J : Type*} [Field K] [Fintype J]
    (x y : J → K) (bx : ∀ i, x i = 0 ∨ x i = 1)
    (byy : ∀ i, y i = 0 ∨ y i = 1)
    (h00 : ∃ i, x i = 0 ∧ y i = 0)
    (h01 : ∃ i, x i = 0 ∧ y i = 1)
    (h10 : ∃ i, x i = 1 ∧ y i = 0)
    (hm : ∃ a b c : K, x * y = a • (1 : J → K) + b • x + c • y) :
    x * y = 0 := by
  rcases hm with ⟨a, b, c, h⟩
  have eval (i : J) : x i * y i = a * 1 + b * x i + c * y i :=
    congrFun h i
  rcases h00 with ⟨i00, x00, y00⟩
  rcases h01 with ⟨i01, x01, y01⟩
  rcases h10 with ⟨i10, x10, y10⟩
  have ha : 0 = a := by simpa [x00, y00] using eval i00
  subst a
  have hc : 0 = c := by simpa [x01, y01] using eval i01
  subst c
  have hb : 0 = b := by simpa [x10, y10] using eval i10
  subst b
  simpa using h

theorem center_bound05 {K J : Type*} [Field K] [Fintype J]
    (x y : J → K) (hcard : Fintype.card J = 12) (hxy : x * y = 0)
    (sx : 4 ≤ {i | x i ≠ 0}.ncard) (sy : 4 ≤ {i | y i ≠ 0}.ncard) :
    {i | x i = 0 ∧ y i = 0}.ncard ≤ 4 := by
  let X : Set J := {i | x i ≠ 0}
  let Y : Set J := {i | y i ≠ 0}
  let Z : Set J := {i | x i = 0 ∧ y i = 0}
  have hXY : Disjoint X Y := Set.disjoint_left.mpr (by
    intro i hiX hiY
    have hprod : x i * y i = 0 := congrFun hxy i
    exact (mul_ne_zero hiX hiY) hprod)
  have hZ : Disjoint (X ∪ Y) Z := Set.disjoint_left.mpr (by
    intro i hiXY hiZ
    change x i = 0 ∧ y i = 0 at hiZ
    rcases hiXY with hiX | hiY
    · exact hiX hiZ.1
    · exact hiY hiZ.2)
  have hcover : (X ∪ Y) ∪ Z = Set.univ := by
    ext i
    change ((x i ≠ 0 ∨ y i ≠ 0) ∨ (x i = 0 ∧ y i = 0)) ↔ True
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> simp [hx, hy]
  have htotal : X.ncard + Y.ncard + Z.ncard = 12 := by
    rw [← Set.ncard_union_eq hXY (Set.toFinite X) (Set.toFinite Y),
      ← Set.ncard_union_eq hZ (Set.toFinite _) (Set.toFinite Z),
      hcover, Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
  change 4 ≤ X.ncard at sx
  change 4 ≤ Y.ncard at sy
  change Z.ncard ≤ 4
  omega

#print axioms binary_disjoint05
#print axioms center_bound05

end Kernel21.D0
