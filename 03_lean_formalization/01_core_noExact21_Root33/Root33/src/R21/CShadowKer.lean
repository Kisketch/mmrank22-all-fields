import R21.CShadow

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {X : Fin 5 → Mat K} {z : Fin 30 → K}

def topCode (X : Fin 5 → Mat K) : ZSpace X →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi fun i => (LinearMap.proj (![6,9,10] i)).comp (ZSpace X).subtype

def bottomCode (X : Fin 5 → Mat K) : (topCode X).ker →ₗ[K] (Fin 4 → K) :=
  LinearMap.pi fun i => ((LinearMap.proj (![14,19,25,28] i)).comp
    (ZSpace X).subtype).comp (topCode X).ker.subtype


theorem bottom_inj (X : Fin 5 → Mat K) : Function.Injective (bottomCode X) := by
  suffices ∀ y, bottomCode X y = 0 → y = 0 by
    intro a b hab
    apply sub_eq_zero.mp
    exact this (a-b) ((map_sub (bottomCode X) a b).trans (sub_eq_zero.mpr hab))
  intro y hb
  let z := y.val.val
  have hz : z ∈ ZSpace X := y.val.property
  have ht : topCode X y.val = 0 := y.property
  have h6 : z 6 = 0 := congrFun ht 0
  have h9 : z 9 = 0 := congrFun ht 1
  have h10 : z 10 = 0 := congrFun ht 2
  have h14 : z 14 = 0 := congrFun hb 0
  have h19 : z 19 = 0 := congrFun hb 1
  have h25 : z 25 = 0 := congrFun hb 2
  have h28 : z 28 = 0 := congrFun hb 3
  have h0 : z 0 = 0 := by simpa [] using zrow5 hz
  have h1 : z 1 = 0 := by simpa [] using zrow8 hz
  have h3 : z 3 = 0 := by simpa [] using zrow11 hz
  have h4 : z 4 = 0 := by simpa [] using zrow14 hz
  have h2 : z 2 = 0 := by simpa [h0,h1,h3,h4] using zrow1 hz
  have h24 : z 24 = 0 := by simpa [h3,h4,h9,h10] using zrow12 hz
  have h11 : z 11 = 0 := by simpa [h3,h4,h9,h10] using zrow13 hz
  have h18 : z 18 = 0 := by simpa [h0,h1,h9,h10,h11] using zrow6 hz
  have h7 : z 7 = 0 := by simpa [h9] using zrow17 hz
  have h21 : z 21 = 0 := by simpa [h3,h4,h6,h7] using zrow9 hz
  have h8 : z 8 = 0 := by simpa [h3,h4,h6,h7] using zrow10 hz
  have h15 : z 15 = 0 := by simpa [h0,h1,h6,h7,h8] using zrow3 hz
  have h27 : z 27 = 0 := by simpa [h6,h7,h9,h10] using zrow15 hz
  have h12 : z 12 = 0 := by simpa [] using zrow20 hz
  have h5 : z 5 = 0 := by simpa [h0,h1,h3,h4,h12] using zrow0 hz
  have h13 : z 13 = 0 := by simpa [] using zrow23 hz
  have h16 : z 16 = 0 := by simpa [h18] using zrow26 hz
  have h22 : z 22 = 0 := by simpa [h24] using zrow29 hz
  have h23 : z 23 = 0 := by simpa [h12,h13,h15,h16,h21,h22] using zrow18 hz
  have h17 : z 17 = 0 := by simpa [h12,h13,h15,h16,h21,h22] using zrow19 hz
  have h26 : z 26 = 0 := by simpa [h12,h13,h18,h19,h24,h25] using zrow21 hz
  have h20 : z 20 = 0 := by simpa [h12,h13,h18,h19,h24,h25] using zrow22 hz
  have h29 : z 29 = 0 := by simpa [h15,h16,h18,h19,h27,h28] using zrow24 hz
  apply Subtype.ext
  apply Subtype.ext
  change z = 0
  funext i
  fin_cases i <;> assumption


theorem bottom_rels (y : (topCode X).ker) :
    let z := y.val.val
    (-(X 3 1 1 * z 19) + X 1 1 1 * z 28 = 0) ∧
    (-(X 3 0 1 * z 25) + X 2 0 1 * z 28 = 0) ∧
    (X 3 0 1 * z 19 - X 3 1 1 * z 25 + (X 2 1 1 - X 1 0 1) * z 28 = 0) := by
  let z := y.val.val
  have hz : z ∈ ZSpace X := y.val.property
  have ht : topCode X y.val = 0 := y.property
  have h6 : z 6 = 0 := congrFun ht 0
  have h9 : z 9 = 0 := congrFun ht 1
  have h10 : z 10 = 0 := congrFun ht 2
  have h0 : z 0 = 0 := by simpa [] using zrow5 hz
  have h1 : z 1 = 0 := by simpa [] using zrow8 hz
  have h3 : z 3 = 0 := by simpa [] using zrow11 hz
  have h4 : z 4 = 0 := by simpa [] using zrow14 hz
  have h2 : z 2 = 0 := by simpa [h0,h1,h3,h4] using zrow1 hz
  have h24 : z 24 = 0 := by simpa [h3,h4,h9,h10] using zrow12 hz
  have h11 : z 11 = 0 := by simpa [h3,h4,h9,h10] using zrow13 hz
  have h18 : z 18 = 0 := by simpa [h0,h1,h9,h10,h11] using zrow6 hz
  have h7 : z 7 = 0 := by simpa [h9] using zrow17 hz
  have h21 : z 21 = 0 := by simpa [h3,h4,h6,h7] using zrow9 hz
  have h8 : z 8 = 0 := by simpa [h3,h4,h6,h7] using zrow10 hz
  have h15 : z 15 = 0 := by simpa [h0,h1,h6,h7,h8] using zrow3 hz
  have h27 : z 27 = 0 := by simpa [h6,h7,h9,h10] using zrow15 hz
  have h12 : z 12 = 0 := by simpa [] using zrow20 hz
  have h5 : z 5 = 0 := by simpa [h0,h1,h3,h4,h12] using zrow0 hz
  have h13 : z 13 = 0 := by simpa [] using zrow23 hz
  have h16 : z 16 = 0 := by simpa [h18] using zrow26 hz
  have h22 : z 22 = 0 := by simpa [h24] using zrow29 hz
  have h23 : z 23 = 0 := by simpa [h12,h13,h15,h16,h21,h22] using zrow18 hz
  have h17 : z 17 = 0 := by simpa [h12,h13,h15,h16,h21,h22] using zrow19 hz
  refine ⟨?_,?_,?_⟩
  · simpa [h15,h16,h18,h27,sub_eq_add_neg,add_comm] using zrow25 hz
  · simpa [h21,h22,h24,h27,sub_eq_add_neg,add_comm] using zrow27 hz
  · have e1 := zrow24 hz
    have e2 := zrow28 hz
    simp [h15,h16,h18,h21,h22,h24,h27] at e1 e2
    linear_combination e2 - e1

end R21
