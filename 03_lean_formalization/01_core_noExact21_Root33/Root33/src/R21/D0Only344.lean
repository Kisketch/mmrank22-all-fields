import R21.D4Final05
import R21.D0DoubleD4
import R21.RawBA
set_option autoImplicit false
open Matrix Module MMRank Kernel21.D0
open scoped Classical BigOperators
universe u
namespace D4R21

theorem raw_disjoint_only_344 {K : Type u} [Field K]
    (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B * A = ∑ i, (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i)
    (q a z r : Fin 3 → K) (hq : q ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) (hr : r ≠ 0) :
    let F := {i | a ⬝ᵥ (U i *ᵥ q) ≠ 0}
    let H := {i | r ⬝ᵥ (V i *ᵥ z) ≠ 0}
    let J := (F ∪ H)ᶜ
    let X := {i ∈ J | U i *ᵥ q = 0}
    let Y := {i ∈ J | r ᵥ* V i = 0}
    F.ncard = 3 → H.ncard = 3 → Disjoint F H →
    r ⬝ᵥ q = 0 ∧ J.ncard = 15 ∧
    (X ∩ Y).ncard = 3 ∧
    X.ncard = 4 ∧ Y.ncard = 4
    := by
  intro F H J X Y hF hH hsep
  let d := rawBAAlgorithm U V W h
  have eF : supp d.U q a = F := by
    ext i
    simp [supp, F, d, rawBAAlgorithm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have eH : supp d.V z r = H := by
    ext i
    simp [supp, H, d, rawBAAlgorithm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  let p : Kernel21.D0.Pair d :=
    ⟨q,a,z,r,hq,ha,hz,hr,by rwa [eF],by rwa [eH],by rwa [eF,eH]⟩
  have eJ : p.J = J := by
    change (supp d.U q a ∪ supp d.V z r)ᶜ = _
    rw [eF,eH]
  have eX : p.ZX = X := by
    rw [p.actual_X_set,eJ]
    rfl
  have eY : p.ZY = Y := by
    rw [p.actual_Y_set,eJ]
    rfl
  have hpair := (p.actual_only_344 (by decide)).2
  have hdark := p.actual_dark_range (by decide)
  have hne := p.actual_three (by decide)
  rw [eX,eY] at hpair hdark hne
  exact ⟨p.orth,eJ ▸ p.cardJ (by decide),hne,hpair⟩

#print axioms raw_disjoint_only_344
end D4R21