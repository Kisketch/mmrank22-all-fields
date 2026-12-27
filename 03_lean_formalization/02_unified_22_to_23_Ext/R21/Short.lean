import R21.BA
import MMRank.TwoByTwoLengthBound
import MMRank.PointClassBudget

set_option autoImplicit false
open Matrix Module MMRank
universe u
namespace R21

variable {K : Type u} [Field K]

abbrev Alg21 (K : Type u) [Field K] :=
  MMRank.ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def Exact21.asAlgorithm {U V W : Terms K} (h : Exact21 U V W) : Alg21 K where
  U := U
  V := V
  W := W
  exact_formula := h

theorem asAlgorithm_iff (U V W : Terms K) :
    Exact21 U V W ↔ ∃ a : Alg21 K, a.U = U ∧ a.V = V ∧ a.W = W := by
  constructor
  · intro h
    exact ⟨h.asAlgorithm, rfl, rfl, rfl⟩
  · rintro ⟨a,rfl,rfl,rfl⟩
    exact a.exact_formula

theorem rect223 {ι : Type*} [Fintype ι]
    (a : MMRank.ExactAlgorithm K (Fin 2) (Fin 2) (Fin 3) ι) : 11 ≤ Fintype.card ι := by
  have hb := a.length_22n_ge_ceil
  omega

def LineFour (U : Terms K) : Prop :=
  ∀ p : Fin 3 → K, p ≠ 0 → ∀ G : Set (Fin 21),
    (∀ i ∈ G, ∃ q : Fin 3 → K, vecMulVec p q = U i) → G.ncard ≤ 4

theorem Exact21.lineFour {U V W : Terms K} (h : Exact21 U V W) : LineFour U := by
  intro p hp G hG
  have hspan : Submodule.span K (U '' G) ≤ fixedColumnSpace (Q := Fin 3) p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hG i hi
  have hb := h.asAlgorithm.point_class_budget (by decide) (by decide) (by decide) p hp G hspan
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  dsimp only at hb
  omega

theorem Exact21.sixLines {U V W : Terms K} (h : Exact21 U V W) :
    LineFour U ∧ LineFour V ∧ LineFour W ∧
    LineFour (fun i => (U i)ᵀ) ∧ LineFour (fun i => (V i)ᵀ) ∧ LineFour (fun i => (W i)ᵀ) :=
  ⟨h.lineFour, h.cyclic.lineFour, h.cyclic.cyclic.lineFour,
    h.reflect.cyclic.lineFour, h.reflect.lineFour, h.reflect.cyclic.cyclic.lineFour⟩

end R21
