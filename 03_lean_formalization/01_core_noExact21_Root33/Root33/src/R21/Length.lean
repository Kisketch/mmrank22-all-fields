import R21.BA
import MMRank.LengthTwentyOne

set_option autoImplicit false
open Matrix MMRank
universe u
namespace R21

variable {K : Type u} [Field K]

theorem length_ge_21 {ι : Type*} [Fintype ι]
    (U V W : ι → Mat K)
    (h : ∀ A B : Mat K, B * A =
      ∑ i, (trace (U i * A) * trace (V i * B)) • W i) : 21 ≤ Fintype.card ι := by
  let a : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) ι :=
    { U := U, V := V, W := W, exact_formula := h }
  exact a.length_bound_twenty_one (by decide) (by decide) (by decide)

theorem Exact21.all_nonzero {U V W : Terms K} (h : Exact21 U V W)
    (i : Fin 21) : U i ≠ 0 ∧ V i ≠ 0 ∧ W i ≠ 0 := by
  classical
  by_contra hn
  have hb := length_ge_21 (K := K) (ι := {j : Fin 21 // j ≠ i})
    (fun j => U j.val) (fun j => V j.val) (fun j => W j.val) (by
      intro A B
      rw [h A B]
      apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
      intro j hj
      have he : j = i := by simpa using hj
      subst j
      simp only [not_and_or, ne_eq, not_not] at hn
      rcases hn with hu | hv | hw
      · simp [hu]
      · simp [hv]
      · simp [hw])
  have hc := Fintype.card_subtype_lt (p := fun j : Fin 21 => j ≠ i) (x := i) (by simp)
  rw [Fintype.card_fin] at hc
  omega

end R21
