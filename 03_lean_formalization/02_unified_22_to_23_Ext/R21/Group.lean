import R21.Ordinary

set_option autoImplicit false

open Matrix Module
open scoped Classical
namespace R21.Outside

-- The boundary hypothesis is the remaining geometric step: equality in the
-- exterior rank inequality forces the outside span into the indicated plane.
theorem group_strengthen {K : Type*} [Field K]
    (J : Finset (Fin 21)) (V : Terms K)
    (g : Finset J) (P : Submodule K (Mat K))
    (R r d l : ℕ)
    (hcard : J.card = 14)
    (hR : 9 ≤ R ∧ R ≤ 10)
    (hr : r + 6 ≤ R)
    (hdef : d + r = g.card)
    (hlo : d + R ≤ l + 10)
    (hld : l ≤ d)
    (hl : l ≤ 2)
    (hpositive : 0 < l → 3 ≤ r)
    (hboundary : r + 6 = R →
      Submodule.span K ((fun j : J => V j) '' (↑(Finset.univ \ g) : Set J)) ≤ P)
    (hplane : (Finset.univ.filter fun j : J => V j ∈ P).card ≤ 7) :
    r + 7 ≤ R ∧ g.card ≤ 6 ∧
      (0 < l → R = 10 ∧ r = 3 ∧ d = l) := by
  have hnb : r + 6 ≠ R := by
    intro heq
    have hsub : Finset.univ \ g ⊆ Finset.univ.filter (fun j : J => V j ∈ P) := by
      intro j hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hboundary heq ?_⟩
      exact Submodule.subset_span ⟨j, hj, rfl⟩
    have houtside := (Finset.card_le_card hsub).trans hplane
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_coe, hcard] at houtside
    omega
  have hstrong : r + 7 ≤ R := by omega
  have hg : g.card ≤ 6 := by omega
  refine ⟨hstrong, hg, ?_⟩
  intro hp
  have := hpositive hp
  omega

#print axioms group_strengthen
end R21.Outside


