import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace D4R21

/-- The support identity uses only the displayed slice equations and the
nonvanishing of both rows on mixed labels. No infinitude assumption is used. -/
theorem mix_support {K J : Type*} [Field K]
    (a b lam : J → K) (p q : J → (Fin 3 → K)) (f g : Fin 3 → K)
    (hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hp : ∀ i, b i • p i = lam i • f)
    (hq : ∀ i, a i • q i = lam i • g)
    (hmix : ∃ i, a i ≠ 0 ∧ b i ≠ 0)
    (hrows : ∀ i, a i ≠ 0 → b i ≠ 0 → p i ≠ 0 ∧ q i ≠ 0) :
    f ≠ 0 ∧ g ≠ 0 ∧
      (∀ i, lam i ≠ 0 ↔ a i ≠ 0 ∧ b i ≠ 0) ∧
      (∀ i, a i = 0 → p i = 0) ∧
      (∀ i, b i = 0 → q i = 0) := by
  obtain ⟨j, haj, hbj⟩ := hmix
  have hfj : lam j • f ≠ 0 := by
    rw [← hp j]
    exact smul_ne_zero hbj (hrows j haj hbj).1
  have hgj : lam j • g ≠ 0 := by
    rw [← hq j]
    exact smul_ne_zero haj (hrows j haj hbj).2
  have hf : f ≠ 0 := by
    intro h
    apply hfj
    simp [h]
  have hg : g ≠ 0 := by
    intro h
    apply hgj
    simp [h]
  have hs : ∀ i, lam i ≠ 0 ↔ a i ≠ 0 ∧ b i ≠ 0 := by
    intro i
    constructor
    · intro hl
      constructor
      · intro ha
        have hz : lam i • g = 0 := by simpa [ha] using (hq i).symm
        exact (smul_ne_zero hl hg) hz
      · intro hb
        have hz : lam i • f = 0 := by simpa [hb] using (hp i).symm
        exact (smul_ne_zero hl hf) hz
    · rintro ⟨ha, hb⟩ hl
      have hz : b i • p i = 0 := by simpa [hl] using hp i
      exact (smul_ne_zero hb (hrows i ha hb).1) hz
  refine ⟨hf, hg, hs, ?_, ?_⟩
  · intro i ha
    have hb : b i ≠ 0 := (hab i).resolve_left (by simp [ha])
    have hl : lam i = 0 := by
      by_contra hn
      exact (hs i).mp hn |>.1 ha
    have hz : b i • p i = 0 := by simpa [hl] using hp i
    by_contra hn
    exact (smul_ne_zero hb hn) hz
  · intro i hb
    have ha : a i ≠ 0 := (hab i).resolve_right (by simp [hb])
    have hl : lam i = 0 := by
      by_contra hn
      exact (hs i).mp hn |>.2 hb
    have hz : a i • q i = 0 := by simpa [hl] using hq i
    by_contra hn
    exact (smul_ne_zero ha hn) hz

#print axioms mix_support

end D4R21
