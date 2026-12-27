import R21.D333Alt
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem twelve_active (len : Fintype.card I = 21) (hd : p.dark.ncard = 3) :
    Fintype.card (↥(p.darkᶜ)) = 12 := by
  have h := p.dark.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len,hd] at h
  rw [Set.fintypeCard_eq_ncard]; omega

theorem sees_active (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    ∀ i ∈ p.darkᶜ, p.readU p.q x i ≠ 0 ∧ p.readV p.r y i ≠ 0 := by
  have he : p.ZX = p.ZY := by
    have hi := p.count_dark
    apply Set.Subset.antisymm
    · intro i h
      by_contra hn
      have := Set.ncard_lt_ncard (show p.ZX ∩ p.ZY ⊂ p.ZX from
        ⟨Set.inter_subset_left,fun f => hn (f h).2⟩) (Set.toFinite _)
      omega
    · intro i h
      by_contra hn
      have := Set.ncard_lt_ncard (show p.ZX ∩ p.ZY ⊂ p.ZY from
        ⟨Set.inter_subset_right,fun f => hn (f h).1⟩) (Set.toFinite _)
      omega
  intro i hi
  have hu : i ∈ p.activeX := by
    by_contra hn
    have h : i.val ∈ p.ZX := ⟨i.property,fun t =>
      Classical.byContradiction (fun hv => hn ⟨t,hv⟩)⟩
    have h' := h
    rw [he] at h'
    exact hi ⟨h.2, fun ⟨t,ht⟩ => ht (h'.2 t)⟩
  have hv : i ∈ p.activeY := by
    by_contra hn
    have h : i.val ∈ p.ZY := ⟨i.property,fun t => p.invisible hn t⟩
    rw [← he] at h
    exact hx i hu (h.2 x)
  exact ⟨hx i hu,hy i hv⟩

noncomputable def normalizeWord (b : p.J → K) :
    (p.J → K) →ₗ[K] (↥(p.darkᶜ) → K) where
  toFun w i := w i.val / b i.val
  map_add' u v := by funext i; exact add_div _ _ _
  map_smul' c u := by funext i; exact mul_div_assoc _ _ _

theorem normalize_eq (b : p.J → K) (hb : ∀ i ∈ p.darkᶜ, b i ≠ 0) (u v : p.J → K) :
    p.normalizeWord b u = p.normalizeWord b v ↔
      coordinateProjection K p.darkᶜ u = coordinateProjection K p.darkᶜ v := by
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ p.darkᶜ
    · rw [coordinateProjection_apply,coordinateProjection_apply,
        Set.indicator_of_mem hi,Set.indicator_of_mem hi]
      have he : u i / b i = v i / b i := congrFun h ⟨i,hi⟩
      exact (div_left_inj' (hb i hi)).mp he
    · simp [hi]
  · intro h
    funext i
    have he := congrFun h i.val
    rw [coordinateProjection_apply,coordinateProjection_apply,
      Set.indicator_of_mem i.property,Set.indicator_of_mem i.property] at he
    change u i.val / b i.val = v i.val / b i.val
    rw [he]

theorem normalize_product (a b w z : p.J → K) :
    p.normalizeWord a w * p.normalizeWord b z = p.normalizeWord (a*b) (w*z) := by
  funext i
  exact div_mul_div_comm _ _ _ _

#print axioms twelve_active
#print axioms sees_active
#print axioms normalize_eq
#print axioms normalize_product
end Kernel21.D0.Pair
