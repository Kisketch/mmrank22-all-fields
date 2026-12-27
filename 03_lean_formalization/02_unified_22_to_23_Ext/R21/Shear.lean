import R21.Outside

set_option autoImplicit false

open Matrix
open scoped Classical

namespace R21.Outside

private theorem sum_pair_congr {L : Type*} [AddCommMonoid L]
    (f g : Fin 21 → L) (i j : Fin 21) (hij : i ≠ j)
    (hp : f i + f j = g i + g j)
    (ho : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k, f k = ∑ k, g k := by
  classical
  let s := (Finset.univ : Finset (Fin 21)).erase i
  have hj : j ∈ s := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  have he (q : Fin 21 → L) : ∑ k, q k = (∑ k ∈ s.erase j, q k) + (q i + q j) := by
    have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 21))) q (Finset.mem_univ i)
    have h2 := Finset.sum_erase_add (s := s) q hj
    change (∑ k ∈ s, q k) + q i = ∑ k, q k at h1
    rw [← h1, ← h2]
    ac_rfl
  rw [he f, he g, hp]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact ho k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1

noncomputable def shearFirst {K : Type*} [Field K]
    (U : Terms K) (i j : Fin 21) (t : K) : Terms K :=
  fun k => if k = i then U i - t • U j else U k

noncomputable def shearLast {K : Type*} [Field K]
    (W : Terms K) (i j : Fin 21) (c t : K) : Terms K :=
  fun k => if k = j then W j + (c * t) • W i else W k

theorem exact_shear {K : Type*} [Field K] (U V W : Terms K)
    (h : Exact21 U V W) (i j : Fin 21) (hij : i ≠ j) (c t : K)
    (hc : V i = c • V j) :
    Exact21 (shearFirst U i j t) V (shearLast W i j c t) := by
  apply (exact_iff_trilinear _ _ _).mpr
  intro A B C
  rw [(exact_iff_trilinear U V W).mp h A B C]
  apply sum_pair_congr _ _ i j hij
  · simp only [shearFirst, shearLast, ite_true, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    rw [hc]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  · intro k hi hj
    simp [shearFirst, shearLast, hi, hj]

theorem rows_proportional_of_alpha_eq {K : Type*} [Field K] (U : Terms K)
    (J : Finset (Fin 21)) (x y₀ : Vec K) (i j : J)
    (hon : ∀ k : J, form x (U k) y₀ ≠ 0)
    (he : alpha J U x y₀ i = alpha J U x y₀ j) :
    ∃ t : K, x ᵥ* U i = t • (x ᵥ* U j) := by
  classical
  have hf (k : J) : form x (U k) = form x (U k) y₀ • alpha J U x y₀ k := by
    rw [alpha, smul_smul, mul_inv_cancel₀ (hon k), one_smul]
  let t := form x (U i) y₀ * (form x (U j) y₀)⁻¹
  have hform : form x (U i) = t • form x (U j) := by
    calc
      form x (U i) = form x (U i) y₀ • alpha J U x y₀ j := by
        rw [← he]; exact hf i
      _ = t • form x (U j) := by rw [alpha, smul_smul]
  refine ⟨t, ?_⟩
  funext p
  have hp := DFunLike.congr_fun hform (Pi.single p (1 : K))
  change (x ᵥ* U i) ⬝ᵥ (Pi.single p (1 : K)) =
    t * ((x ᵥ* U j) ⬝ᵥ (Pi.single p (1 : K))) at hp
  simpa [dotProduct, Pi.single_apply, mul_ite] using hp

theorem no_parallel_V_of_alpha_eq {K : Type*} [Field K] (U V W : Terms K)
    (h : Exact21 U V W) (J : Finset (Fin 21)) (x y₀ : Vec K)
    (hoff : ∀ k ∉ J, x ᵥ* U k = 0)
    (hon : ∀ k : J, form x (U k) y₀ ≠ 0)
    (hcard : J.card = 14)
    (hplane : ∀ U' V' W' : Terms K, Exact21 U' V' W' →
      14 ≤ (Finset.univ.filter fun k => x ᵥ* U' k ≠ 0).card)
    (i j : J) (hij : i ≠ j)
    (he : alpha J U x y₀ i = alpha J U x y₀ j) (c : K) :
    V i ≠ c • V j := by
  classical
  intro hc
  obtain ⟨t, ht⟩ := rows_proportional_of_alpha_eq U J x y₀ i j hon he
  have hij' : (i : Fin 21) ≠ (j : Fin 21) := fun eq => hij (Subtype.ext eq)
  let U' := shearFirst U i j t
  let W' := shearLast W i j c t
  have hex : Exact21 U' V W' := exact_shear U V W h i j hij' c t hc
  have hz : x ᵥ* U' i = 0 := by
    change rows x (shearFirst U i j t i) = 0
    simp only [shearFirst, ite_true, map_sub, map_smul]
    exact sub_eq_zero.mpr ht
  have hsub : (Finset.univ.filter fun k => x ᵥ* U' k ≠ 0) ⊆ J.erase i := by
    intro k hk
    have hn := (Finset.mem_filter.mp hk).2
    have hki : k ≠ (i : Fin 21) := by
      intro e
      subst k
      exact hn hz
    refine Finset.mem_erase.mpr ⟨hki, ?_⟩
    by_contra hkJ
    apply hn
    simpa only [U', shearFirst, ite_eq_right hki] using hoff k hkJ
  have hle := Finset.card_le_card hsub
  have hmin := hplane U' V W' hex
  have hi := Finset.card_erase_add_one i.property
  omega

#print axioms exact_shear
#print axioms no_parallel_V_of_alpha_eq
end R21.Outside
