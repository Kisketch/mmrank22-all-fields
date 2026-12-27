import R21.D0Four

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K L I : Type*} [Field K] [Field L] [Fintype I]

theorem test_Y (M : Mat K) (r : Vec K) :
    (∀ v, trace (M * vecMulVec v r) = 0) ↔ r ᵥ* M = 0 := by
  simp only [trace_mul_comm M, vecMulVec_mul, trace_vecMulVec]
  constructor
  · intro h
    ext i
    simpa using h (Pi.single i 1)
  · intro h
    simp [h]

theorem test_X (M : Mat K) (q : Vec K) :
    (∀ u, trace (M * vecMulVec q u) = 0) ↔ M *ᵥ q = 0 := by
  simp only [mul_vecMulVec, trace_vecMulVec]
  constructor
  · intro h
    ext i
    simpa using h (Pi.single i 1)
  · intro h
    simp [h]

theorem allY_of_visible (vis : ∀ d : Alg K I, ∀ x : Vec K, x ≠ 0 →
    14 ≤ {i | x ᵥ* d.U i ≠ 0}.ncard) (len : Fintype.card I = 21) : EveryY K I := by
  intro d r hr
  have h := vis d.rotate r hr
  let s := {i | r ᵥ* d.V i ≠ 0}
  have hc := s.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, len] at hc
  have he : {i | ∀ v, trace (d.V i * vecMulVec v r) = 0} = sᶜ := by
    ext i
    simp [s, test_Y]
  rw [he]
  change 14 ≤ s.ncard at h
  omega

theorem map_zero_vec (f : K →+* L) (u : Vec K) : f ∘ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hn
    exact vec_ne f hn h
  · rintro rfl
    ext i
    simp

namespace Pair

variable {d : Alg K I} (p : Pair d)

theorem lift_X (f : K →+* L) : (p.extend f).ZX = p.ZX := by
  ext i
  unfold ZX
  simp only [Set.mem_ofPred_eq, p.extend_J, test_X]
  have h : (d.U i).map f *ᵥ (f ∘ p.q) = f ∘ (d.U i *ᵥ p.q) := by
    ext j
    simp [Matrix.mulVec, dotProduct, map_sum]
  change (i ∈ p.J ∧ (d.U i).map f *ᵥ (f ∘ p.q) = 0) ↔ _
  rw [h, map_zero_vec]

theorem lift_Y (f : K →+* L) : (p.extend f).ZY = p.ZY := by
  ext i
  unfold ZY
  simp only [Set.mem_ofPred_eq, p.extend_J, test_Y]
  have h : (f ∘ p.r) ᵥ* (d.V i).map f = f ∘ (p.r ᵥ* d.V i) := by
    ext j
    simp [Matrix.vecMul, dotProduct, map_sum]
  change (i ∈ p.J ∧ (f ∘ p.r) ᵥ* (d.V i).map f = 0) ↔ _
  rw [h, map_zero_vec]

theorem four_cross_transfer (len : Fintype.card I = 21)
    (cap : ∀ g : Alg (RatFunc K) I, WPlanes g) (allY : EveryY (RatFunc K) I) :
    (p.ZX ∩ p.ZY).ncard ≠ 4 := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  intro h
  apply (p.extend (algebraMap K (RatFunc K))).four_cross len _ (cap _) (cap _) allY
  rw [p.lift_X, p.lift_Y]
  exact h

theorem four_kernel_lift (len : Fintype.card I = 21)
    (cap : ∀ g : Alg (RatFunc K) I, WPlanes g) (allY : EveryY (RatFunc K) I)
    (holes : p.ZY.ncard = 4) (dark2 : 2 ≤ (p.ZX ∩ p.ZY).ncard)
    (e : (p.extend (algebraMap K (RatFunc K))).Frame) :
    finrank (RatFunc K) ((p.extend (algebraMap K (RatFunc K))).onSet e p.ZY) = 1 := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  have h := (p.extend (algebraMap K (RatFunc K))).four_kernel e len
    (by rw [p.lift_Y, holes]) (by rw [p.lift_X, p.lift_Y]; exact dark2) (cap _) allY
  rwa [p.lift_Y] at h

end Pair
end Kernel21.D0