import R21.PhysicalRead
import R21.PhysicalLift

set_option autoImplicit false

open Matrix Module R21.Split
open scoped Classical BigOperators

namespace R21.Outside

private theorem axis_mul_outer {K : Type*} [Field K] (A : Mat K) (e s : Vec K) :
    A * vecMulVec e s = vecMulVec (A *ᵥ e) s := by
  ext i j
  change (∑ k, A i k * (e k * s j)) = (∑ k, A i k * e k) * s j
  simp only [mul_assoc, Finset.sum_mul]

private theorem axis_outer_ev {K : Type*} [Field K] (p s d : Vec K) :
    evAt d (vecMulVec p s) = (s ⬝ᵥ d) • p := by
  funext i
  change (∑ k, (p i * s k) * d k) = (∑ k, s k * d k) * p i
  rw [mul_comm (∑ k, s k * d k) (p i), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => mul_assoc _ _ _)

noncomputable abbrev axisBlock {K : Type*} [Field K]
    (U V : Terms K) (J : Finset (Fin 21)) (x y₀ : Vec K) (i : J) :=
  ((synth J V).comp (block (alpha J U x y₀) i)).range

noncomputable def axisEv {K : Type*} [Field K]
    (U V : Terms K) (J : Finset (Fin 21)) (x y₀ : Vec K) (i : J) (z : Vec K) :
    axisBlock U V J x y₀ i →ₗ[K] Vec K :=
  (evAt z).domRestrict _

noncomputable def axisTest {K : Type*} [Field K]
    (U V : Terms K) (J : Finset (Fin 21)) (x y₀ : Vec K) (i : J) (z d : Vec K) :
    (axisEv U V J x y₀ i z).ker →ₗ[K] Vec K :=
  ((evAt d).domRestrict (axisBlock U V J x y₀ i)).domRestrict _

/-- An actual localized difference belongs to the evaluation kernel and
    retains the pure-axis and star readings at every other test column. -/
theorem mixed_local_axis_read {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x y₀ : Vec K) (hon : ∀ j : J, form x (U j) y₀ ≠ 0) (i : J)
    (e s : Fin 2 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (Rstar Vstar : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Fin 3 → Vec K)
    (f : Fin 2 → Vec K →ₗ[K] K) (hexp : MixedExpansion U V W J e s R Rstar Vstar u v f)
    (z : Vec K) (hz : ∀ j, s j ⬝ᵥ z = 0) (hstarz : evAt z Vstar = 0)
    (j l m : Fin 2) (y : Vec K)
    (hs : readout J U W x y₀ (vecMulVec (e l) (s m)) ∈
      supportedOn (stableGroup (alpha J U x y₀) i)) :
    ∃ ξ : (axisEv U V J x y₀ i z).ker,
      ∀ d : Vec K, s j ⬝ᵥ d = 0 →
        axisTest U V J x y₀ i z d ξ +
          (f j y * GSix.test Rstar (e l) (s m)) • evAt d Vstar =
          (s m ⬝ᵥ d) • (if l = j then y else 0) := by
  let C : Mat K := vecMulVec (e l) (s m)
  obtain ⟨A, ha, hinside⟩ := hexp j y
  let M : Mat K := A * C - inside U V W J A C
  have heval (d : Vec K) (hd : s j ⬝ᵥ d = 0) :
      evAt d M = (s m ⬝ᵥ d) • (if l = j then y else 0) -
        (f j y * GSix.test Rstar (e l) (s m)) • evAt d Vstar := by
    change evAt d (A * C - inside U V W J A C) = _
    rw [map_sub, hinside C, map_add, map_sum, map_smul]
    simp only [map_smul, axis_outer_ev, hd, zero_smul, smul_zero,
      Finset.sum_const_zero, zero_add]
    have hleft : A * C = vecMulVec (if l = j then y else 0) (s m) := by
      rw [show C = vecMulVec (e l) (s m) from rfl, axis_mul_outer, ha]
    simp only [hleft, axis_outer_ev, GSix.test, C]
  have hMmem : M ∈ axisBlock U V J x y₀ i :=
    localized_difference U V W h J x y₀ hon i C hs A
  have hMker : (⟨M, hMmem⟩ : axisBlock U V J x y₀ i) ∈
      (axisEv U V J x y₀ i z).ker := by
    rw [LinearMap.mem_ker]
    change evAt z M = 0
    rw [heval z (hz j), hz m, hstarz, zero_smul, smul_zero, sub_zero]
  refine ⟨⟨⟨M, hMmem⟩, hMker⟩, fun d hd => ?_⟩
  change evAt d M + _ = _
  rw [heval d hd, sub_add_cancel]

/-- The two crossed representatives produce all three saturation relations.
    Both reads of the first representative use the same star coefficient. -/
theorem mixed_local_off_diagonal {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x y₀ : Vec K) (hon : ∀ j : J, form x (U j) y₀ ≠ 0) (i : J)
    (e s d r : Fin 2 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (Rstar Vstar : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Fin 3 → Vec K)
    (f : Fin 2 → Vec K →ₗ[K] K) (hexp : MixedExpansion U V W J e s R Rstar Vstar u v f)
    (hstar : Vstar = vecMulVec (r 0) (s 0) + vecMulVec (r 1) (s 1))
    (hdual : ∀ a b : Fin 2, s a ⬝ᵥ d b = if a = b then 1 else 0)
    (hf : f 1 ≠ 0) (z : Vec K) (hz : ∀ j, s j ⬝ᵥ z = 0)
    (hC1 : readout J U W x y₀ (vecMulVec (e 0) (s 1)) ∈
      supportedOn (stableGroup (alpha J U x y₀) i))
    (hC2 : readout J U W x y₀ (vecMulVec (e 1) (s 0)) ∈
      supportedOn (stableGroup (alpha J U x y₀) i)) :
    OffDiagonal (K := K) (E := (axisEv U V J x y₀ i z).ker) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 := Ne.symm h01
  have hstarz : evAt z Vstar = 0 := by
    rw [hstar, map_add, axis_outer_ev, axis_outer_ev, hz 0, hz 1, zero_smul, zero_smul, add_zero]
  have hd01 : s 0 ⬝ᵥ d 1 = 0 := by simpa only [ite_eq_right h01] using hdual 0 1
  have hd10 : s 1 ⬝ᵥ d 0 = 0 := by simpa only [if_neg h10] using hdual 1 0
  have hd00 : s 0 ⬝ᵥ d 0 = 1 := by simpa using hdual 0 0
  have hd11 : s 1 ⬝ᵥ d 1 = 1 := by simpa using hdual 1 1
  have hst0 : evAt (d 0) Vstar = r 0 := by
    rw [hstar, map_add, axis_outer_ev, axis_outer_ev, hd00, hd10, one_smul, zero_smul, add_zero]
  have hst1 : evAt (d 1) Vstar = r 1 := by
    rw [hstar, map_add, axis_outer_ev, axis_outer_ev, hd01, hd11, zero_smul, one_smul, zero_add]
  let m := GSix.test Rstar (e 0) (s 1)
  have hneg : -f 1 ≠ 0 := by
    intro hzero
    exact hf (neg_eq_zero.mp hzero)
  refine Or.inr ⟨axisTest U V J x y₀ i z (d 0), axisTest U V J x y₀ i z (d 1),
    r 0, r 1, m, f 0, -f 1, hneg, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨ξ, hξ⟩ := mixed_local_axis_read U V W h J x y₀ hon i e s R Rstar Vstar
      u v f hexp z hz hstarz 0 0 1 y hC1
    have he := hξ (d 1) hd01
    simp only [ite_true, hd11, one_smul, hst1] at he
    exact ⟨ξ, by simpa only [m, mul_comm m (f 0 y)] using he.symm⟩
  · intro y
    obtain ⟨ξ, hξ⟩ := mixed_local_axis_read U V W h J x y₀ hon i e s R Rstar Vstar
      u v f hexp z hz hstarz 1 0 1 y hC1
    have he := hξ (d 0) hd10
    simp only [ite_eq_right h01, smul_zero, hst0] at he
    refine ⟨ξ, ?_⟩
    rw [LinearMap.neg_apply, mul_neg, neg_smul]
    simpa only [m, mul_comm m (f 1 y)] using eq_neg_of_add_eq_zero_left he
  · intro y
    obtain ⟨ξ, hξ⟩ := mixed_local_axis_read U V W h J x y₀ hon i e s R Rstar Vstar
      u v f hexp z hz hstarz 1 1 0 y hC2
    have he := hξ (d 0) hd10
    simp only [ite_true, hd00, one_smul, hst0] at he
    exact ⟨ξ, f 1 y * GSix.test Rstar (e 1) (s 0), he.symm⟩

#print axioms mixed_local_axis_read
#print axioms mixed_local_off_diagonal

end R21.Outside
