import R21.BA

set_option autoImplicit false

open Matrix Module
open scoped BigOperators
namespace R21.GSix

abbrev Vec (K : Type*) := Fin 3 → K

variable {K : Type*} [Field K]

def test (W : Mat K) (e s : Vec K) : K :=
  Matrix.trace (W * Matrix.vecMulVec e s)

theorem test_transpose (W : Mat K) (e s : Vec K) :
    test Wᵀ s e = test W e s := by
  have h : (Matrix.vecMulVec e s)ᵀ = Matrix.vecMulVec s e := by
    ext i j
    change e j * s i = s i * e j
    exact mul_comm _ _
  have flip := Matrix.trace_transpose_mul W (Matrix.vecMulVec e s)
  simpa only [test, h] using flip

/-- The scalar G8 identities on the four physical outer-product tests.
    Ordinary groups are indexed by their matched coordinate on axis zero. -/
def MixedRead (e s : Fin 2 → Vec K) (W : Fin 2 → Fin 3 → Mat K)
    (Wstar : Mat K) (alpha : Fin 3 → Vec K →ₗ[K] K)
    (v : Fin 2 → Fin 3 → Vec K) (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K)
    (f : Fin 2 → Vec K →ₗ[K] K) (z : Fin 3 → Fin 2 → K)
    (g : Fin 3 → K) : Prop :=
  ∀ (h : Fin 3) (j l m : Fin 2) (y : Vec K),
    (if l = j then z h m * alpha h y else 0) =
      z h j * (∑ k : Fin 3, u j k y * alpha h (v j k) * test (W j k) (e l) (s m)) +
      f j y * (g h * test Wstar (e l) (s m))

theorem mixed_axis_zero
    (e s : Fin 2 → Vec K) (W : Fin 2 → Fin 3 → Mat K) (Wstar : Mat K)
    (alpha : Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Basis (Fin 3) K (Vec K))
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (f : Fin 2 → Vec K →ₗ[K] K)
    (z : Fin 3 → Fin 2 → K) (g : Fin 3 → K)
    (hread : MixedRead e s W Wstar alpha (fun j k => v j k) u f z g)
    (hmatch : ∀ h k : Fin 3, k ≠ h → alpha h (v 0 k) = 0)
    (hdiag : ∀ h : Fin 3, alpha h (v 0 h) ≠ 0)
    (hdual : ∀ k t : Fin 3, u 0 k (v 0 t) = if k = t then 1 else 0)
    (hz : ∀ h : Fin 3, ∃ m : Fin 2, z h m ≠ 0)
    (hf : f 0 ≠ 0) :
    ∃ t : Fin 3, ∀ h : Fin 3, h ≠ t →
      test (W 0 h) (e 0) (s 1) ≠ 0 ∧ test (W 0 h) (e 1) (s 0) = 0 := by
  classical
  have evaluate (h t : Fin 3) (l m : Fin 2) :
      (if l = 0 then z h m * alpha h (v 0 t) else 0) =
        z h 0 * (alpha h (v 0 t) * test (W 0 t) (e l) (s m)) +
        f 0 (v 0 t) * (g h * test Wstar (e l) (s m)) := by
    simpa [hdual, ite_mul] using hread h 0 l m (v 0 t)
  have finish (h : Fin 3)
      (hextra : ∀ l m : Fin 2, g h * test Wstar (e l) (s m) = 0) :
      test (W 0 h) (e 0) (s 1) ≠ 0 ∧ test (W 0 h) (e 1) (s 0) = 0 := by
    have main (l m : Fin 2) := hread h l l m (v 0 h)
    have hzaxis (j : Fin 2) : z h j ≠ 0 := by
      intro hzero
      obtain ⟨m, hm⟩ := hz h
      have hh := main j m
      simp only [ite_eq_left rfl, hzero, zero_mul, hextra, mul_zero, add_zero] at hh
      exact (mul_ne_zero hm (hdiag h)) hh
    have hn := evaluate h h 0 1
    have ho := evaluate h h 1 0
    simp only [ite_eq_left rfl, hextra, mul_zero, add_zero] at hn
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_eq_right h01, hextra, mul_zero, add_zero] at ho
    constructor
    · intro hzero
      rw [hzero, mul_zero, mul_zero] at hn
      exact (mul_ne_zero (hzaxis 1) (hdiag h)) hn
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp ho.symm).resolve_left (hzaxis 0))).resolve_left (hdiag h)
  have hex : ∃ t : Fin 3, f 0 (v 0 t) ≠ 0 := by
    by_contra! h
    apply hf
    apply (v 0).ext
    intro t
    simpa using h t
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, fun h hht => finish h fun l m => ?_⟩
  have hh := evaluate h t l m
  have hzleft : (if l = 0 then z h m * alpha h (v 0 t) else 0) = 0 := by
    simp [hmatch h t (Ne.symm hht)]
  rw [hzleft, hmatch h t (Ne.symm hht), zero_mul, mul_zero, zero_add] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left ht

theorem mixed_conflict (e s : Fin 2 → Vec K) (W : Fin 2 → Fin 3 → Mat K)
    (Wstar : Mat K)
    (alpha alphaR : Fin 3 → Vec K →ₗ[K] K)
    (v vR : Fin 2 → Basis (Fin 3) K (Vec K))
    (u uR : Fin 2 → Fin 3 → Vec K →ₗ[K] K)
    (f fR : Fin 2 → Vec K →ₗ[K] K)
    (z zR : Fin 3 → Fin 2 → K) (g gR : Fin 3 → K)
    (hread : MixedRead e s W Wstar alpha (fun j k => v j k) u f z g)
    (hreadR : MixedRead s e (fun j k => (W j k)ᵀ) Wstarᵀ alphaR (fun j k => vR j k) uR fR zR gR)
    (hmatch : ∀ h k : Fin 3, k ≠ h → alpha h (v 0 k) = 0)
    (hmatchR : ∀ h k : Fin 3, k ≠ h → alphaR h (vR 0 k) = 0)
    (hdiag : ∀ h : Fin 3, alpha h (v 0 h) ≠ 0)
    (hdiagR : ∀ h : Fin 3, alphaR h (vR 0 h) ≠ 0)
    (hdual : ∀ k t : Fin 3, u 0 k (v 0 t) = if k = t then 1 else 0)
    (hdualR : ∀ k t : Fin 3, uR 0 k (vR 0 t) = if k = t then 1 else 0)
    (hz : ∀ h : Fin 3, ∃ m : Fin 2, z h m ≠ 0)
    (hzR : ∀ h : Fin 3, ∃ m : Fin 2, zR h m ≠ 0)
    (hf : f 0 ≠ 0) (hfR : fR 0 ≠ 0) : False := by
  obtain ⟨t, ht⟩ := mixed_axis_zero e s W Wstar alpha v u f z g hread hmatch hdiag hdual hz hf
  obtain ⟨tR, htR⟩ := mixed_axis_zero s e (fun j k => (W j k)ᵀ) Wstarᵀ
    alphaR vR uR fR zR gR hreadR hmatchR hdiagR hdualR hzR hfR
  have he : ∃ h : Fin 3, h ≠ t ∧ h ≠ tR := by
    fin_cases t <;> fin_cases tR <;>
      first | exact ⟨0, by decide, by decide⟩
            | exact ⟨1, by decide, by decide⟩
            | exact ⟨2, by decide, by decide⟩
  obtain ⟨h, hh, hhR⟩ := he
  apply (ht h hh).1
  simpa only [test_transpose] using (htR h hhR).2

/-- A clean axis has no common-error term. The coefficient of its
    k-th summand may depend on the ordinary functional h. -/
def CleanRead (e s : Fin 2 → Vec K) (W : Fin 3 → Mat K) (j : Fin 2)
    (alpha : Fin 3 → Vec K →ₗ[K] K) (u : Fin 3 → Vec K →ₗ[K] K)
    (z : Fin 3 → Fin 2 → K) (a : Fin 3 → Fin 3 → K) : Prop :=
  ∀ (h : Fin 3) (l m : Fin 2) (y : Vec K),
    (if l = j then z h m * alpha h y else 0) =
       z h j * (∑ k : Fin 3, u k y * a h k * test (W k) (e l) (s m))

theorem clean_nonzero (e s : Fin 2 → Vec K) (W : Fin 3 → Mat K) (j : Fin 2)
    (alpha : Fin 3 → Vec K →ₗ[K] K) (u : Fin 3 → Vec K →ₗ[K] K)
    (z : Fin 3 → Fin 2 → K) (a : Fin 3 → Fin 3 → K)
    (hread : CleanRead e s W j alpha u z a)
    (ha : ∀ h : Fin 3, ∃ y, alpha h y ≠ 0)
    (hz : ∀ h : Fin 3, ∃ m : Fin 2, z h m ≠ 0) :
    ∀ h : Fin 3, z h j ≠ 0 := by
  intro h hzero
  obtain ⟨m, hm⟩ := hz h
  obtain ⟨y, hy⟩ := ha h
  have ht := hread h j m y
  simp only [ite_eq_left rfl, hzero, zero_mul] at ht
  exact (mul_ne_zero hm hy) ht

theorem triangular_conflict
    (e s : Fin 2 → Vec K) (W Wtwo : Fin 3 → Mat K) (Wstar : Mat K)
    (alpha alphaR : Fin 3 → Vec K →ₗ[K] K)
    (u2 uR : Fin 3 → Vec K →ₗ[K] K) (vR : Fin 3 → Vec K)
    (z zR : Fin 3 → Fin 2 → K) (a aR : Fin 3 → Fin 3 → K)
    (f : Vec K →ₗ[K] K) (g : Fin 3 → K)
    (b : Fin 3 → Fin 3 → K) (u1 : Fin 3 → Vec K →ₗ[K] K)
    (hread2 : CleanRead e s Wtwo 1 alpha u2 z a)
    (hreadR : CleanRead s e (fun k => (W k)ᵀ) 0 alphaR uR zR aR)
    (hread1 : ∀ (h : Fin 3) (y : Vec K),
      z h 1 * alpha h y =
        (∑ k : Fin 3, u1 k y * b h k * test (W k) (e 0) (s 1)) +
        f y * (g h * test Wstar (e 0) (s 1)))
    (hdualR : ∀ k t : Fin 3, uR k (vR t) = if k = t then 1 else 0)
    (haR : ∀ k : Fin 3, aR k k ≠ 0)
    (hdiagR : ∀ h : Fin 3, ∃ y, alphaR h y ≠ 0)
    (hz : ∀ h : Fin 3, ∃ m : Fin 2, z h m ≠ 0)
    (hzR : ∀ h : Fin 3, ∃ m : Fin 2, zR h m ≠ 0)
    (hli : LinearIndependent K alpha) : False := by
  classical
  have ha (h : Fin 3) : ∃ y, alpha h y ≠ 0 := by
    by_contra! he
    apply hli.ne_zero h
    apply LinearMap.ext; intro y
    simpa using he y
  have hz2 := clean_nonzero e s Wtwo 1 alpha u2 z a hread2 ha hz
  have hzR0 := clean_nonzero s e (fun k => (W k)ᵀ) 0 alphaR uR zR aR hreadR hdiagR hzR
  have hcancel (k : Fin 3) : test (W k) (e 0) (s 1) = 0 := by
    have ht := hreadR k 1 0 (vR k)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_eq_right h10, hdualR] at ht
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, test_transpose] at ht
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (hzR0 k))).resolve_left (haR k)
  have hparallel (h : Fin 3) :
      (g h * test Wstar (e 0) (s 1)) • f = z h 1 • alpha h := by
    apply LinearMap.ext; intro y
    have ht := hread1 h y
    simp only [hcancel, mul_zero, Finset.sum_const_zero, zero_add] at ht
    simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm] using ht.symm
  let c (h : Fin 3) := g h * test Wstar (e 0) (s 1)
  have hall (h : Fin 3) : c h • f = z h 1 • alpha h := hparallel h
  have hc (h : Fin 3) : c h ≠ 0 := by
    intro hzero
    obtain ⟨y, hy⟩ := ha h
    have ht := DFunLike.congr_fun (hall h) y
    change c h * f y = z h 1 * alpha h y at ht
    rw [hzero, zero_mul] at ht
    exact (mul_ne_zero (hz2 h) hy) ht.symm
  have hscale : alpha 0 = ((c 0 * z 1 1) / (c 1 * z 0 1)) • alpha 1 := by
    have hs := congrArg (fun x : Vec K →ₗ[K] K => c 0 • x) (hall 1)
    rw [smul_comm (c 0) (c 1), hall 0] at hs
    rw [smul_smul, smul_smul] at hs
    have hs' := congrArg (fun x : Vec K →ₗ[K] K => (c 1 * z 0 1)⁻¹ • x) hs
    simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero (hc 1) (hz2 0)), one_smul,
      div_eq_mul_inv, mul_comm (c 1 * z 0 1)⁻¹] using hs'
  apply linearIndependent_iff_notMem_span.mp hli 0
  rw [hscale]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨1, by simp, rfl⟩

#print axioms mixed_conflict
#print axioms triangular_conflict
end R21.GSix
