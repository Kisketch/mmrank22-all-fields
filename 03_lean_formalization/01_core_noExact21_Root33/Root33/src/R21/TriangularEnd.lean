import R21.Clean
set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem parallel_impossible {K I : Type*} [Field K] [Fintype I] (a : I → Vec K →ₗ[K] K)
    (hcard : Fintype.card I = 3) (hs : Function.Surjective (fun y => fun i => a i y))
    (f : Vec K →ₗ[K] K) (b c : I → K) (hb : ∀ i, b i ≠ 0)
    (h : ∀ i y, b i * a i y = f y * c i) : False := by
  let d := (Fintype.equivFinOfCardEq hcard).symm
  let i := d 0
  let j := d 1
  have hij : i ≠ j := fun he => (by decide : (0 : Fin 3) ≠ 1) (d.injective he)
  obtain ⟨y,hy⟩ := hs (Pi.single i 1)
  obtain ⟨z,hz⟩ := hs (Pi.single j 1)
  have hyi : a i y = 1 := by simpa using congrFun hy i
  have hyj : a j y = 0 := by simpa [Ne.symm hij] using congrFun hy j
  have hzj : a j z = 1 := by simpa using congrFun hz j
  have hf : f y ≠ 0 := by
    intro hzero
    have hh := h i y
    rw [hyi,mul_one,hzero,zero_mul] at hh
    exact hb i hh
  have hc : c j ≠ 0 := by
    intro hzero
    have hh := h j z
    rw [hzj,mul_one,hzero,mul_zero] at hh
    exact hb j hh
  have hh := h j y
  rw [hyj,mul_zero] at hh
  exact mul_ne_zero hf hc hh.symm

set_option maxHeartbeats 800000 in
theorem triangular_excluded {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x x' p q r s : Vec K)
    (hp : x ⬝ᵥ p = 0) (hq : x ⬝ᵥ q = 0) (hr : x' ⬝ᵥ r = 0) (hs : x' ⬝ᵥ s = 0)
    (R S : Fin 3 → Mat K) (u u' : Fin 3 → Vec K →ₗ[K] K)
    (v v' : Basis (Fin 3) K (Vec K))
    (hd : ∀ k t, u k (v t) = if k = t then 1 else 0)
    (hd' : ∀ k t, u' k (v' t) = if k = t then 1 else 0)
    (hb : LocalBounds U V W J x)
    (hb' : LocalBounds (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ) J x')
    (hc : CleanExpansion U V W J q p s S u v)
    (hc' : CleanExpansion (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ)
      J r s p (fun k => (R k)ᵀ) u' v')
    (d : Fin 3 → Vec K →ₗ[K] K) (D : Fin 3 → Mat K) (f : Vec K →ₗ[K] K) (M : Mat K)
    (hfirst : ∀ y, ∃ A : Mat K, A *ᵥ p = y ∧
      inside U V W J A (vecMulVec p s) =
        (∑ k, (d k y * GSix.test (R k) p s) • D k) + f y • M) : False := by
  obtain ⟨hkill,_⟩ := clean_structure _ _ _ h.reflect J x' r s p
    hr hs (fun k => (R k)ᵀ) u' v' hd' hc' hb'
  have hz (k : Fin 3) : GSix.test (R k) p s = 0 := by
    simpa only [GSix.test_transpose] using hkill k p
  obtain ⟨_,O,a,Z,hn,hsurj,hne,hcoord,hw⟩ :=
    clean_structure U V W h J x q p s hq hp S u v hd hc hb
  apply parallel_impossible a (by rw [Fintype.card_coe,hn]) hsurj f
    (fun i => s ⬝ᵥ Z i) (fun i => probe (a i) (Z i) M) hne
  intro i y
  obtain ⟨A,ha,hA⟩ := hfirst y
  have hread := read_outer U V W h J i.val (a i) (Z i) x (hcoord i) (hw i) A p s hp
  rw [ha,hA] at hread
  simpa only [hz,mul_zero,zero_smul,Finset.sum_const_zero,zero_add,map_smul,smul_eq_mul]
    using hread

#print axioms triangular_excluded
end R21.Outside
