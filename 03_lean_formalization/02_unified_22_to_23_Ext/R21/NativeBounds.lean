import R21.Tests
import R21.PlaneLink
set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

theorem normalize_actual {K : Type*} [Field K] [Infinite K] (U : Terms K)
    (J : Finset (Fin 21)) (x : Vec K) (hJ : ∀ j : J, x ᵥ* U j ≠ 0) :
    ∃ y₀ : Vec K, ∀ j : J, form x (U j) y₀ ≠ 0 := by
  let a : J → Dual K (Vec K) := fun j => form x (U j)
  have h (j : J) : ∃ y ∈ (⊤ : Submodule K (Vec K)), a j y ≠ 0 := by
    obtain ⟨t,ht⟩ := Function.ne_iff.mp (hJ j)
    refine ⟨Pi.single t (1 : K),Submodule.mem_top, ?_⟩
    change (x ᵥ* U j) ⬝ᵥ Pi.single t (1 : K) ≠ 0
    simpa [dotProduct,Pi.single_apply,mul_ite] using ht
  obtain ⟨y,_,hy⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ a h
  exact ⟨y,hy⟩

theorem physical_local_bounds {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x : Vec K) (hx : x ≠ 0) (hJ : ∀ j, j ∈ J ↔ x ᵥ* U j ≠ 0)
    (hseven : Jᶜ.card = 7)
    (C : Fin 2 → Mat K) (hli : LinearIndependent K C)
    (hs : ∀ b, ∀ j : J, Matrix.trace (W j * C b) = 0)
    (hlocal : ∀ y₀ : Vec K, (∀ j : J, form x (U j) y₀ ≠ 0) →
      let a := alpha J U x y₀
      let L := (readout J U W x y₀).comp (rows x).ker.subtype
      ∀ i, let l := finrank K ↥(L.range ⊓ supportedOn (stableGroup a i))
           l ≤ 1 ∧ (0 < l → 3 ≤ finrank K ((synth J V).comp (block a i)).range)) :
    LocalBounds U V W J x := by
  have hj : J.card = 14 := by
    rw [Finset.card_compl,Fintype.card_fin] at hseven
    omega
  obtain ⟨y₀,hon⟩ := normalize_actual U J x (fun j => (hJ j).mp j.property)
  have hoff : ∀ i ∉ J, x ᵥ* U i = 0 := fun i hi => by
    by_contra he
    exact hi ((hJ i).mpr he)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let z := (Pi.single i (x i)⁻¹ : Vec K)
  have hz : x ⬝ᵥ z = 1 := by
    change x i ≠ 0 at hi
    simp [z,dotProduct,Pi.single_apply,mul_ite,hi]
  exact bounds_of_reads U V W h J x z y₀ hz hoff hon hj
    (rank_of_two_tests U V W h J x y₀ hoff hon hj C hli hs)
    (fun i => (hlocal y₀ hon i).1) (fun i => (hlocal y₀ hon i).2)

#print axioms physical_local_bounds
end R21.Outside
