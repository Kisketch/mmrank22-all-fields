import R21.PairedRead

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical

namespace R21.Outside

-- Both outputs use the same coefficients from the localized trace readout.
theorem lifted_pair_reads {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x y₀ : Vec K) (hon : ∀ j : J, form x (U j) y₀ ≠ 0) (i : J)
    (z₀ : Vec K) (hoff : ∀ j ∉ J, V j *ᵥ z₀ = 0)
    (z : D →ₗ[K] (K × K)) (C : D →ₗ[K] Mat K)
    (hs : ∀ d, readout J U W x y₀ (C d) ∈
      supportedOn (stableGroup (alpha J U x y₀) i))
    (p q : Vec K) (hcol : ∀ d, C d *ᵥ z₀ = (z d).1 • p + (z d).2 • q)
    (hpair : ∀ y w : Vec K, ∃ A : Mat K, A *ᵥ p = y ∧ A *ᵥ q = w) :
    Function.Surjective z →
      ∃ r s : (Fin (stableGroup (alpha J U x y₀) i).card → K) →ₗ[K] Vec K,
        ∀ y w, ∃ c, r c = y ∧ s c = w := by
  intro hz
  obtain ⟨d₁, hd₁⟩ := hz ((1 : K), (0 : K))
  obtain ⟨d₂, hd₂⟩ := hz ((0 : K), (1 : K))
  have hp : C d₁ *ᵥ z₀ = p := by rw [hcol, hd₁]; simp
  have hq : C d₂ *ᵥ z₀ = q := by rw [hcol, hd₂]; simp
  let a := alpha J U x y₀
  let g := stableGroup a i
  let S := supportedOn (K := K) g
  have hS : finrank K S = g.card := support_dim g
  let e : (Fin g.card → K) ≃ₗ[K] S :=
    (Module.finBasisOfFinrankEq K S hS).equivFun.symm
  refine ⟨((weightedOutput J V W (C d₁) z₀).domRestrict S).comp e.toLinearMap,
    ((weightedOutput J V W (C d₂) z₀).domRestrict S).comp e.toLinearMap, ?_⟩
  intro y w
  obtain ⟨A, hy, hw⟩ := hpair y w
  let k : J → K := fun j => Matrix.trace (U j * A)
  have hk : cut a ⊤ i k ∈ S := by
    intro j hj
    rw [stable_cut_apply, ite_eq_right hj]
  let v : S := ⟨cut a ⊤ i k, hk⟩
  refine ⟨e.symm v, ?_, ?_⟩
  · change weightedOutput J V W (C d₁) z₀ (e (e.symm v)).val = y
    rw [e.apply_symm_apply v]
    exact (paired_identity U V W h J x y₀ hon i (C d₁) z₀ hoff (hs d₁) A).trans
      (by rwa [hp])
  · change weightedOutput J V W (C d₂) z₀ (e (e.symm v)).val = w
    rw [e.apply_symm_apply v]
    exact (paired_identity U V W h J x y₀ hon i (C d₂) z₀ hoff (hs d₂) A).trans
      (by rwa [hq])

theorem lifted_pair_reads_of_section {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x y₀ : Vec K) (hon : ∀ j : J, form x (U j) y₀ ≠ 0) (i : J)
    (z₀ : Vec K) (hoff : ∀ j ∉ J, V j *ᵥ z₀ = 0)
    (D : Submodule K (J → K)) (hD : D ≤ supportedOn (stableGroup (alpha J U x y₀) i))
    (z : D →ₗ[K] (K × K)) (C : D →ₗ[K] Mat K)
    (hsection : ∀ d : D, readout J U W x y₀ (C d) = (d : J → K))
    (p q : Vec K) (hcol : ∀ d, C d *ᵥ z₀ = (z d).1 • p + (z d).2 • q)
    (hpair : ∀ y w : Vec K, ∃ A : Mat K, A *ᵥ p = y ∧ A *ᵥ q = w) :
    Function.Surjective z →
      ∃ r s : (Fin (stableGroup (alpha J U x y₀) i).card → K) →ₗ[K] Vec K,
        ∀ y w, ∃ c, r c = y ∧ s c = w := by
  refine lifted_pair_reads U V W h J x y₀ hon i z₀ hoff z C ?_ p q hcol hpair
  intro d
  rw [hsection]
  exact hD d.property

#print axioms lifted_pair_reads
#print axioms lifted_pair_reads_of_section
end R21.Outside