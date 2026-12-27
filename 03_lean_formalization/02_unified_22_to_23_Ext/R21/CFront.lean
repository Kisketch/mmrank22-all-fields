import R21.CBoth

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def TwoAxes (X : Fin 5 → Mat K) : Prop :=
  LinearIndependent K X ∧ ∃ (s t : Fin 10) (b a : Fin 3),
    (∀ k, Outside s k → ∀ d, X k d b = 0) ∧
    (∀ k, Outside (opposite t) k → ∀ d, X k a d = 0) ∧
    2 ≤ finrank K (axisImage X b) ∧
    2 ≤ finrank K (axisImage (fun k => (X k)ᵀ) a)

theorem SliceCover.twoAxes_bound (h : SliceCover U V W D J)
    (hc : J.card = 13) (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D) (ha : TwoAxes X) :
    (koszul X).rank ≤ 24 := by
  obtain ⟨hx,s,t,b,a,hz,hw,hp,hq⟩ := ha
  have ht : LinearIndependent K (fun k => (X k)ᵀ) := by
    let e := Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
    exact hx.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  exact h.rank_le_24 hc X hX s t b a hz hw (offSpace_three X hx s) hp
    (offSpace_three _ ht (opposite t)) hq

def AxisCertificate (E : Submodule K (Mat K)) : Prop :=
  ∃ (P Q : (Mat K)ˣ) (X : Fin 5 → Mat K),
    (∀ k, (P : Mat K) * X k * (Q : Mat K) ∈ sliceSpace E) ∧
    (27 ≤ (koszul X).rank ∨ (25 ≤ (koszul X).rank ∧ TwoAxes X))

theorem Exact21.axisCapacity (h : Exact21 U V W) (E : Submodule K (Mat K))
    (ha : AxisCertificate E) (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 := by
  by_contra! hb
  obtain ⟨S,hs,h8⟩ := Finset.exists_subset_card_eq (show 8 ≤ I.card by omega)
  obtain ⟨P,Q,X,hX,hr⟩ := ha
  have hx : ∀ k, X k ∈ pullSpace (sliceSpace E) P Q := hX
  have hc : Sᶜ.card = 13 := by simp [Finset.card_compl,h8]
  have hh := (h.cover_compl E S (fun i hsi => hi i (hs hsi))).pull P Q
  rcases hr with hr | ⟨hr,ht⟩
  · have hu := (koszul_rank_le_flat X).trans (hh.flat_bound X hx)
    omega
  · have hu := hh.twoAxes_bound hc X hx ht
    omega

def TestedCapacity (U : Terms K) : Prop :=
  ∀ E : Submodule K (Mat K), ModelOrbit E ∨ AxisCertificate E →
    ∀ I : Finset (Fin 21), (∀ i ∈ I, U i ∈ E) → I.card ≤ 7

theorem Exact21.tested (h : Exact21 U V W) : TestedCapacity U := by
  rintro E (hm | ha)
  · exact h.orbitCapacity E hm
  · exact h.axisCapacity E ha

theorem Exact21.sixTested (h : Exact21 U V W) :
    TestedCapacity U ∧ TestedCapacity V ∧ TestedCapacity W ∧
    TestedCapacity (fun i => (U i)ᵀ) ∧ TestedCapacity (fun i => (V i)ᵀ) ∧
    TestedCapacity (fun i => (W i)ᵀ) :=
  ⟨h.tested,h.cyclic.tested,h.cyclic.cyclic.tested,
    h.reflect.cyclic.tested,h.reflect.tested,h.reflect.cyclic.cyclic.tested⟩

end R21
