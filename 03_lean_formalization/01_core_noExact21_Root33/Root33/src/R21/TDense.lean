import R21.TSingle
set_option autoImplicit false
set_option maxHeartbeats 720000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K}

def StableInput (d : Alg21 K) (η : ProfileCol K)
    (u : Fin 21 → Kˣ) (J : (Mat K)ˣ) (a y h f : ProfileCol K) : Prop :=
  ∃ (c : (d.rescale u).NormalizedHyperplaneCore) (b : PhysicalAtom d)
      (z : second (d.rescale u) η) (A B : Module.End K (PlaneV y)),
    let e := d.rescale u
    c.F = coordinateHyperplane η ∧ profile e η = (2,4,1) ∧
    a ≠ 0 ∧ y ≠ 0 ∧ y ⬝ᵥ a ≠ 0 ∧ z ≠ 0 ∧
    PairEq e η J a y h f z.val ∧ B ≠ 0 ∧
    (∀ v, OneRead e η J a h f v.val (A v).val (B v).val) ∧
    (∀ C : Mat K, C ∈ envelope e η ↔
      (C * J.val).IsSymm ∧ (C * J.val) *ᵥ a ∈ Submodule.span K {y}) ∧
    a ⬝ᵥ b.first = 0 ∧ b.last ⬝ᵥ (J.val *ᵥ a) = 0 ∧
    b.support = {i | e.U i *ᵥ η ∈ Submodule.span K {b.first}} ∧
    b.support = {i | e.U i ∈ fixedColumnSpace (Q := Fin 3) b.first} ∧
    LinearIndependent K (e.toCoefficients.physicalContraction η) ∧
    e.toCoefficients.alphaOn c.F * e.toCoefficients.betaInto c.F =
      coordinateOrthogonal e.toCoefficients.gamma.range ∧
    perp e η = bandB e η ∧
    ∀ r : PhysicalAtom d.rotate, h ⬝ᵥ r.first = 0 →
      ∃ i ∈ r.support, i ∉ b.support ∧ d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧
        d.U i *ᵥ η ∈ Submodule.span K {y} ∧
        (∃ k : K, k ≠ 0 ∧ d.W i = vecMulVec (k • (J.val *ᵥ a)) r.last) ∧
        ∀ j ∈ r.support, d.V j *ᵥ (J.val *ᵥ a) ≠ 0 → j = i

theorem stable {η : ProfileCol K} (hn : η ≠ 0) (hg : W72Generic d η) (hr : Rich d η) :
    ∃ u J a y h f, StableInput d η u J a y h f := by
  obtain ⟨u,c,J,a,y,h,f,b,z,A,B,hf,ht,ha,hy,hs,hz,hp,hB,ho,he,hap,hbx,h1,h2,h3,h4⟩ := hr
  have haxis : AxisForm (d.rescale u) η J a y := fun C hc => (he C).mp hc
  exact ⟨u,J,a,y,h,f,c,b,z,A,B,hf,ht,ha,hy,hs,hz,hp,hB,ho,he,hap,hbx,h1,h2,h3,h4,
    perp_eq hn c hf ht J a y ha hy hs haxis,
    fun r => single_original η hn hg u ht J a y h f z.val ha hy hs haxis hp b r hap hbx⟩

def Dense (P : ProfileCol K → Prop) : Prop :=
  ∀ p : MvPolynomial (Fin 3) K, p ≠ 0 → ∃ η, OpenAt p η ∧ P η

theorem dense_finite {I : Type*} [Finite I] {P : I → ProfileCol K → Prop}
    (hd : Dense (fun η => ∃ i, P i η)) : ∃ i, Dense (P i) := by
  letI : Fintype I := Fintype.ofFinite I
  by_contra! hn
  have hex (i : I) : ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, OpenAt p η → ¬ P i η := by
    have h := hn i
    unfold Dense at h
    push Not at h
    exact h
  choose p hp hh using hex
  obtain ⟨η,hη,i,hi⟩ := hd (∏ i, p i) (Finset.prod_ne_zero_iff.mpr (by simpa using hp))
  unfold OpenAt at hη
  rw [map_prod] at hη
  exact hh i η (Finset.prod_ne_zero_iff.mp hη i (Finset.mem_univ i)) hi

theorem dense_or {P Q : ProfileCol K → Prop} (h : Dense (fun η => P η ∨ Q η)) :
    Dense P ∨ Dense Q := by
  by_cases hp : Dense P
  · exact Or.inl hp
  right
  unfold Dense at hp
  push Not at hp
  obtain ⟨p,hp,hno⟩ := hp
  intro q hq
  obtain ⟨η,he,hor⟩ := h (p*q) (mul_ne_zero hp hq)
  unfold OpenAt at he
  rw [map_mul] at he
  exact ⟨η,right_ne_zero_of_mul he,hor.resolve_left (hno η (left_ne_zero_of_mul he))⟩

theorem dense_poly {P : ProfileCol K → Prop} (h : Dense P) (p : MvPolynomial (Fin 3) K)
    (hp : ∀ η, P η → MvPolynomial.eval η p = 0) : p = 0 := by
  by_contra hn
  obtain ⟨η,he,hη⟩ := h p hn
  exact he (hp η hη)

#print axioms stable
#print axioms dense_finite
#print axioms dense_poly
end R21.Joint
