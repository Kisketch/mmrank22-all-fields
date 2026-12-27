import R21.CSimple

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

def crossRead (T : Submodule K (Mat K)) : T →ₗ[K] (Fin 4 → K) where
  toFun A i := A.val (![0,1,2,2] i) (![2,2,0,1] i)
  map_add' := by intro A B; rfl
  map_smul' := by intro c A; rfl

theorem pull_dim (T : Submodule K (Mat K)) (P Q : (Mat K)ˣ) :
    finrank K (pullSpace T P Q) = finrank K T := by
  let f := changeCoeff Q P
  let g := changeCoeff Q⁻¹ P⁻¹
  have h1 : Function.LeftInverse g f := by
    intro A
    change (↑P⁻¹ : Mat K) * ((P : Mat K) * A * (Q : Mat K)) * (↑Q⁻¹ : Mat K) = _
    rw [← Matrix.mul_assoc (↑P⁻¹ : Mat K), ← Matrix.mul_assoc (↑P⁻¹ : Mat K),
      Units.inv_mul,one_mul,Matrix.mul_assoc,Units.mul_inv,mul_one]
  have h2 : Function.RightInverse g f := by
    intro A
    change (P : Mat K) * ((↑P⁻¹ : Mat K) * A * (↑Q⁻¹ : Mat K)) * (Q : Mat K) = _
    rw [← Matrix.mul_assoc (P : Mat K), ← Matrix.mul_assoc (P : Mat K),
      Units.mul_inv,one_mul,Matrix.mul_assoc,Units.inv_mul,mul_one]
  exact finrank_comap_of_injective_of_le_range f h1.injective T (fun A _ => ⟨g A,h2 A⟩)

theorem edge_of_surjective (hz : ∀ A ∈ T, A 2 2 = 0) (he : Function.Surjective (crossRead T)) :
    EdgeFull T := by
  intro B hb
  obtain ⟨A,hA⟩ := he ![B 0 2,B 1 2,B 2 0,B 2 1]
  refine ⟨A.val,A.property,?_⟩
  intro i j hij
  have h0 : A.val 0 2 = B 0 2 := congrFun hA 0
  have h1 : A.val 1 2 = B 1 2 := congrFun hA 1
  have h2 : A.val 2 0 = B 2 0 := congrFun hA 2
  have h3 : A.val 2 1 = B 2 1 := congrFun hA 3
  have h4 := (hz _ A.property).trans hb.symm
  fin_cases i <;> fin_cases j <;> first | assumption | simp at hij

def Deep (D : Submodule K (Mat K)) : Prop :=
  ∀ P Q : (Mat K)ˣ, (∀ A ∈ pullSpace D P Q, A 2 2 = 0) →
    2 ≤ finrank K (crossRead (pullSpace D P Q)).ker

theorem SliceCover.deep [IsAlgClosed K] (h : SliceCover U V W T J) (hc : J.card = 13)
    (hd : finrank K T = 5) : Deep T := by
  intro P Q hz
  have h5 := (pull_dim T P Q).trans hd
  have hn := (h.pull P Q).no_simple hc h5 hz
  have hr : (crossRead (pullSpace T P Q)).range ≠ ⊤ := fun he =>
    hn (edge_of_surjective hz (LinearMap.range_eq_top.mp he))
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hr)
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hlt
  have he := (crossRead (pullSpace T P Q)).finrank_range_add_finrank_ker
  rw [h5] at he
  omega

def DeepEight (U V W : Terms K) (E : Submodule K (Mat K)) (I : Finset (Fin 21)) : Prop :=
  OpenEight U V W E I ∧ Deep (sliceSpace E)

theorem Exact21.deepEight [IsAlgClosed K] (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (hd : finrank K E = 4)
    (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E) :
    DeepEight U V W E I := by
  obtain ⟨h5,h13,hc⟩ := h.eight_to_thirteen E hd I hi he
  exact ⟨h.openEight E hd I hi he,hc.deep h13 h5⟩

theorem Exact21.cap_iff_no_deep [IsAlgClosed K] (h : Exact21 U V W) :
    CapFour U ↔ ¬ ∃ E I, DeepEight U V W E I := by
  constructor
  · rintro hc ⟨E,I,hr,_⟩
    exact h.cap_iff_no_open.mp hc ⟨E,I,hr⟩
  · intro hn
    apply h.capFour_iff.mpr
    rintro ⟨E,I,hd,hi,he,_⟩
    exact hn ⟨E,I,h.deepEight E hd I hi he⟩

theorem Exact21.cap_of_no_deep (h : Exact21 U V W)
    (hn : ¬ ∃ E I, DeepEight (extendTerms (algebraMap K (AlgebraicClosure K)) U)
      (extendTerms (algebraMap K (AlgebraicClosure K)) V)
      (extendTerms (algebraMap K (AlgebraicClosure K)) W) E I) : CapFour U :=
  CapFour.descend (algebraMap K (AlgebraicClosure K))
    ((h.extend (algebraMap K (AlgebraicClosure K))).cap_iff_no_deep.mpr hn)

end R21
