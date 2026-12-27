import R21.CConicPlane

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u v
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {L : Type v} [Field L]

theorem HasConic.extend {E : Submodule K (Mat K)} (hc : HasConic E)
    (f : K →+* L) (F : Submodule L (Mat L)) (hf : ∀ A ∈ E, A.map f ∈ F) : HasConic F := by
  obtain ⟨P,Q,hm⟩ := hc
  let g : Mat K →+* Mat L := f.mapMatrix
  let P' := Units.map g.toMonoidHom P
  let Q' := Units.map g.toMonoidHom Q
  refine ⟨P',Q',?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have he : conicBasis K i ∈ conicSpace K := Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨A,ha,hA⟩ := Submodule.mem_map.mp (hm he)
  refine ⟨A.map f,hf A ha,?_⟩
  change g (Q : Mat K) * g A * g (P : Mat K) = conicBasis L i
  change (Q : Mat K) * A * (P : Mat K) = _ at hA
  rw [← map_mul,← map_mul,hA]
  change (conicBasis K i).map f = conicBasis L i
  fin_cases i <;> ext r c <;> simp [conicBasis, Matrix.single_apply]

theorem Exact21.conicCapacity (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hd : finrank K E = 4) (hm : HasConic E)
    (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 := by
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨F,hf,he⟩ := map_space_four f E hd
  exact (h.extend f).no_conic F hf (hm.extend f F he) I (fun i hh => he _ (hi i hh))

def ThickCertificate (E : Submodule K (Mat K)) : Prop :=
  ∃ (P Q : (Mat K)ˣ) (X : Fin 5 → Mat K), ThickA X ∧
    ∀ k, (P : Mat K) * X k * (Q : Mat K) ∈ sliceSpace E

def OpenEight (U V W : Terms K) (E : Submodule K (Mat K)) (I : Finset (Fin 21)) : Prop :=
  LastEight U V W E I ∧ ¬ HasConic E ∧ ¬ ThickCertificate E

theorem Exact21.openEight [IsAlgClosed K] (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hd : finrank K E = 4) (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E) :
    OpenEight U V W E I := by
  refine ⟨h.last_eight E hd I hi he,?_,?_⟩
  · intro hc
    have := h.no_conic E hd hc I he
    omega
  · rintro ⟨P,Q,X,hx,hm⟩
    have := h.thick_capacity E P Q X hx hm I he
    omega

theorem Exact21.cap_iff_no_open [IsAlgClosed K] (h : Exact21 U V W) :
    CapFour U ↔ ¬ ∃ E I, OpenEight U V W E I := by
  constructor
  · rintro hc ⟨E,I,hr,_⟩
    exact h.cap_iff_no_last.mp hc ⟨E,I,hr⟩
  · intro hn
    apply h.capFour_iff.mpr
    rintro ⟨E,I,hd,hi,he,_⟩
    exact hn ⟨E,I,h.openEight E hd I hi he⟩

theorem Exact21.cap_of_no_open (h : Exact21 U V W)
    (hn : ¬ ∃ E I, OpenEight (extendTerms (algebraMap K (AlgebraicClosure K)) U)
      (extendTerms (algebraMap K (AlgebraicClosure K)) V)
      (extendTerms (algebraMap K (AlgebraicClosure K)) W) E I) : CapFour U :=
  CapFour.descend (algebraMap K (AlgebraicClosure K))
    ((h.extend (algebraMap K (AlgebraicClosure K))).cap_iff_no_open.mpr hn)

end R21
