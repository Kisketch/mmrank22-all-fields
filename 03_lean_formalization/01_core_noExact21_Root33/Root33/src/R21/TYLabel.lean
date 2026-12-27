import R21.TGraph
set_option autoImplicit false
set_option maxHeartbeats 430000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem wide_label {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (x y u v : ProfileCol K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0) (hi : LinearIndependent K ![u,v])
    (f : V →ₗ[K] (Fin 21 → K)) (hinj : Function.Injective f)
    (B C : V →ₗ[K] Mat K) (hbc : ∀ w : V,
      d.toCoefficients.beta (B w) = input d η u * f w ∧
      d.toCoefficients.beta (C w) = input d η v * f w ∧
      B w ∈ narrow x η ∧ C w ∈ narrow x η) (hL : 2 ≤ finrank K V) :
    ∃ i, d.U i *ᵥ η ∈ Submodule.span K {y} := by
  let X := (narrow x η).map d.toCoefficients.beta
  let M := d.toCoefficients.alphaOn (coordinateHyperplane η)
  let p := input d η u
  let q := input d η v
  have hX : finrank K X ≤ 2 := (Submodule.finrank_map_le _ _).trans (narrow_dim x η hx hn)
  have hnz (a) (ha : a ∈ M) (b) (hb : b ∈ X) (h : a*b = 0) : a = 0 ∨ b = 0 := by
    obtain ⟨T,_,rfl⟩ := hb
    apply c.full_nz _ _ _ ⟨T,rfl⟩ h
    rw [hf];exact ha
  have hp : p ∈ M := ⟨_,(hyperplaneInput η u).property,rfl⟩
  have hq : q ∈ M := ⟨_,(hyperplaneInput η v).property,rfl⟩
  have hi' : LinearIndependent K ![p,q] := by
    have hin : Function.Injective (input d η) := fun _ _ he =>
      hyperplaneInput_injective η hn (Subtype.ext (d.alpha_injective he))
    have hh := hi.map' (input d η) (LinearMap.ker_eq_bot.mpr hin)
    rw [show ![p,q] = (input d η) ∘ ![u,v] by funext i;fin_cases i <;> rfl]
    exact hh
  have hp0 : p ≠ 0 := hi'.ne_zero (0 : Fin 2)
  have hqp : ∀ k : K, q - k • p ≠ 0 := by
    intro k hk
    exact (LinearIndependent.pair_iff' hp0).mp hi' k (sub_eq_zero.mp hk).symm
  let b := d.toCoefficients.beta.comp B
  let e := d.toCoefficients.beta.comp C
  have hb (w : V) : b w ∈ X := ⟨B w,(hbc w).2.2.1,rfl⟩
  have he (w : V) : e w ∈ X := ⟨C w,(hbc w).2.2.2,rfl⟩
  have hrel (w : V) : q * b w = p * e w := by
    change q * d.toCoefficients.beta (B w) = p * d.toCoefficients.beta (C w)
    rw [(hbc w).1,(hbc w).2.1]
    exact mul_left_comm _ _ _
  by_contra hnone
  apply graph_kill X hX M hnz p q hp hq hp0 hqp b e hb he hrel _ hL
  apply (injective_iff_map_eq_zero b).mpr
  intro w hw
  have hw' := hrel w
  rw [hw,mul_zero] at hw'
  have he' := (hnz p hp _ (he w) hw'.symm).resolve_left hp0
  have h1 : input d η u * (f w) = 0 := (hbc w).1.symm.trans hw
  have h2 : input d η v * (f w) = 0 := (hbc w).2.1.symm.trans he'
  apply hinj
  rw [map_zero]
  funext i
  change (f w) i = 0
  by_contra hi0
  have hu0 := (mul_eq_zero.mp (show input d η u i * (f w) i = 0 from congrFun h1 i)).resolve_right hi0
  have hv0 := (mul_eq_zero.mp (show input d η v i * (f w) i = 0 from congrFun h2 i)).resolve_right hi0
  change d.toCoefficients.alpha (hyperplaneInput η u).val i = 0 at hu0
  change d.toCoefficients.alpha (hyperplaneInput η v).val i = 0 at hv0
  rw [Coefficients.alpha_hyperplaneInput_apply,dotProduct_comm] at hu0 hv0
  obtain ⟨k,hk⟩ := two_q_annihilators_detect_line y u v _ hy hu hv hi hu0 hv0
  exact hnone ⟨i,Submodule.mem_span_singleton.mpr ⟨k,hk.symm⟩⟩

theorem narrow_forces_label {P : Type*} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (x y u v : ProfileCol K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0) (hi : LinearIndependent K ![u,v])
    (j : P →ₗ[K] (Fin 21 → K)) (hj : Function.Injective j) (h4 : 4 ≤ finrank K P)
    (H : Submodule K (PairV K)) (hdim : finrank K H ≤ 3)
    (hx1 : (x,0) ∈ H) (hx2 : (0,x) ∈ H)
    (B C : P →ₗ[K] Mat K) (hbc : ∀ w : P,
      d.toCoefficients.beta (B w) = input d η u * j w ∧
      d.toCoefficients.beta (C w) = input d η v * j w ∧
      B w *ᵥ η = 0 ∧ C w *ᵥ η = 0 ∧
      ∀ t : ProfileCol K, (B w *ᵥ t,C w *ᵥ t) ∈ H) :
    ∃ i, d.U i *ᵥ η ∈ Submodule.span K {y} := by
  obtain ⟨L,hL,hLL⟩ := low_pair_kernel η x hn hx B C H hdim hx1 hx2 h4
    (fun w => (hbc w).2.2.1) (fun w => (hbc w).2.2.2.1) (fun w => (hbc w).2.2.2.2)
  let f := j.comp L.subtype
  have hinj : Function.Injective f := hj.comp L.subtype_injective
  apply wide_label d η hn c hf x y u v hx hy hu hv hi f hinj (B.comp L.subtype) (C.comp L.subtype) _ hL
  intro w
  exact ⟨(hbc w.val).1,(hbc w.val).2.1,
    narrow_mem x η _ (hbc w.val).2.2.1 (fun t => (hLL w.val w.property t).1),
    narrow_mem x η _ (hbc w.val).2.2.2.1 (fun t => (hLL w.val w.property t).2)⟩

theorem y_label (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) (J : (Mat K)ˣ) (a y : ProfileCol K)
    (ha : a ≠ 0) (hy : y ≠ 0)
    (hj : J.val ∈ pencil d η)
    (hr : vecMulVec (J.val *ᵥ a) y ∈ pencil d η) :
    ∃ i, d.U i *ᵥ η ∈ Submodule.span K {y} := by
  have hsec : finrank K (second d η) = 1 :=
    congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) ht
  let x := J.val *ᵥ a
  have hx : x ≠ 0 := fun h => ha ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit)
    (h.trans (mulVec_zero _).symm))
  obtain ⟨z,hz,hl⟩ := pencil_lift d η hsec
  obtain ⟨t,hR⟩ := hl hr
  have hF := finrank_coordinateHyperplane_add_one y hy
  rw [Fintype.card_fin] at hF
  obtain ⟨u,hu,v,hv,hi⟩ := independent_in_plane (coordinateHyperplane y)
    (show 2 ≤ finrank K (coordinateHyperplane y) from (show finrank K (coordinateHyperplane y) = 2 from Nat.add_right_cancel hF).ge)
  change y ⬝ᵥ u = 0 at hu
  change y ⬝ᵥ v = 0 at hv
  let P := pairWords d η u v
  have h4 : 4 ≤ finrank K P := lift_cost d η hn c hf ht z hz t x y hx hy hR u v hu hv
  let E := envelope d η
  let H := admissible E u v
  have hE : finrank K E = 4 := (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans
    (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) ht)
  have hform := axis_of_pencil d η hn J a y hy hj hr
  have hdim : finrank K H ≤ 3 :=
    admissible_dim E hE J (fun C hC => (hform C hC).1) y u v hy hu hv hi
  have hkill (T : Mat K) (hT : T ∈ E) (w : ProfileCol K) (hw : y ⬝ᵥ w = 0) :
      (w ᵥ* T) ⬝ᵥ x = 0 := by
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hform T hT).2
    rw [← dotProduct_mulVec,show x = J.val *ᵥ a from rfl,mulVec_mulVec,← hk,
      dotProduct_smul,dotProduct_comm,hw,smul_zero]
  have hx1 : (x,0) ∈ H := (admissible_iff _ _ _ _).mpr (fun T hT =>
    (hkill T hT v hv).trans (dotProduct_zero _).symm)
  have hx2 : (0,x) ∈ H := (admissible_iff _ _ _ _).mpr (fun T hT =>
    (dotProduct_zero _).trans (hkill T hT u hu).symm)
  obtain ⟨B,C,hbc⟩ := pair_maps d η hn u v
  exact narrow_forces_label d η hn c hf x y u v hx hy hu hv hi P.subtype P.subtype_injective h4 H hdim hx1 hx2 B C hbc

#print axioms narrow_forces_label
#print axioms y_label
end R21.Joint
