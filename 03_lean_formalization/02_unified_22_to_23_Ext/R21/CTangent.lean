import R21.CPolar

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {D : Submodule K (Mat K)}

def touch (D : Submodule K (Mat K)) (x u : Fin 3 → K) : Submodule K (Mat K) :=
  vanishAt D x ⊓ transposeSpace (vanishAt (transposeSpace D) u)

theorem touch_iff (A : Mat K) (x u : Fin 3 → K) :
    A ∈ touch D x u ↔ A ∈ D ∧ A *ᵥ x = 0 ∧ u ᵥ* A = 0 := by
  change A ∈ vanishAt D x ∧ Aᵀ ∈ vanishAt (transposeSpace D) u ↔ _
  rw [vanish_iff,vanish_iff,Matrix.mulVec_transpose]
  change (A ∈ D ∧ _) ∧ ((Aᵀ)ᵀ ∈ D ∧ _) ↔ _
  rw [Matrix.transpose_transpose]
  tauto

theorem last_row_unit (u : Fin 3 → K) (hu : u ≠ 0) :
    ∃ P : (Mat K)ˣ, Pi.single 2 1 ᵥ* (P : Mat K) = u := by
  obtain ⟨Q,hQ⟩ := last_unit u hu
  refine ⟨(trans_unit Q).unit,?_⟩
  change Pi.single 2 1 ᵥ* (Q : Mat K)ᵀ = u
  rwa [Matrix.vecMul_transpose]

theorem Polar.touch_two {x u : Fin 3 → K} (h : Polar D x u) (hd : Deep D) :
    2 ≤ finrank K (touch D x u) := by
  obtain ⟨L,hL⟩ := last_row_unit u h.2.1
  obtain ⟨R,hR⟩ := last_unit x h.1
  let P := L⁻¹
  let Q := R⁻¹
  let F := pullSpace D P Q
  let f := changeCoeff Q P
  have undo (A : Mat K) : (L : Mat K) * f A * (R : Mat K) = A := by
    change (L : Mat K) * ((↑L⁻¹ : Mat K) * A * (↑R⁻¹ : Mat K)) * (R : Mat K) = A
    rw [← Matrix.mul_assoc (L : Mat K),← Matrix.mul_assoc (L : Mat K),Units.mul_inv,
      one_mul,Matrix.mul_assoc,Units.inv_mul,mul_one]
  have hi : Function.Injective f := fun A B he => by
    rw [← undo A,← undo B,he]
  have hz (A : Mat K) (ha : A ∈ F) : A 2 2 = 0 := by
    have he := h.2.2 (f A) ha
    rw [← hL,← hR,← dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,undo] at he
    simpa using he
  let S := (crossRead F).ker
  let g := f.comp F.subtype
  have hg : Function.Injective g := hi.comp F.subtype_injective
  have hs : S.map g ≤ touch D x u := by
    rintro _ ⟨B,hb,rfl⟩
    have he : crossRead F B = 0 := hb
    have e0 : B.val 0 2 = 0 := congrFun he 0
    have e1 : B.val 1 2 = 0 := congrFun he 1
    have e2 : B.val 2 0 = 0 := congrFun he 2
    have e3 : B.val 2 1 = 0 := congrFun he 3
    have e4 := hz _ B.property
    have hx : B.val *ᵥ Pi.single 2 1 = 0 := by
      funext i
      fin_cases i <;> simp [e0,e1,e4]
    have hu : Pi.single 2 1 ᵥ* B.val = 0 := by
      funext i
      fin_cases i <;> simp [e2,e3,e4]
    change f B.val ∈ touch D x u
    apply (touch_iff _ _ _).mpr
    refine ⟨B.property,?_,?_⟩
    · rw [← hR, Matrix.mulVec_mulVec]
      change ((↑L⁻¹ : Mat K) * B.val * (↑R⁻¹ : Mat K) * (R : Mat K)) *ᵥ _ = _
      rw [Matrix.mul_assoc _ (↑R⁻¹ : Mat K),Units.inv_mul,mul_one,← Matrix.mulVec_mulVec,
        hx,Matrix.mulVec_zero]
    · rw [← hL, Matrix.vecMul_vecMul]
      change _ ᵥ* ((L : Mat K) * ((↑L⁻¹ : Mat K) * B.val * (↑R⁻¹ : Mat K))) = _
      rw [← Matrix.mul_assoc (L : Mat K),← Matrix.mul_assoc (L : Mat K),Units.mul_inv,one_mul,
        ← Matrix.vecMul_vecMul,hu,Matrix.zero_vecMul]
  exact ((hd P Q hz).trans_eq (Submodule.equivMapOfInjective g hg S).finrank_eq).trans
    (Submodule.finrank_mono hs)

theorem touch_dual (x u : Fin 3 → K) :
    touch (transposeSpace D) u x = transposeSpace (touch D x u) := by
  ext A
  change A ∈ touch (transposeSpace D) u x ↔ Aᵀ ∈ touch D x u
  rw [touch_iff,touch_iff,Matrix.mulVec_transpose,Matrix.vecMul_transpose]
  exact and_congr_right fun _ => and_comm

end R21
