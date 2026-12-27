import R21.TLiftCost
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

noncomputable def recover (d : Alg21 K) (η : ProfileCol K) :
    d.toCoefficients.betaInto (coordinateHyperplane η) →ₗ[K] Mat K :=
  let T := matricesInto (S := Fin 3) (coordinateHyperplane η)
  T.subtype.comp (Submodule.equivMapOfInjective _ d.beta_injective T).symm.toLinearMap

theorem recover_eq (d : Alg21 K) (η : ProfileCol K)
    (w : d.toCoefficients.betaInto (coordinateHyperplane η)) :
    d.toCoefficients.beta (recover d η w) = w.val ∧ recover d η w *ᵥ η = 0 := by
  let T := matricesInto (S := Fin 3) (coordinateHyperplane η)
  let b := (Submodule.equivMapOfInjective _ d.beta_injective T).symm w
  constructor
  · exact congrArg Subtype.val ((Submodule.equivMapOfInjective _ d.beta_injective T).apply_symm_apply w)
  funext i
  have hrow := (mem_matricesInto _ _).mp b.property (show b.val i ∈ b.val.vecMulLinear.range from
    ⟨Pi.single i 1,by simp;rfl⟩)
  change b.val i ⬝ᵥ η = 0
  rw [dotProduct_comm]; exact hrow

theorem pair_test (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (u v : ProfileCol K) (B C : Mat K) (w : Fin 21 → K)
    (hb : d.toCoefficients.beta B = input d η u * w)
    (hc : d.toCoefficients.beta C = input d η v * w) :
    ∀ T ∈ envelope d η, (v ᵥ* T) ᵥ* B = (u ᵥ* T) ᵥ* C := by
  intro T hT
  unfold envelope at hT
  rw [d.conductorPhysicalSpace_eq_span_hyperplane η hn] at hT
  induction hT using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨⟨a,t⟩,rfl⟩ := hx
    have h := d.mul_eq_of_beta_mul_gamma_eq B C
      (d.conductorMatrix _ a (hyperplaneInput η v)) (d.conductorMatrix _ a (hyperplaneInput η u))
      (by rw [hb,hc,gamma_conductorMatrix,gamma_conductorMatrix]
          change (input d η u * w) * (input d η v * a.val) =
            (input d η v * w) * (input d η u * a.val)
          ring)
    rw [d.conductorMatrix_hyperplane_reciprocity η hn a t v,
      d.conductorMatrix_hyperplane_reciprocity η hn a t u,vecMul_vecMul,vecMul_vecMul,h]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [vecMul_add,vecMul_add,add_vecMul,add_vecMul,h1,h2]
  | smul r _ _ hh => rw [vecMul_smul,vecMul_smul,smul_vecMul,smul_vecMul,hh]

theorem pair_maps (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0) (u v : ProfileCol K) :
    let P := pairWords d η u v
    ∃ B C : P →ₗ[K] Mat K, ∀ w : P,
      d.toCoefficients.beta (B w) = input d η u * w.val ∧
      d.toCoefficients.beta (C w) = input d η v * w.val ∧
      B w *ᵥ η = 0 ∧ C w *ᵥ η = 0 ∧
      ∀ t : ProfileCol K, (B w *ᵥ t,C w *ᵥ t) ∈ admissible (envelope d η) u v := by
  intro P
  let F := d.toCoefficients.betaInto (coordinateHyperplane η)
  let b := ((LinearMap.mulLeft K (input d η u)).domRestrict P).codRestrict F (fun w => w.property.1)
  let c := ((LinearMap.mulLeft K (input d η v)).domRestrict P).codRestrict F (fun w => w.property.2)
  let B := (recover d η).comp b
  let C := (recover d η).comp c
  refine ⟨B,C,fun w => ?_⟩
  obtain ⟨hb,hb0⟩ := recover_eq d η (b w)
  obtain ⟨hc,hc0⟩ := recover_eq d η (c w)
  refine ⟨hb,hc,hb0,hc0,fun t => ?_⟩
  rw [admissible_iff]
  intro T hT
  change (v ᵥ* T) ⬝ᵥ (B w *ᵥ t) = (u ᵥ* T) ⬝ᵥ (C w *ᵥ t)
  rw [dotProduct_mulVec,dotProduct_mulVec,pair_test d η hn u v (B w) (C w) w.val hb hc T hT]

#print axioms pair_test
#print axioms pair_maps
end R21.Joint
