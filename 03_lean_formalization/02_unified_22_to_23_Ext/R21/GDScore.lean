import R21.GDKernel
import R21.GDEquations

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

abbrev Rows (η : ProfileCol K) := ↥(coordinateHyperplane η)

noncomputable def score (d : Alg21 K) (η x : ProfileCol K) (J : (Mat K)ˣ)
    (u v : ProfileCol K) : Triple (Rows η) →ₗ[K] (Fin 21 → K) where
  toFun z i := (u ⬝ᵥ (d.U i *ᵥ η)) *
      (z.1.val ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ v)) + z.2.1.val ⬝ᵥ (d.V i *ᵥ x)) -
    (v ⬝ᵥ (d.U i *ᵥ η)) *
      (z.1.val ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ u)) + z.2.2.val ⬝ᵥ (d.V i *ᵥ x))
  map_add' := by intros;funext i;simp [add_dotProduct];ring
  map_smul' := by intros;funext i;simp [smul_dotProduct];ring

theorem no_product (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (x : ProfileCol K) (hx : x ≠ 0)
    (u r : ProfileCol K) (hu : u ≠ 0)
    (h : ∀ i, (u ⬝ᵥ (d.U i *ᵥ η)) * (r ⬝ᵥ (d.V i *ᵥ x)) = 0) : r = 0 := by
  have hm : input d η u ∈ d.toCoefficients.alphaOn core.F := by
    rw [hf]
    exact ⟨_,(hyperplaneInput η u).property,rfl⟩
  have hm' : input d η u ≠ 0 := by
    intro he
    exact vecMulVec_ne_zero hn hu (d.alpha_injective (he.trans (map_zero _).symm))
  have he : input d η u * d.toCoefficients.beta (vecMulVec x r) = 0 := by
    funext i
    change d.toCoefficients.alpha (hyperplaneInput η u).val i * trace (d.V i * vecMulVec x r) = 0
    rw [Coefficients.alpha_hyperplaneInput_apply,mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ r]
    exact h i
  have hb := (core.full_nz _ hm _ ⟨_,rfl⟩ he).resolve_left hm'
  exact ((outerProduct_eq_zero_iff x r).mp (d.beta_injective (hb.trans (map_zero _).symm))).resolve_left hx

theorem strict_score (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (x : ProfileCol K) (hx : x ≠ 0)
    (J : (Mat K)ˣ) (u v : ProfileCol K) (hi : LinearIndependent K ![u,v]) :
    Strict (score d η x J u v) := by
  intro z hz
  let P := score d η x J u v
  let D : Rows η := projD P z
  let R : Rows η := projR P z
  have h0 : z.val.val.1 = 0 := z.property
  have he (i) : (u ⬝ᵥ (d.U i *ᵥ η)) * (D.val ⬝ᵥ (d.V i *ᵥ x)) =
      (v ⬝ᵥ (d.U i *ᵥ η)) * (R.val ⬝ᵥ (d.V i *ᵥ x)) := by
    have hh := congrFun (LinearMap.mem_ker.mp z.val.property) i
    simp only [score,LinearMap.coe_mk,AddHom.coe_mk,h0,Submodule.coe_zero,zero_dotProduct,
      zero_add,Pi.zero_apply,sub_eq_zero] at hh
    exact hh
  have hr : R ≠ 0 := by
    intro hr
    have hd : D = 0 := Subtype.ext (no_product hn core hf x hx u D.val (hi.ne_zero 0)
      (fun i => by rw [he,hr,Submodule.coe_zero,zero_dotProduct,mul_zero]))
    exact hz (Subtype.ext (Subtype.ext (Prod.ext h0 (Prod.ext hd hr))))
  rw [linearIndependent_fin2]
  refine ⟨hr,?_⟩
  intro t ht
  change t • R = D at ht
  have hneq : v - t • u ≠ 0 := fun h =>
    (LinearIndependent.pair_iff' (show u ≠ 0 from hi.ne_zero 0)).mp hi t (sub_eq_zero.mp h).symm
  apply hr
  apply Subtype.ext
  apply no_product hn core hf x hx _ R.val hneq
  intro i
  have hh := he i
  rw [← ht,Submodule.coe_smul,smul_dotProduct,smul_eq_mul] at hh
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination -hh

theorem extract [IsAlgClosed K] (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (x : ProfileCol K) (hx : x ≠ 0)
    (J : (Mat K)ˣ) (u v f : ProfileCol K) (hi : LinearIndependent K ![u,v])
    (hh : η ⬝ᵥ f = 0) (hk : 3 ≤ finrank K (score d η x J u v).ker) :
    finrank K (score d η x J u v).ker = 3 ∧ Eqs d η x J f u v := by
  have hd : finrank K (Rows η) = 2 :=
    Nat.add_right_cancel (finrank_coordinateHyperplane_add_one η hn)
  obtain ⟨h3,⟨D,R,h0,hli⟩,hr⟩ := rank_three _ hd (strict_score hn core hf x hx J u v hi) hk
  obtain ⟨D',R',he⟩ := hr ⟨f,hh⟩
  have hpair := hli.map' (coordinateHyperplane η).subtype
    (LinearMap.ker_eq_bot.mpr (coordinateHyperplane η).subtype_injective)
  have hvec : (coordinateHyperplane η).subtype ∘ ![D,R] = ![D.val,R.val] := by
    funext i;fin_cases i <;> rfl
  rw [hvec] at hpair
  refine ⟨h3,D.val,R.val,D'.val,R'.val,D.property,R.property,D'.property,R'.property,hpair,?_,?_⟩
  · intro i
    have h := congrFun h0 i
    simp only [score,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_zero,zero_dotProduct,
      zero_add,Pi.zero_apply,sub_eq_zero] at h
    rw [mul_comm,mul_comm (R.val ⬝ᵥ _)]
    exact h
  · intro i
    exact sub_eq_zero.mp (congrFun he i)
end R21.GD
