import R21.TAxisKill
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem perp_eq (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (u y : ProfileCol K) (hu : u ≠ 0) (hy : y ≠ 0)
    (hs : y ⬝ᵥ u ≠ 0) (h : AxisForm d η J u y) : perp d η = bandB d η := by
  refine le_antisymm ?_ ((le_coordinateOrthogonal_mul_iff _ _ _).mpr
    (d.restricted_product_le_orthogonal _))
  intro θ hw
  by_contra hθ
  have hd := finrank_coordinateHyperplane_add_one u hu
  rw [Fintype.card_fin] at hd
  have h2 : finrank K (coordinateHyperplane u) = 2 := Nat.add_right_cancel hd
  obtain ⟨r,hr,s,hs',hi⟩ := independent_in_plane _ h2.ge
  obtain ⟨l,hl⟩ := perp_lift d η hn c hf ht θ hw r
  obtain ⟨m,hm⟩ := perp_lift d η hn c hf ht θ hw s
  have hZ : finrank K (second d η) = 1 :=
    congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) ht
  obtain ⟨z,hz,hz0⟩ := (second d η).ne_bot_iff.mp
    (by intro hh;rw [hh,finrank_bot] at hZ;omega)
  have hz' : LiftAlong d η θ 0 z := by
    intro v
    rw [zero_dotProduct,zero_smul,sub_zero]
    exact MMRank.mem_conductor.mp hz _ ⟨_,(hyperplaneInput η v).property,rfl⟩
  let f : ProfileCol K →ₗ[K] (Fin 21 → K) := {
    toFun := fun t => (t 0 • l + t 1 • m) + t 2 • z
    map_add' := by intros; simp [add_smul];abel
    map_smul' := by intros; simp [smul_add,smul_smul] }
  let g := (LinearMap.mulLeft K (input d η u)).comp f
  have hcomb (t : ProfileCol K) : LiftAlong d η θ (t 0 • r + t 1 • s) (f t) := by
    have hh := add_lift (add_lift hl hm (t 0) (t 1)) hz' 1 (t 2)
    simp only [one_smul,smul_zero,add_zero] at hh
    exact hh
  have hin : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t htt
    have hcomb0 : (t 0 • r + t 1 • s) ⬝ᵥ u = 0 := by
      rw [add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm r,dotProduct_comm s,
        show u ⬝ᵥ r = 0 from hr,show u ⬝ᵥ s = 0 from hs',smul_zero,smul_zero,add_zero]
    have hq := lift_on_axis hn c hf ht J u y hu hy hs h θ hw hθ _ hcomb0 _ (hcomb t) htt
    obtain ⟨ht0,ht1⟩ := LinearIndependent.pair_iff.mp hi _ _ hq
    have hh : input d η u * ((t 0 • l + t 1 • m) + t 2 • z) = 0 := htt
    rw [ht0,ht1,zero_smul,zero_smul,zero_add,zero_add,mul_smul_comm] at hh
    have h1 := c.one_mem
    rw [hf] at h1
    have hnu : input d η u * z ≠ 0 :=
      fun h => hz0 (input_nz d η hn c hf u hu z (conductor_le_of_one_mem _ _ h1 hz) h)
    have ht2 := (smul_eq_zero.mp hh).resolve_right hnu
    funext j; fin_cases j <;> assumption
  have hle : g.range ≤ (narrow (J.val *ᵥ u) η).map d.toCoefficients.beta := by
    rintro _ ⟨t,rfl⟩
    apply narrow_axis hn c hf ht J u y hu hy hs h θ hw _ _ _ (hcomb t)
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm r,dotProduct_comm s,
      show u ⬝ᵥ r = 0 from hr,show u ⬝ᵥ s = 0 from hs',smul_zero,smul_zero,add_zero]
  have hx : J.val *ᵥ u ≠ 0 := fun he => hu
    ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (he.trans (mulVec_zero _).symm))
  have hh := (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_map_le _ _).trans (narrow_dim _ _ hx hn))
  rw [LinearMap.finrank_range_of_inj hin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  omega


theorem same_direction (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (he : perp d η = bandB d η)
    (θ : Fin 21 → K) (hw : θ ∈ coordinateOrthogonal d.toCoefficients.gamma.range)
    (hp : ∀ i, θ i ≠ 0 → ∀ j, θ j ≠ 0 → d.U i *ᵥ η = d.U j *ᵥ η) : θ = 0 := by
  by_contra hnθ
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hnθ
  let p := d.U i *ᵥ η
  have hmul (s : ProfileCol K) : input d η s * θ = (s ⬝ᵥ p) • θ := by
    funext j
    change d.toCoefficients.alpha (hyperplaneInput η s).val j * θ j = (s ⬝ᵥ p) * θ j
    rw [Coefficients.alpha_hyperplaneInput_apply]
    by_cases hj : θ j = 0
    · rw [hj,mul_zero,mul_zero]
    rw [hp j hj i hi]
  have hb : θ ∈ bandB d η := by
    rw [← he]
    unfold perp
    rw [coordinateOrthogonal_mul]
    apply MMRank.mem_conductor.mpr
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨s,hs⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    have hα : d.toCoefficients.alpha A = input d η s :=
      congrArg d.toCoefficients.alpha (congrArg Subtype.val hs.symm)
    rw [hα,hmul]
    exact Submodule.smul_mem _ _ hw
  have hker : (dotProductBilin K K p).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [ProfileCol,Module.finrank_fintype_fun_eq_card])
  obtain ⟨s,hs,hs0⟩ := (dotProductBilin K K p).ker.ne_bot_iff.mp hker
  exact hnθ (input_nz d η hn c hf s hs0 θ hb
    (by rw [hmul,dotProduct_comm,show p ⬝ᵥ s = 0 from hs,zero_smul]))

#print axioms perp_eq
#print axioms same_direction
end R21.Joint
