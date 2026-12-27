import R21.TRich
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

noncomputable abbrev bandB (d : Alg21 K) (η : ProfileCol K) :=
  d.toCoefficients.betaInto (coordinateHyperplane η)

def LiftAlong (d : Alg21 K) (η : ProfileCol K) (θ : Fin 21 → K)
    (y : ProfileCol K) (l : Fin 21 → K) : Prop :=
  ∀ u, input d η u * l - (y ⬝ᵥ u) • θ ∈ bandB d η

theorem perp_lift (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) (θ : Fin 21 → K) (hw : θ ∈ perp d η)
    (y : ProfileCol K) : ∃ l, LiftAlong d η θ y l := by
  let F := coordinateHyperplane η
  let M := d.toCoefficients.alphaOn F
  let B := d.toCoefficients.betaInto F
  let N := d.toCoefficients.gamma.range
  let m := input d η
  have ho (a b : ProfileCol K) :
      (y ⬝ᵥ a) • (m b * θ) - (y ⬝ᵥ b) • (m a * θ) ∈ coordinateOrthogonal N := by
    unfold perp at hw
    rw [coordinateOrthogonal_mul] at hw
    have hm (v : ProfileCol K) : m v * θ ∈ coordinateOrthogonal N :=
      MMRank.mem_conductor.mp hw _ ⟨_,(hyperplaneInput η v).property,rfl⟩
    exact (coordinateOrthogonal N).sub_mem ((coordinateOrthogonal N).smul_mem _ (hm b))
      ((coordinateOrthogonal N).smul_mem _ (hm a))
  have h1 : (1 : Fin 21 → K) ∈ M := by unfold M F;rw [← hf];exact c.one_mem
  have hF : finrank K F = 2 := by
    have hh := finrank_coordinateHyperplane_add_one η hn
    rw [Fintype.card_fin] at hh
    exact Nat.add_right_cancel hh
  obtain ⟨hM,hB,hN⟩ := d.restricted_dimensions F 1 (by decide) hF
  have hD : finrank K (conductor N M) = 2 := congrArg Prod.fst ht
  have hZ : finrank K (conductor B M) = 1 :=
    congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) ht
  have hb : B ≤ coordinateOrthogonal (M*N) := (le_coordinateOrthogonal_mul_iff _ _ _).mpr
    (d.restricted_product_le_orthogonal F)
  have hpre (w : Fin 21 → K) (hw : w ∈ M) : ∃ u, m u = w := by
    obtain ⟨A,hA,rfl⟩ := hw
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    exact ⟨u,congrArg d.toCoefficients.alpha (congrArg Subtype.val hu)⟩
  obtain ⟨a,ha⟩ := hpre 1 h1
  obtain ⟨p,q,hm⟩ := exists_pair_span_of_one_mem_finrank_three M h1 hM
  have hmg (j : Fin 3) : ![1,p,q] j ∈ M := by rw [hm];exact Submodule.subset_span ⟨j,rfl⟩
  obtain ⟨b,hb'⟩ := hpre p (hmg 1)
  obtain ⟨e,he'⟩ := hpre q (hmg 2)
  rw [hm] at hD hZ hb
  have hr := exact_rotation p q N B hb hN hB hD hZ
  have hx := ho a b
  have hy := ho a e
  have hz := ho e b
  rw [ha,one_mul,hb'] at hx
  rw [ha,one_mul,he'] at hy
  rw [hb',he'] at hz
  obtain ⟨l,hl,hp,hq⟩ := lambda_exists p q N B hr θ (y ⬝ᵥ a) (y ⬝ᵥ b) (y ⬝ᵥ e) hx hy hz
  let g := ((LinearMap.mulRight K l).comp m) - (dotProductBilin K K y).smulRight θ
  let H := B.comap g
  have haH : a ∈ H := by
    change m a * l - (y ⬝ᵥ a) • θ ∈ B
    rwa [ha,one_mul]
  have hbH : b ∈ H := by
    change m b * l - (y ⬝ᵥ b) • θ ∈ B
    rwa [hb']
  have heH : e ∈ H := by
    change m e * l - (y ⬝ᵥ e) • θ ∈ B
    rwa [he']
  have hin : M ≤ H.map m := by
    rw [hm]; apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact ⟨a,haH,ha⟩
    · exact ⟨b,hbH,hb'⟩
    · exact ⟨e,heH,he'⟩
  refine ⟨l,fun u => ?_⟩
  have hmu : m u ∈ M := ⟨_,(hyperplaneInput η u).property,rfl⟩
  obtain ⟨s,hs,heq⟩ := hin hmu
  have hsu : s = u := hyperplaneInput_injective η hn
    (Subtype.ext (d.alpha_injective heq))
  subst s
  exact hs


theorem input_nz (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (u : ProfileCol K) (hu : u ≠ 0) (w : Fin 21 → K) (hw : w ∈ bandB d η)
    (hz : input d η u * w = 0) : w = 0 := by
  have hmu : input d η u ∈ d.toCoefficients.alphaOn c.F := by
    rw [hf]
    exact ⟨_,(hyperplaneInput η u).property,rfl⟩
  have hme : w ∈ d.toCoefficients.betaInto c.F := by rw [hf];exact hw
  apply (c.restricted_nz _ hmu _ hme hz).resolve_left
  intro h
  apply hu
  apply hyperplaneInput_injective η hn
  rw [map_zero]
  exact Subtype.ext (d.alpha_injective (h.trans (map_zero _).symm))

theorem lift_kernel (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (θ : Fin 21 → K) (hθ : θ ≠ 0) (p u : ProfileCol K) (hp : p ⬝ᵥ u ≠ 0)
    (he : ∀ s, p ⬝ᵥ s = 0 → input d η s * θ = 0)
    (y : ProfileCol K) (l : Fin 21 → K) (hl : LiftAlong d η θ y l)
    (hu : input d η u * l = 0) (hμ : input d η u * θ ≠ 0) : y = 0 := by
  have hu0 : u ≠ 0 := fun h => hp (by rw [h,dotProduct_zero])
  obtain ⟨s,hs,hs0⟩ : ∃ s : ProfileCol K, (p ⬝ᵥ s = 0 ∧ y ⬝ᵥ s = 0) ∧ s ≠ 0 := by
    let f := (dotProductBilin K K p).prod (dotProductBilin K K y)
    have hk : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      simp [Module.finrank_prod,Module.finrank_fintype_fun_eq_card])
    obtain ⟨s,hs,hs0⟩ := f.ker.ne_bot_iff.mp hk
    exact ⟨s,⟨congrArg Prod.fst (show f s = 0 from hs),congrArg Prod.snd (show f s = 0 from hs)⟩,hs0⟩
  have hsB := hl s
  rw [hs.2,zero_smul,sub_zero] at hsB
  have hsl := input_nz d η hn c hf u hu0 _ hsB (by rw [mul_left_comm,hu,mul_zero])
  have hrel (r : ProfileCol K) : input d η r * l = (y ⬝ᵥ r) • θ := by
    apply sub_eq_zero.mp
    apply input_nz d η hn c hf s hs0 _ (hl r)
    rw [mul_sub,mul_left_comm,hsl,mul_zero,mul_smul_comm,he s hs.1,smul_zero,sub_zero]
  funext j
  have ht : (y ⬝ᵥ Pi.single j 1) • (input d η u * θ) = 0 := by
    rw [← mul_smul_comm,← hrel,mul_left_comm,hu,mul_zero]
  simpa using (smul_eq_zero.mp ht).resolve_right hμ

#print axioms perp_lift
#print axioms lift_kernel
end R21.Joint
