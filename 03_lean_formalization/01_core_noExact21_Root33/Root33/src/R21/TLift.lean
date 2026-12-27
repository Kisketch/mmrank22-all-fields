import R21.TRead
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem universal_lift (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (z : second d η) (v t x y : ProfileCol K)
    (hR : bundle d η z t = vecMulVec x y) :
    let θ := input d t v * z.val
    ∃ l : Fin 21 → K, ∀ u : ProfileCol K,
      input d η u * l - (y ⬝ᵥ u) • θ ∈ d.toCoefficients.betaInto (coordinateHyperplane η) := by
  intro θ
  let F := coordinateHyperplane η
  let M := d.toCoefficients.alphaOn F
  let B := d.toCoefficients.betaInto F
  let N := d.toCoefficients.gamma.range
  let m := input d η
  have he (u : ProfileCol K) :
      (∑ i, (m u * θ) i • d.W i) = (y ⬝ᵥ u) • vecMulVec x v := by
    have h := weighted d η z u v t
    rw [hR,vecMulVec_mulVec,op_smul_eq_smul,smul_vecMulVec] at h
    exact h
  have ho (a b : ProfileCol K) :
      (y ⬝ᵥ a) • (m b * θ) - (y ⬝ᵥ b) • (m a * θ) ∈ coordinateOrthogonal N := by
    apply (sum_zero d _).mpr
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,mul_smul,Finset.sum_sub_distrib,
      ← Finset.smul_sum,he,smul_comm (y ⬝ᵥ a) (y ⬝ᵥ b),sub_self]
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

#print axioms universal_lift
end R21.Joint
