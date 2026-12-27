import R21.TNarrow
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem kill_nonaxial (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hs : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y)
    (θ : Fin 21 → K) (hw : θ ∈ perp d η) (p u : ProfileCol K)
    (hp : p ⬝ᵥ u ≠ 0) (he : ∀ s, p ⬝ᵥ s = 0 → input d η s * θ = 0)
    (hyu : y ⬝ᵥ u = 0) : input d η u * θ = 0 := by
  by_contra hμ
  have hθ : θ ≠ 0 := fun e => hμ (by rw [e,mul_zero])
  have hu : u ≠ 0 := fun e => hp (by rw [e,dotProduct_zero])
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
    have hq := lift_kernel d η hn c hf θ hθ p u hp he _ _ (hcomb t) htt hμ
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
    apply narrow_at hn c hf ht J a y ha hy hs h u hu hyu θ hw _ _ _ (hcomb t)
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm r,dotProduct_comm s,
      show u ⬝ᵥ r = 0 from hr,show u ⬝ᵥ s = 0 from hs',smul_zero,smul_zero,add_zero]
  have hx : J.val *ᵥ u ≠ 0 := fun he => hu
    ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (he.trans (mulVec_zero _).symm))
  have hh := (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_map_le _ _).trans (narrow_dim _ _ hx hn))
  rw [LinearMap.finrank_range_of_inj hin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  omega

theorem kill_on_anchor (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hs : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y)
    (b : PhysicalAtom d) (hap : a ⬝ᵥ b.first = 0)
    (θ : Fin 21 → K) (hw : θ ∈ coordinateOrthogonal d.toCoefficients.gamma.range)
    (hsupp : ∀ i, θ i ≠ 0 → i ∈ b.support) : θ = 0 := by
  have h1 := c.one_mem
  rw [hf] at h1
  have he := (isPointWord_iff_constant_on_support _ _).mp (b.isPointWord η hn h1)
  have hi : LinearIndependent K ![b.first,y] := by
    rw [linearIndependent_fin2]
    refine ⟨hy,?_⟩
    intro k hk
    change k • y = b.first at hk
    rw [← hk,dotProduct_smul,dotProduct_comm,smul_eq_mul] at hap
    have hz := (mul_eq_zero.mp hap).resolve_right hs
    rw [hz,zero_smul] at hk
    exact b.first_ne_zero hk.symm
  obtain ⟨u,_,hup,huy,_,_⟩ := two_independent_dual_rows _ _ hi
  have heq (i : Fin 21) (hi : i ∈ b.support) :
      ∃ r : K, r ≠ 0 ∧ d.U i *ᵥ η = r • b.first := by
    obtain ⟨v,hv⟩ := b.U_mem hi
    change vecMulVec b.first v = d.U i at hv
    have hu : d.U i *ᵥ η = (v ⬝ᵥ η) • b.first := by rw [← hv,vecMulVec_mulVec,op_smul_eq_smul]
    refine ⟨_,?_,hu⟩
    intro hz
    obtain ⟨m,hm⟩ := d.exists_normalizing_row η hn h1
    have hh := hm i
    rw [hu,hz,zero_smul,dotProduct_zero] at hh
    exact zero_ne_one hh
  by_contra hnθ
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hnθ
  change θ j ≠ 0 at hj
  have hperp : θ ∈ perp d η := by
    unfold perp
    rw [coordinateOrthogonal_mul]
    apply MMRank.mem_conductor.mpr
    intro m hm
    have he' : m * θ = m j • θ := by
      funext i
      change m i * θ i = m j * θ i
      by_cases hi : θ i = 0
      · rw [hi,mul_zero,mul_zero]
      rw [he.2 m hm i j (hsupp i hi) (hsupp j hj)]
    rw [he']
    exact Submodule.smul_mem _ _ hw
  have hkill (s : ProfileCol K) (hz : b.first ⬝ᵥ s = 0) : input d η s * θ = 0 := by
    funext i
    change d.toCoefficients.alpha (hyperplaneInput η s).val i * θ i = 0
    by_cases hi : θ i = 0
    · rw [hi,mul_zero]
    obtain ⟨r,_,hr⟩ := heq i (hsupp i hi)
    rw [Coefficients.alpha_hyperplaneInput_apply,hr,dotProduct_smul,dotProduct_comm,hz,smul_zero,zero_mul]
  have hz := kill_nonaxial hn c hf ht J a y ha hy hs h θ hperp b.first u
    (by rw [dotProduct_comm,hup];exact one_ne_zero) hkill (by rw [dotProduct_comm,huy])
  obtain ⟨r,hr,hr'⟩ := heq j (hsupp j hj)
  have hh : d.toCoefficients.alpha (hyperplaneInput η u).val j * θ j = 0 := congrFun hz j
  rw [Coefficients.alpha_hyperplaneInput_apply,hr',dotProduct_smul,hup,smul_eq_mul,mul_one] at hh
  exact mul_ne_zero hr hj hh

#print axioms kill_on_anchor
#print axioms kill_nonaxial
end R21.Joint
