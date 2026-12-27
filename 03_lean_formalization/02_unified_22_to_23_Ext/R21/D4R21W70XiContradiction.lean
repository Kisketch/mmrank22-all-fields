import R21.D4R21W70XiFactor
import MMRank.LowRankConductor
set_option autoImplicit false


set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm
private theorem xi_nullity (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Module.Finite k X] (f : X →ₗ[k] Y) :
    finrank k f.range + finrank k f.ker = finrank k X := f.finrank_range_add_finrank_ker
private abbrev Vec (K : Type*) := Fin 3 → K
private noncomputable abbrev ZSpace {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) :
    Submodule K (I → K) :=
  conductor (R := K) (A := I → K)
    (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))

/-- The actual factor into the two-dimensional physical target is injective,
    and the actual input-to-U-dual factor is onto. -/
theorem w70U_two_factors_full
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a*b = 0 → a=0 ∨ b=0)
    (hzdim : finrank K (ZSpace alg η) = 2)
    (hU : finrank K (alg.w70URowSpan η) = 2)
    (lam : Vec K →ₗ[K] alg.w70URowSpan η →ₗ[K] K)
    (fMap : ZSpace alg η →ₗ[K] coordinateHyperplane η)
    (hfactor : ∀ (w : ZSpace alg η) (a : Vec K) (s : alg.w70URowSpan η),
        alg.w70BlockValue η w a s.val = lam a s • fMap w) :
    Function.Injective fMap ∧ Function.Surjective lam := by
  classical
  let F := coordinateHyperplane η
  let U := alg.w70URowSpan η
  let Z := ZSpace alg η
  have hFdim : finrank K F = 2 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    simp only [Fintype.card_fin] at hh
    change finrank K F + 1 = 3 at hh
    omega
  have hVdim : finrank K (Vec K) = 3 := by simp [Module.finrank_pi]
  have hf : Function.Injective fMap := by
    apply (injective_iff_map_eq_zero fMap).mpr
    intro w hw
    by_contra hwne
    have hfamilyInj := alg.hyperplaneSecondConductorFamily_injective_input η hη h1 hnz w hwne
    have hr (a : Vec K) : (alg.hyperplaneSecondConductorFamily η w a).range ≤ F := by
      rintro _ ⟨s,rfl⟩
      exact alg.hyperplaneSecondConductorFamily_mem η w a s
    have hk (a : Vec K) : U ≤ (alg.hyperplaneSecondConductorFamily η w a).ker := by
      intro s hs
      have hh := congrArg Subtype.val (hfactor w a ⟨s,hs⟩)
      rw [hw,smul_zero] at hh
      exact LinearMap.mem_ker.mpr hh
    have hb := finrank_le_annihilator_capacity U F
      (alg.hyperplaneSecondConductorFamily η w) hfamilyInj hr hk
    rw [hVdim,hFdim] at hb
    change 3 ≤ (3 - finrank K U)*2 at hb
    change finrank K U = 2 at hU
    rw [hU] at hb
    omega
  refine ⟨hf,?_⟩
  by_contra hlamsurj
  have hDualDim : finrank K (U →ₗ[K] K) = 2 := by
    rw [Module.finrank_linearMap, finrank_self]
    change finrank K U = 2 at hU
    simp [hU]
  have hlamne : lam.range ≠ ⊤ := fun he => hlamsurj (LinearMap.range_eq_top.mp he)
  have hlamrank : finrank K lam.range < 2 := by
    have hh := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hlamne)
    rwa [finrank_top,hDualDim] at hh
  have hlamdim := lam.finrank_range_add_finrank_ker
  rw [hVdim] at hlamdim
  have hlamker : 2 ≤ finrank K lam.ker := by omega
  let read : Vec K →ₗ[K] (I → K) :=
    alg.toCoefficients.alpha.comp ((matricesKilling (P := Fin 3) F).subtype.comp
      (hyperplaneInput η))
  have hreadInj : Function.Injective read := alg.alpha_injective.comp
    (Subtype.val_injective.comp (hyperplaneInput_injective η hη))
  let H := lam.ker.map read
  let M := alg.toCoefficients.alphaOn F
  let B := alg.toCoefficients.betaInto F
  have hHM : H ≤ M := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨(hyperplaneInput η a).val,(hyperplaneInput η a).property,rfl⟩
  have hHdim : 2 ≤ finrank K H := by
    have hh := (Submodule.equivMapOfInjective read hreadInj lam.ker).finrank_eq
    change finrank K lam.ker = finrank K H at hh
    omega
  have hk : ∀ A : matricesKilling (P := Fin 3) F,
      alg.toCoefficients.alpha A.val ∈ H → ∀ z : Z,
      U ≤ (alg.secondConductorMatrix F z A).val.vecMulLinear.ker := by
    intro A hA w s hs
    obtain ⟨a,ha,haEq⟩ := hA
    have hAEq : hyperplaneInput η a = A := by
      apply Subtype.ext
      apply alg.alpha_injective
      exact haEq
    have hlama : lam a = 0 := LinearMap.mem_ker.mp ha
    have hh := congrArg Subtype.val (hfactor w a ⟨s,hs⟩)
    rw [hlama,LinearMap.zero_apply,zero_smul] at hh
    rw [← hAEq]
    apply LinearMap.mem_ker.mpr
    simpa [w70BlockValue,hyperplaneSecondConductorFamily,
      secondConductorLinearFamily_apply] using hh
  have hUpper := alg.second_product_capacity_of_subspace F H hHM U hk
  change finrank K (H*Z) ≤ (Fintype.card (Fin 3) - finrank K U) * finrank K F at hUpper
  rw [Fintype.card_fin,hU,hFdim] at hUpper
  have hHne : H ≠ ⊥ := by intro hb; rw [hb,finrank_bot] at hHdim; omega
  have hZne : Z ≠ ⊥ := by
    intro hb
    change finrank K Z = 2 at hzdim
    rw [hb, finrank_bot] at hzdim
    omega
  have hZB : Z ≤ B := conductor_le_of_one_mem B M h1
  have hLower := coordinate_product_growth_of_noZeroDivisors H Z hHne hZne
    (fun a ha b hb => hnz a (hHM ha) b (hZB hb))
  change finrank K H + finrank K Z ≤ finrank K (H*Z) + 1 at hLower
  change finrank K Z = 2 at hzdim
  omega

/-- Inclusion of two U-valued physical reads in the actual Phi domain. -/
def w70EmbedPhiRows {K : Type*} [Field K] (U : Submodule K (Vec K)) :
    (Fin 2 → U) →ₗ[K] (Fin 2 → Vec K) where
  toFun x j := (x j).val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Dimension contradiction of W70's U=2 case. -/
theorem w70U_two_impossible
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a*b = 0 → a=0 ∨ b=0)
    (hzdim : finrank K (ZSpace alg η) = 2)
    (hU : finrank K (alg.w70URowSpan η) = 2)
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hphi : finrank K (alg.w70Phi η (fun j => z j)).range ≤ 5)
    (lam : Vec K →ₗ[K] alg.w70URowSpan η →ₗ[K] K)
    (fMap : ZSpace alg η →ₗ[K] coordinateHyperplane η)
    (hfactor : ∀ (w : ZSpace alg η) (a : Vec K) (s : alg.w70URowSpan η),
        alg.w70BlockValue η w a s.val = lam a s • fMap w) : False := by
  classical
  let F := coordinateHyperplane η
  let U := alg.w70URowSpan η
  let Z := ZSpace alg η
  let φ := alg.w70Phi η (fun j => z j)
  let φU := φ.comp (w70EmbedPhiRows U)
  obtain ⟨hf,hlamsurj⟩ := alg.w70U_two_factors_full η hη h1 hnz hzdim hU lam fMap hfactor
  have hPhiRead (s : Fin 2 → U) (a : Vec K) :
      φU s a = (∑ j, lam a (s j) • fMap (z j)).val := by
    change alg.w70Phi η (fun j => z j) (fun j => (s j).val) a = _
    rw [alg.w70Phi_apply, Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hh := congrArg Subtype.val (hfactor (z j) a (s j))
    simpa [w70BlockValue,hyperplaneSecondConductorFamily,
      secondConductorLinearFamily_apply] using hh
  have hφUi : Function.Injective φU := by
    apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    funext j
    apply Subtype.ext
    funext p
    let δ : U →ₗ[K] K := (LinearMap.proj p).comp U.subtype
    obtain ⟨a,ha⟩ := hlamsurj δ
    have hzero := DFunLike.congr_fun hs a
    rw [hPhiRead,LinearMap.zero_apply] at hzero
    have hzero' : ∑ k, lam a (s k) • fMap (z k) = 0 := Subtype.ext hzero
    have hli := z.linearIndependent.map' fMap (LinearMap.ker_eq_bot.mpr hf)
    have hh := Fintype.linearIndependent_iff.mp hli (fun k => lam a (s k)) hzero' j
    rw [ha] at hh
    exact hh
  have hφUdim : finrank K φU.range = 4 := by
    rw [LinearMap.finrank_range_of_inj hφUi]
    have hU' : finrank K U = 2 := hU
    simp [Module.finrank_pi_fintype,hU']
  have hlamker : lam.ker ≠ ⊥ := by
    intro hbot
    have hh := lam.finrank_range_add_finrank_ker
    change finrank K U = 2 at hU
    rw [LinearMap.range_eq_top.mpr hlamsurj,finrank_top,Module.finrank_linearMap,
      finrank_self,hU,hbot,finrank_bot,Module.finrank_pi,Fintype.card_fin] at hh
    omega
  obtain ⟨a₀,ha₀,ha₀ne⟩ := lam.ker.ne_bot_iff.mp hlamker
  have hazero : lam a₀=0 := LinearMap.mem_ker.mp ha₀
  have hUne : U ≠ ⊤ := by
    intro hT
    change finrank K U = 2 at hU
    rw [hT,finrank_top,Module.finrank_pi,Fintype.card_fin] at hU
    omega
  obtain ⟨s₁,_,hs₁⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hUne)
  let Q : Z →ₗ[K] Vec K :=
    (LinearMap.applyₗ s₁).comp ((LinearMap.applyₗ a₀).comp
      (alg.hyperplaneSecondConductorFamily η))
  have hQi : Function.Injective Q := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have hkill : U ≤ (alg.hyperplaneSecondConductorFamily η w a₀).ker := by
      intro s hs
      have hh := congrArg Subtype.val (hfactor w a₀ ⟨s,hs⟩)
      rw [hazero,LinearMap.zero_apply,zero_smul] at hh
      exact LinearMap.mem_ker.mpr hh
    have hspan : U ⊔ Submodule.span K {s₁} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Submodule.finrank_sup_span_singleton hs₁]
      change finrank K U = 2 at hU
      simp [hU,Module.finrank_pi]
    have hk : (alg.hyperplaneSecondConductorFamily η w a₀).ker = ⊤ := by
      apply top_unique
      rw [← hspan]
      apply sup_le hkill
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hw)
    have hzero := LinearMap.ker_eq_top.mp hk
    exact (alg.hyperplaneSecondConductorFamily_nz η hη h1 hnz w a₀ hzero).resolve_right ha₀ne
  let E : (Vec K →ₗ[K] Vec K) →ₗ[K] Vec K := LinearMap.applyₗ a₀
  let R := φ.range
  let E' := E.domRestrict R
  have huKer : φU.range ≤ R ⊓ E.ker := by
    rintro _ ⟨s,rfl⟩
    constructor
    · exact ⟨w70EmbedPhiRows U s,rfl⟩
    · apply LinearMap.mem_ker.mpr
      change φU s a₀ = 0
      rw [hPhiRead]
      simp [hazero]
  have hKerDim := Submodule.finrank_mono huKer
  rw [hφUdim] at hKerDim
  have hEq : finrank K E'.ker = finrank K ↥(R ⊓ E.ker) := by
    change finrank K (E.domRestrict R).ker = _
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq R,
      Submodule.map_comap_subtype]
  rw [← hEq] at hKerDim
  have hqRange : Q.range ≤ E'.range := by
    rintro _ ⟨w,rfl⟩
    let s : Fin 2 → Vec K := fun j => z.repr w j • s₁
    refine ⟨⟨φ s,⟨s,rfl⟩⟩,?_⟩
    change alg.w70Phi η (fun j => z j) s a₀ = Q w
    rw [alg.w70Phi_apply]
    have hzrepr := z.sum_repr w
    conv_rhs => rw [← hzrepr, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (z.repr w j • s₁) ᵥ*
      (alg.secondConductorMatrix F (z j) (hyperplaneInput η a₀)).val =
        Q (z.repr w j • z j)
    rw [map_smul, smul_vecMul]
    congr 1
    simp [Q, F, hyperplaneSecondConductorFamily, secondConductorLinearFamily_apply,
      Matrix.vecMulLinear_apply]
  have hEDim := Submodule.finrank_mono hqRange
  change finrank K Z = 2 at hzdim
  rw [LinearMap.finrank_range_of_inj hQi, hzdim] at hEDim
  have hRankNull := xi_nullity K R (Vec K) E'
  change finrank K E'.range + finrank K E'.ker = finrank K R at hRankNull
  change finrank K R ≤ 5 at hphi
  omega

/-- Section 3 actual Xi surjectivity, assuming the established rank bounds. -/
theorem w70Xi_surjective_of_dim_five
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a*b = 0 → a=0 ∨ b=0)
    (hzdim : finrank K (ZSpace alg η) = 2)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hK : finrank K (alg.w70K η) = 5)
    (hphi : finrank K (alg.w70Phi η (fun j => z j)).range ≤ 5) :
    Function.Surjective ((w70Xi K).domRestrict (alg.w70E η)) := by
  classical
  rcases alg.w70Xi_surj_or_U_dim_two η hK with hsurj | hU
  · exact hsurj
  · obtain ⟨lam,fMap,hfactor⟩ := alg.w70ActualRestrictedFamily_factor η f z hK hU
    exact False.elim (alg.w70U_two_impossible η hη h1 hnz hzdim hU z hphi lam fMap hfactor)

end MMRank.ExactAlgorithm

