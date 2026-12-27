import R21.D4R21W70XiSpan
set_option autoImplicit false


set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm
private abbrev Vec (K : Type*) := Fin 3 → K
private noncomputable abbrev ZSpace {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) :
    Submodule K (I → K) :=
  conductor (R := K) (A := I → K)
    (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))

/-- Inclusion of three rows in the actual shared row span U. -/
def w70EmbedURows {K : Type*} [Field K] (U : Submodule K (Vec K)) :
    (Fin 3 → U) →ₗ[K] (Fin 3 → Vec K) where
  toFun x p := (x p).val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem w70EmbedURows_injective {K : Type*} [Field K] (U : Submodule K (Vec K)) :
    Function.Injective (w70EmbedURows U) := by
  intro x y h
  funext p
  apply Subtype.ext
  exact congrFun h p

theorem w70K_le_embed_URows_range {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) :
    alg.w70K η ≤ (w70EmbedURows (alg.w70URowSpan η)).range := by
  intro σ hσ
  refine ⟨fun p => ⟨σ p, ?_⟩,rfl⟩
  exact (le_iSup (fun p : Fin 3 => (alg.w70K η).map (LinearMap.proj p)) p)
    ⟨σ,hσ,rfl⟩

noncomputable def w70RestrictedAggregate {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    (Fin 3 → alg.w70URowSpan η) →ₗ[K] (Fin 2 × Fin 2 → K) :=
  (alg.w70Aggregate η f z).comp (w70EmbedURows (alg.w70URowSpan η))

/-- Restricting the domain to three U-rows gives a six-dimensional space
    whose actual common kernel still has dimension five. -/
theorem w70RestrictedAggregate_rank_one {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hK : finrank K (alg.w70K η) = 5)
    (hU : finrank K (alg.w70URowSpan η) = 2) :
    finrank K (alg.w70RestrictedAggregate η f z).range = 1 := by
  let U := alg.w70URowSpan η
  let emb := w70EmbedURows U
  let A := alg.w70Aggregate η f z
  let T := A.comp emb
  have hkerMap : T.ker.map emb = alg.w70K η := by
    change ((A.comp emb).ker).map emb = alg.w70K η
    rw [LinearMap.ker_comp,← alg.w70K_eq_aggregate_ker η f z]
    exact Submodule.map_comap_eq_self (alg.w70K_le_embed_URows_range η)
  have hEq := (Submodule.equivMapOfInjective emb (w70EmbedURows_injective U) T.ker).finrank_eq
  rw [hkerMap,hK] at hEq
  have hd := T.finrank_range_add_finrank_ker
  change finrank K T.range + finrank K T.ker = finrank K (Fin 3 → U) at hd
  have hdom : finrank K (Fin 3 → U) = 6 := by
    have hh : finrank K U = 2 := hU
    simp [Module.finrank_pi_fintype,hh,mul_comm]
  rw [hdom,hEq] at hd
  change finrank K T.range = 1
  omega

/-- Explicit rank-one decomposition of the restricted aggregate. -/
theorem w70RestrictedAggregate_factor {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hK : finrank K (alg.w70K η) = 5)
    (hU : finrank K (alg.w70URowSpan η) = 2) :
    ∃ (ψ : (Fin 3 → alg.w70URowSpan η) →ₗ[K] K) (y : Fin 2 × Fin 2 → K),
      y ≠ 0 ∧ ∀ σ, alg.w70RestrictedAggregate η f z σ = ψ σ • y := by
  classical
  let A := alg.w70RestrictedAggregate η f z
  have hr := alg.w70RestrictedAggregate_rank_one η f z hK hU
  change finrank K A.range = 1 at hr
  have hne : A.range ≠ ⊥ := by intro hb; rw [hb,finrank_bot] at hr; omega
  obtain ⟨y,hy,hy0⟩ := A.range.ne_bot_iff.mp hne
  obtain ⟨ij,hij⟩ := Function.ne_iff.mp hy0
  let ψ : (Fin 3 → alg.w70URowSpan η) →ₗ[K] K :=
    (y ij)⁻¹ • ((LinearMap.proj ij).comp A)
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hr hy hy0
  refine ⟨ψ,y,hy0,?_⟩
  intro σ
  change A σ = ψ σ • y
  have hm : A σ ∈ Submodule.span K {y} := by rw [← hspan]; exact ⟨σ,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have hψ : ψ σ = c := by
    change (y ij)⁻¹ * A σ ij = c
    have hij' : y ij ≠ 0 := by simpa using hij
    rw [← hc]
    simp [smul_eq_mul, mul_inv_cancel₀ hij', mul_comm, mul_left_comm, mul_assoc]
  rw [hψ,hc]

/-- A rank-one row input a⊗s with s in the actual common row span. -/
def w70OuterURows {K : Type*} [Field K] (U : Submodule K (Vec K)) :
    Vec K →ₗ[K] U →ₗ[K] (Fin 3 → U) where
  toFun a :=
    { toFun s p := a p • s
      map_add' := by intro s t; funext p; simp [smul_add]
      map_smul' := by intro c s; funext p; exact smul_comm (a p) c s }
  map_add' := by intro a b; ext s p; simp [add_smul]
  map_smul' := by intro c a; ext s p; simp [smul_smul]

theorem w70RestrictedAggregate_outer_read
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) (a : Vec K)
    (s : alg.w70URowSpan η) (α j : Fin 2) :
    alg.w70RestrictedAggregate η f z (w70OuterURows (alg.w70URowSpan η) a s) (α,j) =
      f.repr (alg.w70BlockValue η (z j) a s.val) α := by
  classical
  let σ : Fin 3 → Vec K := fun p => a p • s.val
  change alg.w70Aggregate η f z σ (α,j) = _
  rw [alg.w70Aggregate_eq_contract_basis_coords]
  suffices hh : alg.w70ContractBasisValue η (z j) σ =
      alg.w70BlockValue η (z j) a s.val by rw [hh]
  apply Subtype.ext
  rw [alg.w70ContractBasisValue_val]
  let L := (alg.hyperplaneSecondConductorFamily η (z j)).flip s.val
  have hsum : ∑ p, a p • Pi.single p (1 : K) = a := by
    ext p
    simp [Pi.single_apply]
  have hL (p : Fin 3) : s.val ᵥ*
      (alg.secondConductorMatrix (coordinateHyperplane η) (z j)
        (hyperplaneInput η (Pi.single p 1))).val = L (Pi.single p 1) := by
    simp [L,hyperplaneSecondConductorFamily,secondConductorLinearFamily_apply]
  change (∑ p, (a p • s.val) ᵥ*
    (alg.secondConductorMatrix (coordinateHyperplane η) (z j)
      (hyperplaneInput η (Pi.single p 1))).val) = _
  simp_rw [smul_vecMul,hL,← map_smul L]
  rw [← map_sum L,hsum]
  rfl

/-- The rank-one restriction factors the actual family, not only a chosen
    model of its four blocks. -/
theorem w70ActualRestrictedFamily_factor
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hK : finrank K (alg.w70K η) = 5)
    (hU : finrank K (alg.w70URowSpan η) = 2) :
    ∃ (lam : Vec K →ₗ[K] alg.w70URowSpan η →ₗ[K] K)
      (fMap : ZSpace alg η →ₗ[K] coordinateHyperplane η),
      ∀ (w : ZSpace alg η) (a : Vec K) (s : alg.w70URowSpan η),
        alg.w70BlockValue η w a s.val = lam a s • fMap w := by
  classical
  obtain ⟨ψ,y,hy,hyfactor⟩ := alg.w70RestrictedAggregate_factor η f z hK hU
  let U := alg.w70URowSpan η
  let lam : Vec K →ₗ[K] U →ₗ[K] K :=
    { toFun a := ψ.comp (w70OuterURows U a)
      map_add' := by intro a b; ext s; simp
      map_smul' := by intro c a; ext s; simp }
  let cols (j : Fin 2) : coordinateHyperplane η := ∑ α, y (α,j) • f α
  let fMap : ZSpace alg η →ₗ[K] coordinateHyperplane η :=
    { toFun w := ∑ j, z.repr w j • cols j
      map_add' := by intro w₀ w₁; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro c w; simp [Finset.smul_sum,smul_smul] }
  refine ⟨lam,fMap,?_⟩
  intro w a s
  let G : ZSpace alg η →ₗ[K] coordinateHyperplane η :=
    ((LinearMap.applyₗ s.val).comp
      ((LinearMap.applyₗ a).comp (alg.hyperplaneSecondConductorFamily η))).codRestrict
        (coordinateHyperplane η) (fun w => alg.hyperplaneSecondConductorFamily_mem η w a s.val)
  have hG : G = (lam a s) • fMap := by
    apply z.ext
    intro j
    apply f.repr.injective
    ext α
    have hh := congrFun (hyfactor (w70OuterURows U a s)) (α,j)
    rw [alg.w70RestrictedAggregate_outer_read] at hh
    have hfMapj : fMap (z j) = cols j := by
      fin_cases j <;> simp [fMap, Finsupp.single_apply]
    have hcol : f.repr (cols j) α = y (α,j) := by
      fin_cases α <;>
        simp [cols, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
    change f.repr (alg.w70BlockValue η (z j) a s.val) α =
      f.repr ((lam a s) • fMap (z j)) α
    rw [hfMapj,map_smul,Finsupp.smul_apply,hcol]
    exact hh
  exact DFunLike.congr_fun hG w

end MMRank.ExactAlgorithm
