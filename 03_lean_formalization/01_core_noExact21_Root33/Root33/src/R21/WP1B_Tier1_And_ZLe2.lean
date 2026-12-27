import R21.D4R21W70RankFiveR2
import R21.D4R21W70XiContradiction
import R21.D4R21W70AtomAllChar
import Cap.WP1A_PlaneCapSevenComplete
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
set_option autoImplicit false




set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm

private abbrev T1Vec (K : Type*) := Fin 3 → K
private abbrev T1Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private noncomputable abbrev T1ZSpace {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K) :
    Submodule K (I → K) :=
  conductor (R := K) (A := I → K)
    (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))



/-- Any finite commuting family of endomorphisms of a nontrivial finite-dimensional vector
    space over an algebraically closed field admits a nonzero simultaneous eigenvector. -/
private theorem exists_common_eigenvector_of_commute {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
      (f : Fin n → (V →ₗ[K] V)),
      (∀ a b : Fin n, f a ∘ₗ f b = f b ∘ₗ f a) →
      ∃ v : V, v ≠ 0 ∧ ∀ a : Fin n, ∃ μ : K, f a v = μ • v := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ _ _
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, fun a => Fin.elim0 a⟩
  | succ n ih =>
    intro V _ _ _ _ f hcomm
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (f 0)
    obtain ⟨v₀, hv₀⟩ := hμ₀.exists_hasEigenvector
    let E : Submodule K V := (f 0 - μ₀ • LinearMap.id).ker
    have hv₀E : v₀ ∈ E := by
      apply LinearMap.mem_ker.mpr
      simp [hv₀.apply_eq_smul]
    haveI : Nontrivial E :=
      ⟨⟨⟨v₀, hv₀E⟩, 0, fun h => hv₀.2 (congrArg Subtype.val h)⟩⟩
    let g : Fin n → (E →ₗ[K] E) := fun k =>
      { toFun := fun x => ⟨f k.succ x.val, by
          apply LinearMap.mem_ker.mpr
          have hx0 : f 0 x.val = μ₀ • x.val := by
            have hx := LinearMap.mem_ker.mp x.property
            change (f 0 - μ₀ • (LinearMap.id : V →ₗ[K] V)) x.val = 0 at hx
            rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              sub_eq_zero] at hx
            exact hx
          have hc := DFunLike.congr_fun (hcomm 0 k.succ) x.val
          simp only [LinearMap.comp_apply] at hc
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
          rw [hc, hx0, map_smul, sub_self]⟩
        map_add' := fun x y => by apply Subtype.ext; exact map_add (f k.succ) x.val y.val
        map_smul' := fun c x => by apply Subtype.ext; exact map_smul (f k.succ) c x.val }
    have hgcomm : ∀ a b : Fin n, g a ∘ₗ g b = g b ∘ₗ g a := by
      intro a b
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact DFunLike.congr_fun (hcomm a.succ b.succ) x.val
    obtain ⟨vE, hvE0, hvEeig⟩ := ih g hgcomm
    refine ⟨vE.val, fun h => hvE0 (Subtype.ext h), fun a => ?_⟩
    refine Fin.cases ?_ ?_ a
    · refine ⟨μ₀, ?_⟩
      have hv := LinearMap.mem_ker.mp vE.property
      change (f 0 - μ₀ • (LinearMap.id : V →ₗ[K] V)) vE.val = 0 at hv
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hv
      exact hv
    · intro k
      obtain ⟨μ, hμ⟩ := hvEeig k
      exact ⟨μ, congrArg Subtype.val hμ⟩

/-- Over an algebraically closed field, whenever `1 ≤ d = e`, `M * D = D ≠ ⊥` yields a
    simultaneous `M`-eigenvector `d_* ∈ D`, i.e. an actual `IsPointWord` in `gamma.range`. -/
theorem w70_point_word_of_d_eq_e_pos
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hd_pos : 1 ≤ finrank K (conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))))
    (hde : finrank K (conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) =
      finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
        conductor alg.toCoefficients.gamma.range
          (alg.toCoefficients.alphaOn (coordinateHyperplane η)))) :
    ∃ C : T1Mat K, IsPointWord (alg.toCoefficients.alphaOn (coordinateHyperplane η))
      (alg.toCoefficients.gamma C) := by
  classical
  let M := alg.toCoefficients.alphaOn (coordinateHyperplane η)
  let N := alg.toCoefficients.gamma.range
  let D := conductor N M
  have hDle : D ≤ M * D := le_mul_of_one_mem M D h1
  have hDeq : M * D = D := (Submodule.eq_of_le_of_finrank_eq hDle hde).symm
  have hDpos : 0 < finrank K D := by
    change 1 ≤ finrank K (conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) at hd_pos
    change 0 < finrank K (conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)))
    omega
  haveI : Nontrivial D := Module.nontrivial_of_finrank_pos hDpos
  let bM := Module.finBasis K M
  let mulOp (k : Fin (finrank K M)) : D →ₗ[K] D :=
    { toFun := fun d => ⟨(bM k).val * d.val, by
        have hmem : (bM k).val * d.val ∈ M * D :=
          Submodule.mul_mem_mul (bM k).property d.property
        rwa [hDeq] at hmem⟩
      map_add' := fun x y => by apply Subtype.ext; simp [mul_add]
      map_smul' := fun c x => by apply Subtype.ext; simp [mul_smul_comm] }
  have hcomm : ∀ a b : Fin (finrank K M), mulOp a ∘ₗ mulOp b = mulOp b ∘ₗ mulOp a := by
    intro a b
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (bM a).val * ((bM b).val * x.val) = (bM b).val * ((bM a).val * x.val)
    ring
  obtain ⟨d, hd0, heig⟩ := exists_common_eigenvector_of_commute (finrank K M) mulOp hcomm
  choose μ hμ using heig
  have hd_val0 : d.val ≠ 0 := fun h => hd0 (Subtype.ext h)
  obtain ⟨C, hC⟩ := conductor_le_of_one_mem N M h1 d.property
  refine ⟨C, ?_⟩
  change IsPointWord M (alg.toCoefficients.gamma C)
  rw [hC]
  refine ⟨hd_val0, ?_⟩
  intro m hm
  let mM : M := ⟨m, hm⟩
  refine ⟨∑ k, bM.repr mM k * μ k, ?_⟩
  have hsum : m = ∑ k, bM.repr mM k • (bM k).val := by
    have hr : (∑ k, bM.repr mM k • bM k).val = mM.val :=
      congrArg Subtype.val (bM.sum_repr mM)
    rw [Submodule.coe_sum] at hr
    simp_rw [Submodule.coe_smul] at hr
    exact hr.symm
  calc
    m * d.val = (∑ k, bM.repr mM k • (bM k).val) * d.val := by rw [hsum]
    _ = ∑ k, bM.repr mM k • ((bM k).val * d.val) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          rw [smul_mul_assoc]
    _ = ∑ k, (bM.repr mM k * μ k) • d.val := by
          apply Finset.sum_congr rfl
          intro k _
          have hμk : (bM k).val * d.val = μ k • d.val := congrArg Subtype.val (hμ k)
          rw [hμk, smul_smul]
    _ = (∑ k, bM.repr mM k * μ k) • d.val := by rw [Finset.sum_smul]

/-- **WP1B Tier-1 (4 branches at `z = 2`)**: P0-free exclusion of ALL `1 ≤ d = e, z = 2`
    branches (`#18 (4,4,2)`, `#27 (3,3,2)`, `#38 (2,2,2)`, `#42 (1,1,2)`) at length 21. -/
theorem w70_d_eq_e_pos_z_eq_two_impossible
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (h : alg.NormalizedHyperplaneCore)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hd_pos : 1 ≤ finrank K (conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn h.F)))
    (hde : finrank K (conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn h.F)) =
      finrank K (alg.toCoefficients.alphaOn h.F *
        conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn h.F)))
    (hz : finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) = 2) : False := by
  classical
  obtain ⟨η, hη, hF, _⟩ := h.generic_column
  let F := coordinateHyperplane η
  let Z := T1ZSpace alg η
  have hFdim : finrank K F = 2 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    simp only [Fintype.card_fin] at hh
    change finrank K F + 1 = 3 at hh
    omega
  have hZdim : finrank K Z = 2 := by
    change finrank K (conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 2
    rwa [← hF]
  let f := Module.finBasisOfFinrankEq K F hFdim
  let z := Module.finBasisOfFinrankEq K Z hZdim
  have hstrict := alg.w70ActualPhi_rank_strict η hη hl h hF hsquare hZdim z
  have hK := alg.w70K_dim_five_of_strict_ranks η hη
    (hF ▸ h.one_mem) (hF ▸ h.restricted_nz) f z hstrict
  have hZne : conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hz
    omega
  have hphi := alg.w70_phi_rank_le_five η h hF hsquare hl hZne (fun j => z j)
  have hXi := alg.w70Xi_surjective_of_dim_five η hη
    (hF ▸ h.one_mem) (hF ▸ h.restricted_nz) hZdim f z hK hphi
  obtain ⟨C, hp⟩ := alg.w70_point_word_of_d_eq_e_pos η (hF ▸ h.one_mem)
    (hF ▸ hd_pos) (hF ▸ hde)
  exact alg.w70_point_word_contradiction η hη hl (hF ▸ h.one_mem) C hp hK hXi



/-- At length 21, the common contraction kernel `w70K η` always has dimension at least `5`
    (valid for ANY `dim Z`, including `dim Z = 3`). -/
theorem w70_K_finrank_ge_five_of_len21
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : T1Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21) :
    5 ≤ finrank K (alg.w70K η) := by
  classical
  by_contra hlt
  have hle4 : finrank K (alg.w70K η) ≤ 4 := by omega
  have hbud := alg.w70Gamma_on_E_budget η hη
  rw [hl] at hbud
  by_cases h4 : finrank K (alg.w70K η) = 4
  · rw [h4] at hbud
    have hE0 : finrank K ((alg.w70E η).map (alg.w70Gamma η)) = 0 := by omega
    have hEbot : (alg.w70E η).map (alg.w70Gamma η) = ⊥ := Submodule.finrank_eq_zero.mp hE0
    have hKne : alg.w70K η ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at h4
      omega
    obtain ⟨σ, hσK, hσ0⟩ := (alg.w70K η).ne_bot_iff.mp hKne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hσ0
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hj₀
    let C : Fin 3 → T1Mat K := fun j p s => if p = j₀ then σ j s else 0
    have hCE : C ∈ alg.w70E η := by
      intro p
      by_cases hp : p = j₀
      · subst hp
        have hrow : (fun j => (C j).row p) = σ := by
          funext j s
          simp [C, Matrix.row]
        rw [hrow]
        exact hσK
      · have hrow : (fun j => (C j).row p) = 0 := by
          funext j s
          simp [C, Matrix.row, hp]
        rw [hrow]
        exact (alg.w70K η).zero_mem
    have hΓ0 : alg.w70Gamma η C = 0 := by
      have hm : alg.w70Gamma η C ∈ (alg.w70E η).map (alg.w70Gamma η) := ⟨C, hCE, rfl⟩
      rw [hEbot] at hm
      exact hm
    have hXi0 : w70Xi K C = 0 :=
      LinearMap.mem_ker.mp ((alg.w70Gamma_ker_le_Xi_ker η hη) (LinearMap.mem_ker.mpr hΓ0))
    have hval : w70Xi K C s₀ = σ j₀ s₀ := by
      change (∑ j : Fin 3, (C j).row j) s₀ = σ j₀ s₀
      simp [C, Matrix.row, Finset.sum_ite_eq']
    exact hs₀ (hval.symm.trans (congrFun hXi0 s₀))
  · omega

/-- Block linear map `T_{α, z} : P* → S` for an arbitrary pair `z : Fin 2 → T1ZSpace alg η`. -/
noncomputable def w70SubBlockLin {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Fin 2 → T1ZSpace alg η) (α j : Fin 2) : T1Vec K →ₗ[K] T1Vec K where
  toFun a s := f.repr (alg.w70BlockValue η (z j) a (Pi.single s 1)) α
  map_add' := fun a b => by funext s; rw [alg.w70BlockValue_add_input]; simp
  map_smul' := fun c a => by funext s; rw [alg.w70BlockValue_smul_input]; simp

noncomputable def w70SubBlocks {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Fin 2 → T1ZSpace alg η) : Fin 2 → Fin 2 → T1Mat K :=
  fun α j => LinearMap.toMatrix' (alg.w70SubBlockLin η f z α j)

private theorem w70SubBlock_entry_eq {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Fin 2 → T1ZSpace alg η) (α j : Fin 2) (p r : Fin 3) :
    f.repr (alg.w70BlockValue η (z j) (Pi.single p 1) (Pi.single r 1)) α =
      alg.w70SubBlocks η f z α j r p := by
  have hh := congrFun (LinearMap.toMatrix'_mulVec (alg.w70SubBlockLin η f z α j) (Pi.single p 1)) r
  rw [Matrix.mulVec_single_one] at hh
  exact hh.symm

private theorem w70SubBlocks_nonzeroFamily {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η), a * b = 0 → a = 0 ∨ b = 0)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Fin 2 → T1ZSpace alg η) (hz : LinearIndependent K z) :
    MMRank.W70.nonzeroFamily (alg.w70SubBlocks η f z) := by
  classical
  intro a w hzero
  let z₀ : T1ZSpace alg η := ∑ j, w j • z j
  have hcoord (s : Fin 3) : alg.w70BlockValue η z₀ a (Pi.single s 1) = 0 := by
    apply f.repr.injective
    ext α
    have hexp : alg.w70BlockValue η z₀ a (Pi.single s 1) =
        ∑ j, w j • alg.w70BlockValue η (z j) a (Pi.single s 1) := by
      apply Subtype.ext
      simp [w70BlockValue, z₀, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [hexp, map_sum, map_zero, Finsupp.finsetSum_apply]
    have hh := congrFun (hzero α) s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      w70SubBlocks, LinearMap.toMatrix'_mulVec, w70SubBlockLin, LinearMap.coe_mk,
      AddHom.coe_mk] at hh
    simpa [Finsupp.smul_apply, smul_eq_mul] using hh
  have hkill : alg.hyperplaneSecondConductorFamily η z₀ a = 0 := by
    apply LinearMap.ext
    intro v
    have hsum : ∑ s : Fin 3, v s • Pi.single s (1 : K) = v := by
      ext s
      simp [Pi.single_apply]
    rw [← hsum, map_sum]
    apply Finset.sum_eq_zero
    intro s _
    rw [map_smul]
    have hv0 : alg.hyperplaneSecondConductorFamily η z₀ a (Pi.single s 1) = 0 :=
      congrArg Subtype.val (hcoord s)
    rw [hv0, smul_zero]
  rcases alg.hyperplaneSecondConductorFamily_nz η hη h1 hnz z₀ a hkill with hz₀ | ha
  · right
    funext j
    exact Fintype.linearIndependent_iff.mp hz w hz₀ j
  · exact Or.inl ha

private noncomputable def w70SubMu {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K)
    (z : Fin 2 → T1ZSpace alg η) :
    (Fin 2 → T1Vec K) →ₗ[K] matricesInto (S := Fin 3) (coordinateHyperplane η) where
  toFun a := ∑ j, alg.secondConductorMatrix (coordinateHyperplane η) (z j)
    (hyperplaneInput η (a j))
  map_add' := fun a b => by simp [map_add, Finset.sum_add_distrib]
  map_smul' := fun c a => by simp [map_smul, Finset.smul_sum]

private theorem w70SubMu_beta_read {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K)
    (z : Fin 2 → T1ZSpace alg η) (a : Fin 2 → T1Vec K) :
    alg.toCoefficients.beta (alg.w70SubMu η z a).val =
      ∑ j, alg.toCoefficients.alpha (hyperplaneInput η (a j)).val * (z j).val := by
  simp [w70SubMu, Submodule.coe_sum, map_sum, alg.beta_secondConductorMatrix]

private theorem w70SubMu_range_beta_eq_product {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K) (hη : η ≠ 0)
    (z : Fin 2 → T1ZSpace alg η) :
    ((alg.toCoefficients.beta.comp (matricesInto (S := Fin 3) (coordinateHyperplane η)).subtype).comp
      (alg.w70SubMu η z)).range =
      alg.toCoefficients.alphaOn (coordinateHyperplane η) *
        Submodule.span K (Set.range fun j : Fin 2 => (z j).val) := by
  classical
  let F := coordinateHyperplane η
  let M := alg.toCoefficients.alphaOn F
  let Z' := Submodule.span K (Set.range fun j : Fin 2 => (z j).val)
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    change alg.toCoefficients.beta (alg.w70SubMu η z a).val ∈ M * Z'
    rw [alg.w70SubMu_beta_read]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.mul_mem_mul
      ⟨(hyperplaneInput η (a j)).val, (hyperplaneInput η (a j)).property, rfl⟩
      (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.mul_le.mpr
    intro m hm w hw
    obtain ⟨A, hA, hα⟩ := hm
    obtain ⟨a, ha⟩ := hyperplaneInput_surjective η hη ⟨A, hA⟩
    have hrange : Set.range (fun j : Fin 2 => (z j).val) = {(z 0).val, (z 1).val} := by
      ext x; simp [Fin.exists_fin_two, eq_comm]
    rw [hrange] at hw
    obtain ⟨c0, c1, hc⟩ := Submodule.mem_span_pair.mp hw
    let c : Fin 2 → K := ![c0, c1]
    let aSeq : Fin 2 → T1Vec K := fun j => c j • a
    refine ⟨aSeq, ?_⟩
    change alg.toCoefficients.beta (alg.w70SubMu η z aSeq).val = m * w
    rw [alg.w70SubMu_beta_read, Fin.sum_univ_two]
    have hseq (j : Fin 2) : alg.toCoefficients.alpha (hyperplaneInput η (aSeq j)).val = c j • m := by
      dsimp only [aSeq]
      rw [map_smul, Submodule.coe_smul, map_smul, ha, hα]
    rw [hseq 0, hseq 1, ← hc]
    ext i
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.mul_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

private theorem w70SubBlocks_rank_eq_MZ' {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K) (hη : η ≠ 0)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Fin 2 → T1ZSpace alg η) :
    (MMRank.W70.big (alg.w70SubBlocks η f z)).rank =
      finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
        Submodule.span K (Set.range fun j : Fin 2 => (z j).val)) := by
  classical
  let Bmap := alg.toCoefficients.beta.comp
    (matricesInto (S := Fin 3) (coordinateHyperplane η)).subtype
  let μ := alg.w70SubMu η z
  have hBi : Function.Injective Bmap := alg.beta_injective.comp Subtype.val_injective
  have hi : Function.Injective (Bmap.domRestrict μ.range) := hBi.comp Subtype.val_injective
  have hμrank : finrank K μ.range = finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
      Submodule.span K (Set.range fun j : Fin 2 => (z j).val)) := by
    have hd := LinearMap.finrank_range_of_inj hi
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp,
      alg.w70SubMu_range_beta_eq_product η hη z] at hd
    exact hd.symm
  let L := w70MuCoordRead η f
  have hLinj : Function.Injective L := w70MuCoordRead_injective η f
  have hcoord (a : Fin 2 → T1Vec K) :
      L (μ a) = MMRank.W70.big (alg.w70SubBlocks η f z) *ᵥ (fun x : Fin 2 × Fin 3 => a x.1 x.2) := by
    funext r
    rcases r with ⟨α, s⟩
    change f.repr ⟨(μ a).val.row s, w70ActualMu_row_mem_F η (μ a) s⟩ α = _
    have hrow : (⟨(μ a).val.row s, w70ActualMu_row_mem_F η (μ a) s⟩ : coordinateHyperplane η) =
        ∑ j : Fin 2, alg.w70BlockValue η (z j) (a j) (Pi.single s 1) := by
      apply Subtype.ext
      simp only [μ, w70SubMu, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
        w70BlockValue, hyperplaneSecondConductorFamily, secondConductorLinearFamily_apply]
      funext q
      simp [Matrix.row, Matrix.sum_apply, Matrix.single_one_vecMul]
    rw [hrow, map_sum, Finsupp.finsetSum_apply]
    have hterm (j : Fin 2) :
        f.repr (alg.w70BlockValue η (z j) (a j) (Pi.single s 1)) α =
          ∑ p : Fin 3, alg.w70SubBlocks η f z α j s p * a j p := by
      have hh := congrFun (LinearMap.toMatrix'_mulVec (alg.w70SubBlockLin η f z α j) (a j)) s
      simpa [w70SubBlocks, w70SubBlockLin, Matrix.mulVec, dotProduct] using hh.symm
    simp_rw [hterm]
    simp [MMRank.W70.big, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hRange : (L.comp μ).range = (MMRank.W70.big (alg.w70SubBlocks η f z)).mulVecLin.range := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun x => a x.1 x.2, (hcoord a).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun j p => x (j, p), hcoord (fun j p => x (j, p))⟩
  have hfin : finrank K (L.comp μ).range = finrank K μ.range := by
    have hi : Function.Injective (L.domRestrict μ.range) :=
      hLinj.comp Subtype.val_injective
    have hfr := LinearMap.finrank_range_of_inj hi
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp] at hfr
    exact hfr
  rw [← Matrix.finrank_range_mulVecLin]
  rw [← hRange, hfin, hμrank]

private theorem w70SubPhi_rank_eq_big_partialTranspose {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : T1Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Fin 2 → T1ZSpace alg η) :
    (MMRank.W70.big (MMRank.W70.partialTranspose (alg.w70SubBlocks η f z))).rank =
      finrank K (alg.w70Phi η z).range := by
  classical
  let φ := alg.w70Phi η z
  have hmem (x : φ.range) (p : Fin 3) : x.val (Pi.single p 1) ∈ coordinateHyperplane η := by
    obtain ⟨s, hs⟩ := x.property
    rw [← hs, alg.w70Phi_apply]
    apply Submodule.sum_mem
    intro j _
    simpa [hyperplaneSecondConductorFamily, secondConductorLinearFamily_apply] using
      alg.hyperplaneSecondConductorFamily_mem η (z j) (Pi.single p 1) (s j)
  let R : φ.range →ₗ[K] (Fin 2 × Fin 3 → K) :=
    { toFun := fun x r => f.repr ⟨x.val (Pi.single r.2 1), hmem x r.2⟩ r.1
      map_add' := fun x y => by
        funext r
        have hadd : (⟨(x + y).val (Pi.single r.2 1), hmem (x + y) r.2⟩ : coordinateHyperplane η) =
            ⟨x.val (Pi.single r.2 1), hmem x r.2⟩ + ⟨y.val (Pi.single r.2 1), hmem y r.2⟩ :=
          Subtype.ext rfl
        change f.repr _ r.1 = _
        rw [hadd, map_add]
        rfl
      map_smul' := fun c x => by
        funext r
        have hsmul : (⟨(c • x).val (Pi.single r.2 1), hmem (c • x) r.2⟩ : coordinateHyperplane η) =
            c • ⟨x.val (Pi.single r.2 1), hmem x r.2⟩ := Subtype.ext rfl
        change f.repr _ r.1 = _
        rw [hsmul, map_smul]
        rfl }
  have hRinj : Function.Injective R := by
    intro x y h
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    have hbasis (p : Fin 3) : x.val (Pi.single p 1) = y.val (Pi.single p 1) := by
      have hF : (⟨x.val (Pi.single p 1), hmem x p⟩ : coordinateHyperplane η) =
          ⟨y.val (Pi.single p 1), hmem y p⟩ := by
        apply f.repr.injective
        ext α
        exact congrFun h (α, p)
      exact congrArg Subtype.val hF
    have hsum : ∑ p : Fin 3, a p • Pi.single p (1 : K) = a := by
      ext p; simp [Pi.single_apply]
    rw [← hsum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul, map_smul, hbasis]
  have hRval (s : Fin 2 → T1Vec K) :
      R ⟨φ s, ⟨s, rfl⟩⟩ =
        MMRank.W70.big (MMRank.W70.partialTranspose (alg.w70SubBlocks η f z)) *ᵥ
          (fun x : Fin 2 × Fin 3 => s x.1 x.2) := by
    funext r
    rcases r with ⟨α, p⟩
    have hexp : (⟨φ s (Pi.single p 1),
        hmem ⟨φ s, LinearMap.mem_range_self φ s⟩ p⟩ : coordinateHyperplane η) =
        ∑ j : Fin 2, ∑ q : Fin 3,
          s j q • alg.w70BlockValue η (z j) (Pi.single p 1) (Pi.single q 1) := by
      apply Subtype.ext
      change alg.w70Phi η z s (Pi.single p 1) = _
      rw [alg.w70Phi_apply]
      simp only [Submodule.coe_sum, Submodule.coe_smul, w70BlockValue,
        hyperplaneSecondConductorFamily, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, secondConductorLinearFamily_apply]
      apply Finset.sum_congr rfl
      intro j _
      have hsj : ∑ q : Fin 3, s j q • Pi.single q (1 : K) = s j := by
        ext q; simp [Pi.single_apply]
      conv_lhs => rw [← hsj, sum_vecMul]
      apply Finset.sum_congr rfl
      intro q _
      rw [smul_vecMul]
      congr 1
    change f.repr _ α = _
    rw [hexp]
    simp [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      alg.w70SubBlock_entry_eq, MMRank.W70.big, MMRank.W70.partialTranspose,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_comm]
  have hRange : R.range =
      (MMRank.W70.big (MMRank.W70.partialTranspose (alg.w70SubBlocks η f z))).mulVecLin.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨s, hs⟩ := x.property
      have he : x = (⟨φ s, ⟨s, rfl⟩⟩ : φ.range) := Subtype.ext hs.symm
      rw [he]
      exact ⟨fun i => s i.1 i.2, (hRval s).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨φ (fun j q => x (j, q)), ⟨fun j q => x (j, q), rfl⟩⟩, hRval (fun j q => x (j, q))⟩
  have hd := LinearMap.finrank_range_of_inj hRinj
  change finrank K R.range = finrank K φ.range at hd
  rw [← Matrix.finrank_range_mulVecLin]
  rw [← hRange]
  exact hd

/-- Exact trace contraction for `W70 §2.2` rank-5 kill (zero transpose ambiguity). -/
private theorem trace_vecMulVec_mul_hyperplaneInput {K : Type*} [Field K]
    (η a v s : T1Vec K) (B : T1Mat K) :
    trace (vecMulVec v s * B * (hyperplaneInput η a).val) =
      (a ⬝ᵥ v) * (s ⬝ᵥ (B *ᵥ η)) := by
  rw [hyperplaneInput_val, Matrix.mul_assoc, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul_vecMulVec]
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]; ring

/-- Subspace `N * Z'` support bound (identical proof to `D4W70NZSupportBound` restricted to
    any nonzero subspace `Z' ≤ Z`). -/
private theorem w70_subspace_NZ_support_bound
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (Z' : Submodule K (I → K))
    (hZ'le : Z' ≤ conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F))
    (hZ'ne : Z' ≠ ⊥) :
    ∃ z₀ ∈ Z', z₀ ≠ 0 ∧
      (∀ z ∈ Z', ∀ i, z₀ i = 0 → z i = 0) ∧
      finrank K (alg.toCoefficients.gamma.range * Z') + 6 ≤
        (SquareDifferentialGenericFull.conductorSupport z₀).card := by
  classical
  let M := alg.toCoefficients.alphaOn h.F
  let N := alg.toCoefficients.gamma.range
  let Z := conductor (alg.toCoefficients.betaInto h.F) M
  obtain ⟨z₀, hz₀, hfull⟩ := MMRank.exists_mem_support_eq Z'
  have hz₀ne : z₀ ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := Z'.ne_bot_iff.mp hZ'ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    intro hzero
    exact ((hfull i).mpr ⟨w, hw, hi⟩) (congrFun hzero i)
  let T := SquareDifferentialGenericFull.conductorSupport z₀
  let rest := SquareDifferentialRankBridge.labelRestrict (Subtype.val : ↥T → I) (K := K)
  have houtside_Z' : ∀ z ∈ Z', ∀ i, i ∉ T → z i = 0 := by
    intro z hz i hi
    by_contra hzi
    exact hi ((SquareDifferentialGenericFull.mem_conductorSupport z₀ i).mpr
      ((hfull i).mpr ⟨z, hz, hzi⟩))
  have houtside_Z'N : ∀ w ∈ Z' * N, ∀ i, i ∉ T → w i = 0 := by
    let zeroOut : Submodule K (I → K) :=
      { carrier := {w | ∀ i, i ∉ T → w i = 0}
        add_mem' := fun {a b} ha hb i hi => show a i + b i = 0 from by
          rw [ha i hi, hb i hi, add_zero]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c {a} ha i hi => show c * a i = 0 from by
          rw [ha i hi, mul_zero] }
    have hle0 : Z' * N ≤ zeroOut := by
      apply Submodule.mul_le.mpr
      intro z hz n _ i hi
      change z i * n i = 0
      rw [houtside_Z' z hz i hi, zero_mul]
    intro w hw i hi
    exact hle0 hw i hi
  have hinj : Function.Injective (rest.domRestrict (Z' * N)) := by
    intro u v huv
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrFun huv ⟨i, hi⟩
    · rw [houtside_Z'N u.val u.property i hi, houtside_Z'N v.val v.property i hi]
  have hZN_dim : finrank K ((Z' * N).map rest) = finrank K (Z' * N) := by
    have hr := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at hr
    exact hr
  have horth : M * M ≤ coordinateOrthogonal (Z' * N) := by
    have h1 := D4W70NZSupportBound.second_conductor_product_orthogonal_square_rect alg h.F
    intro x hx
    apply Submodule.mem_orthogonalBilin.mpr
    intro y hy
    have hZ'N_le : Z' * N ≤ Z * N :=
      Submodule.mul_le.mpr (fun a ha b hb => Submodule.mul_mem_mul (hZ'le ha) hb)
    exact (Submodule.mem_orthogonalBilin.mp (h1 hx)) y (hZ'N_le hy)
  have horthT : (M.map rest) * (M.map rest) ≤ coordinateOrthogonal ((Z' * N).map rest) := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
    apply Submodule.mem_orthogonalBilin.mpr
    intro y hy
    obtain ⟨zn, hzn, rfl⟩ := Submodule.mem_map.mp hy
    have hdot : dotProduct (rest m₁ * rest m₂) (rest zn) = dotProduct (m₁ * m₂) zn := by
      unfold dotProduct rest SquareDifferentialRankBridge.labelRestrict
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
      calc
        ∑ x : ↥T, m₁ x.val * m₂ x.val * zn x.val
            = ∑ i ∈ T, m₁ i * m₂ i * zn i :=
                Finset.sum_coe_sort T (fun i => m₁ i * m₂ i * zn i)
        _ = ∑ i : I, m₁ i * m₂ i * zn i := by
              apply Finset.sum_subset (Finset.subset_univ T)
              intro i _ hiT
              rw [houtside_Z'N zn hzn i hiT, mul_zero]
    change rest zn ⬝ᵥ (rest m₁ * rest m₂) = 0
    rw [dotProduct_comm, hdot, dotProduct_comm]
    exact Submodule.mem_orthogonalBilin.mp (horth (Submodule.mul_mem_mul hm₁ hm₂)) zn hzn
  have hsub := Submodule.finrank_mono horthT
  rw [finrank_coordinateOrthogonal, Fintype.card_coe, hZN_dim] at hsub
  have hZN_le_T : finrank K (Z' * N) ≤ T.card := by
    rw [← hZN_dim]
    have ht := Submodule.finrank_le ((Z' * N).map rest)
    simpa only [Module.finrank_pi, Fintype.card_coe] using ht
  have hsq : finrank K (M.map rest * M.map rest) = 6 := hsquare z₀ (hZ'le hz₀) hz₀ne
  refine ⟨z₀, hz₀, hz₀ne, ?_, ?_⟩
  · intro z hz i hzi0
    exact houtside_Z' z hz i
      (fun hiT => ((SquareDifferentialGenericFull.mem_conductorSupport z₀ i).mp hiT) hzi0)
  · rw [mul_comm]
    change finrank K (Z' * N) + 6 ≤ T.card
    rw [hsq] at hsub
    omega

/-- **W74 §A / W70 §2.2 on ANY 2D subspace `Z' ≤ Z` at length 21**:
    for ANY linearly independent pair `z : Fin 2 → T1ZSpace alg η`, the 4 blocks
    `w70SubBlocks η f z` are linearly independent (works for BOTH `dim Z = 2` AND `dim Z = 3`!). -/
theorem w70_subspace_blocks_independent
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : T1Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (h : alg.NormalizedHyperplaneCore) (hF : h.F = coordinateHyperplane η)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Fin 2 → T1ZSpace alg η) (hz : LinearIndependent K z) :
    LinearIndependent K (fun ij : Fin 2 × Fin 2 => alg.w70SubBlocks η f z ij.1 ij.2) := by
  classical
  let F := coordinateHyperplane η
  let M := alg.toCoefficients.alphaOn F
  let B := alg.toCoefficients.betaInto F
  let N := alg.toCoefficients.gamma.range
  let Z := T1ZSpace alg η
  let Z' : Submodule K (I → K) := Submodule.span K (Set.range fun j : Fin 2 => (z j).val)
  have h1 : (1 : I → K) ∈ M := by
    change (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η)
    rw [← hF]
    exact h.one_mem
  have hnz : ∀ a ∈ M, ∀ b ∈ B, a * b = 0 → a = 0 ∨ b = 0 := by
    change ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a * b = 0 → a = 0 ∨ b = 0
    rw [← hF]
    exact h.restricted_nz
  have hZ'le : Z' ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (z j).property
  have hz_val_li : LinearIndependent K (fun j : Fin 2 => (z j).val) :=
    hz.map' Z.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hZ'dim : finrank K Z' = 2 := by
    rw [finrank_span_eq_card hz_val_li, Fintype.card_fin]
  have hZ'ne : Z' ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hZ'dim; omega
  have hFdim : finrank K F = 2 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    simp only [Fintype.card_fin] at hh
    change finrank K F + 1 = 3 at hh
    omega
  have hMdim : finrank K M = 3 := by
    change finrank K (alg.toCoefficients.alphaOn F) = 3
    rw [alg.finrank_alphaOn, hFdim]
    decide
  have hZB : Z ≤ B := conductor_le_of_one_mem B M h1
  have h5le : 5 ≤ finrank K (M * Z') := by
    apply SquareDifferentialProductGrowth.two_dimensional_growth M Z' hMdim hZ'dim
    · intro m hm w hw
      exact hnz m hm w (hZB (hZ'le hw))
    · intro w hw hw0
      have hwZ : w ∈ conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F) := by
        rw [hF]; exact hZ'le hw
      have hsq := hsquare w hwZ hw0
      rw [hF] at hsq
      exact hsq
  have hMZ'le6 : finrank K (M * Z') ≤ 6 := by
    have hleB : M * Z' ≤ B :=
      (Submodule.mul_le.mpr (fun a ha b hb => Submodule.mul_mem_mul ha (hZ'le hb))).trans
        (mul_conductor_le M B)
    have hBdim : finrank K B = 6 := by
      change finrank K (alg.toCoefficients.betaInto F) = 6
      rw [alg.finrank_betaInto, hFdim, Fintype.card_fin]
    exact (Submodule.finrank_mono hleB).trans (le_of_eq hBdim)
  have hZne : conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F) ≠ ⊥ := by
    intro hb
    rw [hF] at hb
    have : Z' = ⊥ := eq_bot_iff.mpr (hZ'le.trans (le_of_eq hb))
    exact hZ'ne this
  have hphi_le5 : finrank K (alg.w70Phi η z).range ≤ 5 :=
    alg.w70_phi_rank_le_five η h hF hsquare hl hZne z
  have hstrict : finrank K (alg.w70Phi η z).range < finrank K (M * Z') := by
    by_contra hnot
    have hMZ'5 : finrank K (M * Z') = 5 := by omega
    have hphi5 : finrank K (alg.w70Phi η z).range = 5 := by omega
    -- W70 §2.2 direct equality kill at length 21 (no ExtraWord needed!)
    obtain ⟨z₀, hz₀, hz₀ne, hz₀full, hsupp⟩ :=
      alg.w70_subspace_NZ_support_bound h hsquare Z' (hF ▸ hZ'le) hZ'ne
    change finrank K (N * Z') + 6 ≤
      (SquareDifferentialGenericFull.conductorSupport z₀).card at hsupp
    let φ := alg.w70Phi η z
    let Γ := alg.gammaWordSum (fun j => (z j).val)
    let rows : Γ.ker →ₗ[K] (Fin 3 → φ.ker) :=
      { toFun := fun C p => ⟨fun j => (C.val j).row p,
          LinearMap.mem_ker.mpr (alg.w70_gammaZ_kernel_rows η z C.val
            (LinearMap.mem_ker.mp C.property) p)⟩
        map_add' := fun C D => by funext p; apply Subtype.ext; funext j s; rfl
        map_smul' := fun t C => by funext p; apply Subtype.ext; funext j s; rfl }
    have hRowsInj : Function.Injective rows := by
      intro C D hEq
      apply Subtype.ext
      funext j
      ext p s
      exact congrArg (fun w : Fin 3 → φ.ker => ((w p).val j) s) hEq
    have hΓrange_le : Γ.range ≤ N * Z' := by
      rintro _ ⟨C, rfl⟩
      change ∑ j, alg.toCoefficients.gamma (C j) * (z j).val ∈ N * Z'
      apply Submodule.sum_mem
      intro j _
      exact Submodule.mul_mem_mul ⟨C j, rfl⟩ (Submodule.subset_span ⟨j, rfl⟩)
    have hΓrange_dim : finrank K Γ.range ≤ finrank K (N * Z') := Submodule.finrank_mono hΓrange_le
    have hTle : (SquareDifferentialGenericFull.conductorSupport z₀).card ≤ 21 := by
      rw [← hl]; exact Finset.card_le_univ _
    have hφdim := φ.finrank_range_add_finrank_ker
    have hφdom : finrank K (Fin 2 → T1Vec K) = 6 := by
      simp [Module.finrank_pi_fintype, Module.finrank_pi]
    change finrank K φ.range + finrank K φ.ker = finrank K (Fin 2 → T1Vec K) at hφdim
    rw [hφdom, hphi5] at hφdim
    have hφker1 : finrank K φ.ker = 1 := by omega
    have hΓdim := Γ.finrank_range_add_finrank_ker
    have hΓdom : finrank K (Fin 2 → T1Mat K) = 18 := by
      simp [Module.finrank_pi_fintype, Module.finrank_matrix]
    change finrank K Γ.range + finrank K Γ.ker = finrank K (Fin 2 → T1Mat K) at hΓdim
    rw [hΓdom] at hΓdim
    have hKerLe : finrank K Γ.ker ≤ 3 := by
      have hh := LinearMap.finrank_le_finrank_of_injective hRowsInj
      simpa [Module.finrank_pi_fintype, hφker1] using hh
    have hΓker3 : finrank K Γ.ker = 3 := by omega
    have hT21 : (SquareDifferentialGenericFull.conductorSupport z₀).card = Fintype.card I := by
      rw [hl]; omega
    have hTuniv : SquareDifferentialGenericFull.conductorSupport z₀ = Finset.univ :=
      Finset.eq_univ_of_card _ hT21
    have hFull (i : I) : (z 0).val i ≠ 0 ∨ (z 1).val i ≠ 0 := by
      have hz₀i : z₀ i ≠ 0 :=
        (SquareDifferentialGenericFull.mem_conductorSupport z₀ i).mp
          (by rw [hTuniv]; exact Finset.mem_univ i)
      by_contra! hboth
      have hrange : Set.range (fun j : Fin 2 => (z j).val) = {(z 0).val, (z 1).val} := by
        ext x; simp [Fin.exists_fin_two, eq_comm]
      have hz₀' : z₀ ∈ Submodule.span K ({(z 0).val, (z 1).val} : Set (I → K)) := by
        change z₀ ∈ Submodule.span K (Set.range fun j : Fin 2 => (z j).val) at hz₀
        rwa [hrange] at hz₀
      obtain ⟨c0, c1, hc⟩ := Submodule.mem_span_pair.mp hz₀'
      have hi := congrFun hc i
      simp [hboth.1, hboth.2] at hi
      exact hz₀i hi.symm
    have hRowsSurj : Function.Surjective rows := by
      have hfeq : finrank K Γ.ker = finrank K (Fin 3 → φ.ker) := by
        rw [hΓker3]
        simp [Module.finrank_pi_fintype, hφker1]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfeq).mp hRowsInj
    have hφker_ne : φ.ker ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hφker1; omega
    obtain ⟨σ, hσker, hσ0⟩ := φ.ker.ne_bot_iff.mp hφker_ne
    have hΓvec (v : T1Vec K) :
        ∑ j : Fin 2, alg.toCoefficients.gamma (vecMulVec v (σ j)) * (z j).val = 0 := by
      obtain ⟨C, hCrows⟩ := hRowsSurj (fun p => v p • ⟨σ, hσker⟩)
      have hCeq (j : Fin 2) : C.val j = vecMulVec v (σ j) := by
        ext p s
        have hp := congrArg (fun w : Fin 3 → φ.ker => ((w p).val j) s) hCrows
        simpa [rows, Matrix.row, vecMulVec_apply] using hp
      have hCker : alg.gammaWordSum (fun j => (z j).val) C.val = 0 :=
        LinearMap.mem_ker.mp C.property
      change ∑ j : Fin 2, alg.toCoefficients.gamma (C.val j) * (z j).val = 0 at hCker
      simpa only [hCeq] using hCker
    -- Extract the rank-5 product relation `read a₀ * z 1 = read a₁ * z 0` with `a₀, a₁` LI.
    let read (a : T1Vec K) : I → K := alg.toCoefficients.alpha (hyperplaneInput η a).val
    have hRead (a : T1Vec K) : read a ∈ M :=
      ⟨(hyperplaneInput η a).val, (hyperplaneInput η a).property, rfl⟩
    have hReadInj : Function.Injective read := fun a b hab =>
      hyperplaneInput_injective η hη (Subtype.ext (alg.alpha_injective hab))
    let A := (alg.toCoefficients.beta.comp (matricesInto (S := Fin 3) F).subtype).comp
      (alg.w70SubMu η z)
    have hArank : finrank K A.range = 5 := by
      change finrank K ((alg.toCoefficients.beta.comp
        (matricesInto (S := Fin 3) (coordinateHyperplane η)).subtype).comp
        (alg.w70SubMu η z)).range = 5
      rw [alg.w70SubMu_range_beta_eq_product η hη z]
      exact hMZ'5
    have hAdim := A.finrank_range_add_finrank_ker
    have hAdom : finrank K (Fin 2 → T1Vec K) = 6 := by
      simp [Module.finrank_pi_fintype, Module.finrank_pi]
    change finrank K A.range + finrank K A.ker = finrank K (Fin 2 → T1Vec K) at hAdim
    rw [hArank, hAdom] at hAdim
    have hAker_ne : A.ker ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hAdim; omega
    obtain ⟨u, hu, hu0⟩ := A.ker.ne_bot_iff.mp hAker_ne
    have hsum := LinearMap.mem_ker.mp hu
    change alg.toCoefficients.beta (alg.w70SubMu η z u).val = 0 at hsum
    rw [alg.w70SubMu_beta_read, Fin.sum_univ_two] at hsum
    let a₀ : T1Vec K := u 1
    let a₁ : T1Vec K := -u 0
    have hrel : read a₀ * (z 1).val = read a₁ * (z 0).val := by
      funext i
      have hi := congrFun hsum i
      change read (u 0) i * (z 0).val i + read (u 1) i * (z 1).val i = 0 at hi
      have hneg : read (-u 0) i = -(read (u 0) i) := by
        simp [read, map_neg]
      change read (u 1) i * (z 1).val i = read (-u 0) i * (z 0).val i
      rw [hneg]
      linear_combination hi
    have hz0ne : (z 0).val ≠ 0 := hz_val_li.ne_zero 0
    have ha₀ne : a₀ ≠ 0 := by
      intro ha0
      have hm0 : read a₀ = 0 := by rw [ha0]; simp [read]
      have hp : read a₁ * (z 0).val = 0 := by rw [← hrel, hm0, zero_mul]
      have hm1 : read a₁ = 0 := (hnz (read a₁) (hRead a₁) _ (hZB (z 0).property) hp).resolve_right hz0ne
      have ha1 : a₁ = 0 := hReadInj (by simpa [read] using hm1)
      apply hu0
      funext j
      fin_cases j
      · exact neg_eq_zero.mp ha1
      · exact ha0
    have hli_a : LinearIndependent K ![a₀, a₁] := by
      apply (LinearIndependent.pair_iff' ha₀ne).mpr
      intro c hc
      have hm_eq : read a₁ = c • read a₀ := by
        rw [← hc]
        simp [read, map_smul]
      have hp : read a₀ * ((z 1).val - c • (z 0).val) = 0 := by
        rw [mul_sub, mul_smul_comm, hrel, hm_eq, smul_mul_assoc, sub_self]
      have hm0ne : read a₀ ≠ 0 := fun h0 => ha₀ne (hReadInj (by simpa [read] using h0))
      have hzB := B.sub_mem (hZB (z 1).property) (B.smul_mem c (hZB (z 0).property))
      have hz_eq := sub_eq_zero.mp ((hnz (read a₀) (hRead a₀) _ hzB hp).resolve_left hm0ne)
      have hbad := Fintype.linearIndependent_iff.mp hz_val_li ![-c, 1] (by
        simp [Fin.sum_univ_two, hz_eq, sub_eq_add_neg]) 1
      exact one_ne_zero hbad
    let w : I → K := fun i =>
      if (z 0).val i = 0 then read a₁ i / (z 1).val i else read a₀ i / (z 0).val i
    have hw0 : read a₀ = w * (z 0).val := by
      funext i
      by_cases hi : (z 0).val i = 0
      · have hz1i := (hFull i).resolve_left (not_not.mpr hi)
        have hh := congrFun hrel i
        change read a₀ i * (z 1).val i = read a₁ i * (z 0).val i at hh
        rw [hi, mul_zero] at hh
        have hm0i := (mul_eq_zero.mp hh).resolve_right hz1i
        change read a₀ i = w i * (z 0).val i
        rw [hi, mul_zero, hm0i]
      · change read a₀ i = w i * (z 0).val i
        dsimp only [w]
        rw [if_neg hi]
        field_simp
    have hw1 : read a₁ = w * (z 1).val := by
      funext i
      by_cases hi : (z 0).val i = 0
      · have hz1i := (hFull i).resolve_left (not_not.mpr hi)
        change read a₁ i = w i * (z 1).val i
        dsimp only [w]
        rw [if_pos hi]
        field_simp
      · change read a₁ i = w i * (z 1).val i
        dsimp only [w]
        rw [if_neg hi]
        have hh := congrFun hrel i
        change read a₀ i * (z 1).val i = read a₁ i * (z 0).val i at hh
        field_simp [hi]
        linear_combination -hh
    -- Reconstruct via trace_identity on arbitrary v and B!
    have hbilin (v : T1Vec K) (Bmat : T1Mat K) :
        (a₀ ⬝ᵥ v) * (σ 0 ⬝ᵥ (Bmat *ᵥ η)) + (a₁ ⬝ᵥ v) * (σ 1 ⬝ᵥ (Bmat *ᵥ η)) = 0 := by
      have hsum0 : ∑ i : I, alg.toCoefficients.beta Bmat i *
          (w i * (alg.toCoefficients.gamma (vecMulVec v (σ 0)) i * (z 0).val i +
            alg.toCoefficients.gamma (vecMulVec v (σ 1)) i * (z 1).val i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hi := congrFun (hΓvec v) i
        simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.mul_apply, Pi.zero_apply] at hi
        rw [hi, mul_zero, mul_zero]
      have hterm0 : (a₀ ⬝ᵥ v) * (σ 0 ⬝ᵥ (Bmat *ᵥ η)) =
          ∑ i : I, alg.toCoefficients.alpha (hyperplaneInput η a₀).val i *
            alg.toCoefficients.beta Bmat i * alg.toCoefficients.gamma (vecMulVec v (σ 0)) i := by
        rw [← trace_vecMulVec_mul_hyperplaneInput, alg.trace_identity]
        rfl
      have hterm1 : (a₁ ⬝ᵥ v) * (σ 1 ⬝ᵥ (Bmat *ᵥ η)) =
          ∑ i : I, alg.toCoefficients.alpha (hyperplaneInput η a₁).val i *
            alg.toCoefficients.beta Bmat i * alg.toCoefficients.gamma (vecMulVec v (σ 1)) i := by
        rw [← trace_vecMulVec_mul_hyperplaneInput, alg.trace_identity]
        rfl
      rw [hterm0, hterm1, ← Finset.sum_add_distrib, ← hsum0]
      apply Finset.sum_congr rfl
      intro i _
      have h0i : alg.toCoefficients.alpha (hyperplaneInput η a₀).val i = w i * (z 0).val i :=
        congrFun hw0 i
      have h1i : alg.toCoefficients.alpha (hyperplaneInput η a₁).val i = w i * (z 1).val i :=
        congrFun hw1 i
      rw [h0i, h1i]
      ring
    obtain ⟨v₀, v₁, h00, h01, h10, h11⟩ := MMRank.two_independent_dual_rows a₀ a₁ hli_a
    obtain ⟨l, hl1⟩ := exists_dotProduct_eq_one η hη
    apply hσ0
    funext j s
    have hB : vecMulVec (Pi.single s (1 : K)) l *ᵥ η = Pi.single s 1 := by
      simp [vecMulVec_mulVec, hl1]
    fin_cases j
    · have hb := hbilin v₀ (vecMulVec (Pi.single s 1) l)
      rw [dotProduct_comm a₀ v₀, dotProduct_comm a₁ v₀, h00, h01, hB] at hb
      simpa [dotProduct_single] using hb
    · have hb := hbilin v₁ (vecMulVec (Pi.single s 1) l)
      rw [dotProduct_comm a₀ v₁, dotProduct_comm a₁ v₁, h10, h11, hB] at hb
      simpa [dotProduct_single] using hb
  -- Conclude linear independence of the 4 blocks via `rank_partialTranspose_of_relation`.
  apply Fintype.linearIndependent_iff.mpr
  intro c hc idx
  by_contra hci
  let C : Matrix (Fin 2) (Fin 2) K := fun a b => c (a, b)
  have hC : C ≠ 0 := fun hz0 => hci (congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M idx.1 idx.2) hz0)
  have hrel : ∑ a : Fin 2, ∑ b : Fin 2, C a b • alg.w70SubBlocks η f z a b = 0 := by
    have hc' := hc
    rw [Fintype.sum_prod_type] at hc'
    exact hc'
  have heq := MMRank.W70.rank_partialTranspose_of_relation (alg.w70SubBlocks η f z) C hC hrel
    (alg.w70SubBlocks_nonzeroFamily η hη h1 hnz f z hz)
  rw [alg.w70SubPhi_rank_eq_big_partialTranspose η f z,
    alg.w70SubBlocks_rank_eq_MZ' η hη f z] at heq
  exact (ne_of_lt hstrict) heq

/-- Helper: in `Fin 3 → K`, any nonzero vector extends to a linearly independent pair. -/
private theorem exists_li_pair_of_ne_zero {K : Type*} [Field K] (c₀ : T1Vec K) (hc₀ : c₀ ≠ 0) :
    ∃ c₁ : T1Vec K, LinearIndependent K ![c₀, c₁] := by
  have hlt : Submodule.span K ({c₀} : Set (T1Vec K)) ≠ ⊤ := by
    intro htop
    have hd := finrank_span_singleton (K := K) hc₀
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hd
    omega
  obtain ⟨c₁, _, hc₁⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hlt)
  refine ⟨c₁, (LinearIndependent.pair_iff' hc₀).mpr fun t ht => hc₁ ?_⟩
  rw [← ht]
  exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton c₀))

/-- **P0-Free `z ≤ 2` Theorem at Length 21**: Kills `#20 (1,1,3)` and `#22 (0,0,3)` over
    every algebraically closed field with ZERO `P0`, `LineCap`, or `CrossCap` hypotheses! -/
theorem w70_z_le_two_of_core
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (h : alg.NormalizedHyperplaneCore)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h) :
    finrank K (conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F)) ≤ 2 := by
  classical
  have hz_le3 : finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) ≤ 3 :=
    (SquareDifferentialProductGrowth.actual_second_conductor_dimension_bound alg h hsquare).1
  by_contra hgt2
  have hz3_h : finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) = 3 := by omega
  obtain ⟨η, hη, hF, _⟩ := h.generic_column
  let F := coordinateHyperplane η
  let Z := T1ZSpace alg η
  have hFdim : finrank K F = 2 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    simp only [Fintype.card_fin] at hh
    change finrank K F + 1 = 3 at hh
    omega
  have hz3 : finrank K Z = 3 := by
    change finrank K (conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 3
    rwa [← hF]
  let f := Module.finBasisOfFinrankEq K F hFdim
  let z₃ := Module.finBasisOfFinrankEq K Z hz3
  -- Block map `B α w` for arbitrary `w ∈ Z`, linear in `w`.
  let blockLin (α : Fin 2) (w : Z) : T1Vec K →ₗ[K] T1Vec K :=
    { toFun := fun a s => f.repr (alg.w70BlockValue η w a (Pi.single s 1)) α
      map_add' := fun a b => by funext s; rw [alg.w70BlockValue_add_input]; simp
      map_smul' := fun c a => by funext s; rw [alg.w70BlockValue_smul_input]; simp }
  let blockOf (α : Fin 2) (w : Z) : T1Mat K := LinearMap.toMatrix' (blockLin α w)
  have hblock_entry (α : Fin 2) (w : Z) (r p : Fin 3) :
      blockOf α w r p = f.repr (alg.w70BlockValue η w (Pi.single p 1) (Pi.single r 1)) α := by
    have hh := congrFun (LinearMap.toMatrix'_mulVec (blockLin α w) (Pi.single p 1)) r
    rw [Matrix.mulVec_single_one] at hh
    exact hh
  have hblock_sub (z' : Fin 2 → Z) (α j : Fin 2) :
      alg.w70SubBlocks η f z' α j = blockOf α (z' j) := rfl
  let L (α : Fin 2) : (Fin 3 → K) →ₗ[K] T1Mat K :=
    { toFun := fun c => blockOf α (∑ k : Fin 3, c k • z₃ k)
      map_add' := fun c d => by
        ext r p
        rw [Matrix.add_apply, hblock_entry, hblock_entry, hblock_entry]
        have hsum : ∑ k : Fin 3, (c k + d k) • z₃ k =
            (∑ k : Fin 3, c k • z₃ k) + (∑ k : Fin 3, d k • z₃ k) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; rw [add_smul]
        have hbv : alg.w70BlockValue η ((∑ k, c k • z₃ k) + (∑ k, d k • z₃ k))
              (Pi.single p 1) (Pi.single r 1) =
            alg.w70BlockValue η (∑ k, c k • z₃ k) (Pi.single p 1) (Pi.single r 1) +
            alg.w70BlockValue η (∑ k, d k • z₃ k) (Pi.single p 1) (Pi.single r 1) := by
          apply Subtype.ext; simp [w70BlockValue, map_add]
        change f.repr (alg.w70BlockValue η (∑ k, (c k + d k) • z₃ k) _ _) α = _
        rw [hsum, hbv, map_add, Finsupp.add_apply]
      map_smul' := fun t c => by
        ext r p
        rw [Matrix.smul_apply, smul_eq_mul, hblock_entry, hblock_entry]
        have hsum : ∑ k : Fin 3, (t * c k) • z₃ k = t • (∑ k : Fin 3, c k • z₃ k) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro k _; rw [mul_smul]
        have hbv : alg.w70BlockValue η (t • (∑ k, c k • z₃ k)) (Pi.single p 1) (Pi.single r 1) =
            t • alg.w70BlockValue η (∑ k, c k • z₃ k) (Pi.single p 1) (Pi.single r 1) := by
          apply Subtype.ext; simp [w70BlockValue, map_smul]
        change f.repr (alg.w70BlockValue η (∑ k, (t * c k) • z₃ k) _ _) α = _
        rw [hsum, hbv, map_smul, Finsupp.smul_apply, smul_eq_mul]
        simp only [RingHom.id_apply] }
  -- Bound `H := (L 0).range ⊔ (L 1).range` by `finrank K H ≤ 4` via `w70K` orthogonality!
  let flatM : T1Mat K ≃ₗ[K] (Fin 3 × Fin 3 → K) :=
    { toFun := fun M ps => M ps.2 ps.1
      invFun := fun v r p => v (p, r)
      left_inv := fun M => by ext r p; rfl
      right_inv := fun v => by funext ps; rfl
      map_add' := fun M N => rfl
      map_smul' := fun c M => rfl }
  let flatK : (Fin 3 → T1Vec K) ≃ₗ[K] (Fin 3 × Fin 3 → K) :=
    { toFun := fun σ ps => σ ps.1 ps.2
      invFun := fun v p s => v (p, s)
      left_inv := fun σ => by funext p s; rfl
      right_inv := fun v => by funext ps; rfl
      map_add' := fun σ τ => rfl
      map_smul' := fun c σ => rfl }
  let H : Submodule K (T1Mat K) := (L 0).range ⊔ (L 1).range
  let Kflat : Submodule K (Fin 3 × Fin 3 → K) := (alg.w70K η).map flatK.toLinearMap
  have hHorth : H.map flatM.toLinearMap ≤ coordinateOrthogonal Kflat := by
    rintro _ ⟨M, hM, rfl⟩
    apply Submodule.mem_orthogonalBilin.mpr
    rintro _ ⟨σ, hσK, rfl⟩
    have hkill (α : Fin 2) (c : Fin 3 → K) :
        dotProduct (flatK σ) (flatM (L α c)) = 0 := by
      let w : Z := ∑ k : Fin 3, c k • z₃ k
      have hCw : alg.w70Contract η w σ = 0 :=
        LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hσK) w)
      have hval : alg.w70ContractBasisValue η w σ = 0 := by
        apply Subtype.ext
        rw [alg.w70ContractBasisValue_val, hCw]
        rfl
      have hrepr : f.repr (alg.w70ContractBasisValue η w σ) α = 0 := by
        rw [hval, map_zero]; rfl
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      have hrew : (∑ p : Fin 3, ∑ s : Fin 3, flatK σ (p, s) * flatM (L α c) (p, s)) =
          f.repr (alg.w70ContractBasisValue η w σ) α := by
        change (∑ p : Fin 3, ∑ s : Fin 3, σ p s * blockOf α w s p) =
          f.repr (∑ p : Fin 3, ∑ s : Fin 3, σ p s •
            alg.w70BlockValue η w (Pi.single p 1) (Pi.single s 1)) α
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
          smul_eq_mul, hblock_entry]
      rw [hrew, hrepr]
    rcases Submodule.mem_sup.mp hM with ⟨M0, ⟨c0, rfl⟩, M1, ⟨c1, rfl⟩, rfl⟩
    change dotProduct (flatK σ) (flatM (L 0 c0 + L 1 c1)) = 0
    rw [map_add, dotProduct_add, hkill 0 c0, hkill 1 c1, add_zero]
  have hHdim : finrank K H ≤ 4 := by
    have hKge5 := alg.w70_K_finrank_ge_five_of_len21 η hη hl
    have hKflat : finrank K Kflat = finrank K (alg.w70K η) := flatK.finrank_map_eq _
    have hHmap : finrank K (H.map flatM.toLinearMap) = finrank K H := flatM.finrank_map_eq _
    have hmono := Submodule.finrank_mono hHorth
    rw [finrank_coordinateOrthogonal, hKflat, hHmap] at hmono
    have hcard9 : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
    rw [hcard9] at hmono
    omega
  -- Helper: linearly independent pair of coefficient vectors gives LI pair in Z, hence LI 4 blocks.
  have hkill_pair (c0 c1 : T1Vec K) (hli_c : LinearIndependent K ![c0, c1])
      (rel : Fin 2 × Fin 2 → K) (hrel_ne : rel ≠ 0)
      (hrel_eq : ∑ ij : Fin 2 × Fin 2,
        rel ij • (if ij.2 = 0 then L ij.1 c0 else L ij.1 c1) = 0) : False := by
    let z' : Fin 2 → Z := ![∑ k, c0 k • z₃ k, ∑ k, c1 k • z₃ k]
    have hz'_li : LinearIndependent K z' := by
      apply Fintype.linearIndependent_iff.mpr
      intro d hd j
      have hcomb : ∑ k : Fin 3, (d 0 * c0 k + d 1 * c1 k) • z₃ k = 0 := by
        simp only [Fin.sum_univ_two, z', Matrix.cons_val_zero, Matrix.cons_val_one] at hd
        calc
          ∑ k : Fin 3, (d 0 * c0 k + d 1 * c1 k) • z₃ k
              = d 0 • (∑ k, c0 k • z₃ k) + d 1 • (∑ k, c1 k • z₃ k) := by
                simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
          _ = 0 := hd
      have hc01 : d 0 • c0 + d 1 • c1 = 0 := by
        funext k
        exact Fintype.linearIndependent_iff.mp z₃.linearIndependent _ hcomb k
      exact Fintype.linearIndependent_iff.mp hli_c d (by simpa [Fin.sum_univ_two] using hc01) j
    have hblocks_li := alg.w70_subspace_blocks_independent η hη hl h hF hsquare f z' hz'_li
    have hsum_eq : ∑ ij : Fin 2 × Fin 2, rel ij • alg.w70SubBlocks η f z' ij.1 ij.2 = 0 := by
      rw [← hrel_eq]
      apply Finset.sum_congr rfl
      intro ij _
      rcases ij with ⟨α, j⟩
      fin_cases j <;> rfl
    have hrel0 := Fintype.linearIndependent_iff.mp hblocks_li rel hsum_eq
    exact hrel_ne (funext hrel0)
  -- Case 1: L 0 not injective
  by_cases h0ker : (L 0).ker ≠ ⊥
  · obtain ⟨c0, hc0k, hc0ne⟩ := (L 0).ker.ne_bot_iff.mp h0ker
    obtain ⟨c1, hli_c⟩ := exists_li_pair_of_ne_zero c0 hc0ne
    refine hkill_pair c0 c1 hli_c (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : K))
      (fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 (0, 0))) ?_
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, LinearMap.mem_ker.mp hc0k]
  -- Case 2: L 1 not injective
  by_cases h1ker : (L 1).ker ≠ ⊥
  · obtain ⟨c0, hc0k, hc0ne⟩ := (L 1).ker.ne_bot_iff.mp h1ker
    obtain ⟨c1, hli_c⟩ := exists_li_pair_of_ne_zero c0 hc0ne
    refine hkill_pair c0 c1 hli_c (Pi.single ((1 : Fin 2), (0 : Fin 2)) (1 : K))
      (fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 (1, 0))) ?_
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, LinearMap.mem_ker.mp hc0k]
  -- Case 3: Both L 0, L 1 injective -> two 3D subspaces inside 4D H must intersect nontrivially!
  have h0inj : Function.Injective (L 0) := LinearMap.ker_eq_bot.mp (not_not.mp h0ker)
  have h1inj : Function.Injective (L 1) := LinearMap.ker_eq_bot.mp (not_not.mp h1ker)
  have hr0 : finrank K (L 0).range = 3 := by
    rw [LinearMap.finrank_range_of_inj h0inj]; simp [Module.finrank_pi]
  have hr1 : finrank K (L 1).range = 3 := by
    rw [LinearMap.finrank_range_of_inj h1inj]; simp [Module.finrank_pi]
  have hinf_dim : 2 ≤ finrank K ↥((L 0).range ⊓ (L 1).range) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (L 0).range (L 1).range
    change finrank K H + finrank K ↥((L 0).range ⊓ (L 1).range) =
      finrank K (L 0).range + finrank K (L 1).range at hsup
    omega
  have hinf_ne : (L 0).range ⊓ (L 1).range ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hinf_dim; omega
  obtain ⟨M₀, hM₀, hM₀ne⟩ := ((L 0).range ⊓ (L 1).range).ne_bot_iff.mp hinf_ne
  obtain ⟨c0, hc0⟩ := hM₀.1
  obtain ⟨c1, hc1⟩ := hM₀.2
  have hc0ne : c0 ≠ 0 := fun h0 => hM₀ne (by rw [← hc0, h0, map_zero])
  have heq01 : L 0 c0 = L 1 c1 := hc0.trans hc1.symm
  by_cases hli01 : LinearIndependent K ![c0, c1]
  · refine hkill_pair c0 c1 hli01
      (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : K) -
        Pi.single ((1 : Fin 2), (1 : Fin 2)) (1 : K))
      (fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 (0, 0))) ?_
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, heq01]
  · have hdep : ∃ t : K, t • c0 = c1 := by
      by_contra! hno
      exact hli01 ((LinearIndependent.pair_iff' hc0ne).mpr hno)
    obtain ⟨t, ht⟩ := hdep
    obtain ⟨c', hli'⟩ := exists_li_pair_of_ne_zero c0 hc0ne
    refine hkill_pair c0 c' hli'
      (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : K) -
        Pi.single ((1 : Fin 2), (0 : Fin 2)) t)
      (fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 (0, 0))) ?_
    have heq_t : L 0 c0 = t • L 1 c0 := by rw [heq01, ← ht, map_smul]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, heq_t]

end MMRank.ExactAlgorithm
