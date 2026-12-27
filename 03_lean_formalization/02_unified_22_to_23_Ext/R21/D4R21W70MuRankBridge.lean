import R21.D4R21W70ActualBlocks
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

noncomputable def w70ActualMu {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    (Fin 2 → Vec K) →ₗ[K] matricesInto (S := Fin 3) (coordinateHyperplane η) where
  toFun a := ∑ j, alg.secondConductorMatrix (coordinateHyperplane η) (z j)
    (hyperplaneInput η (a j))
  map_add' := by
    intro a b
    simp [map_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    simp [map_smul,Finset.smul_sum]

/-- Actual beta re-reads Mu as the coordinate word multiplication. -/
theorem w70ActualMu_beta_read {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) (a : Fin 2 → Vec K) :
    alg.toCoefficients.beta (alg.w70ActualMu η z a).val =
      ∑ j, alg.toCoefficients.alpha (hyperplaneInput η (a j)).val * (z j).val := by
  simp [w70ActualMu,Submodule.coe_sum,map_sum,alg.beta_secondConductorMatrix]

theorem w70ActualMu_range_beta_eq_product {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    ((alg.toCoefficients.beta.comp (matricesInto (S := Fin 3) (coordinateHyperplane η)).subtype).comp
      (alg.w70ActualMu η z)).range =
      alg.toCoefficients.alphaOn (coordinateHyperplane η) * ZSpace alg η := by
  classical
  let F := coordinateHyperplane η
  let M := alg.toCoefficients.alphaOn F
  let Z := ZSpace alg η
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    change alg.toCoefficients.beta (alg.w70ActualMu η z a).val ∈ M*Z
    rw [alg.w70ActualMu_beta_read]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.mul_mem_mul
      ⟨(hyperplaneInput η (a j)).val,(hyperplaneInput η (a j)).property,rfl⟩
      (z j).property
  · apply Submodule.mul_le.mpr
    intro m hm w hw
    obtain ⟨A,hA,hα⟩ := hm
    obtain ⟨a,ha⟩ := hyperplaneInput_surjective η hη ⟨A,hA⟩
    let wZ : Z := ⟨w,hw⟩
    let aSeq : Fin 2 → Vec K := fun j => (z.repr wZ j) • a
    refine ⟨aSeq, ?_⟩
    change alg.toCoefficients.beta (alg.w70ActualMu η z aSeq).val = m*w
    rw [alg.w70ActualMu_beta_read]
    have hmSeq (j : Fin 2) :
        alg.toCoefficients.alpha (hyperplaneInput η (aSeq j)).val =
          (z.repr wZ j) • m := by
      dsimp only [aSeq]
      rw [map_smul,Submodule.coe_smul,map_smul,ha,hα]
    have hzExp := congrArg Subtype.val (z.sum_repr wZ)
    change (∑ j, (z.repr wZ j) • (z j).val) = w at hzExp
    calc
      _ = ∑ j, m*((z.repr wZ j) • (z j).val) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hmSeq]
        ext i
        simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = m*w := by rw [← Finset.mul_sum,hzExp]

theorem w70ActualMu_rank_eq_product {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    finrank K (alg.w70ActualMu η z).range =
      finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) * ZSpace alg η) := by
  let B := alg.toCoefficients.beta.comp (matricesInto (S := Fin 3) (coordinateHyperplane η)).subtype
  let μ := alg.w70ActualMu η z
  have hBi : Function.Injective B := alg.beta_injective.comp Subtype.val_injective
  have hi : Function.Injective (B.domRestrict μ.range) := hBi.comp Subtype.val_injective
  have hd := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp] at hd
  rw [alg.w70ActualMu_range_beta_eq_product η hη z] at hd
  exact hd.symm

theorem w70ActualMu_row_mem_F {K : Type*} [Field K] (η : Vec K)
    (B : matricesInto (S := Fin 3) (coordinateHyperplane η)) (s : Fin 3) :
    B.val.row s ∈ coordinateHyperplane η := by
  apply (mem_matricesInto _ _).mp B.property
  exact ⟨Pi.single s 1, by simp [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]⟩

/-- Coordinate read of the actual matrix B by the basis of its true row
    subspace F. -/
noncomputable def w70MuCoordRead {K : Type*} [Field K] (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η)) :
    matricesInto (S := Fin 3) (coordinateHyperplane η) →ₗ[K] (Fin 2 × Fin 3 → K) where
  toFun B x := f.repr ⟨B.val.row x.2, w70ActualMu_row_mem_F η B x.2⟩ x.1
  map_add' := by
    intro B C
    funext x
    have h : (⟨(B+C).val.row x.2,w70ActualMu_row_mem_F η (B+C) x.2⟩ : coordinateHyperplane η) =
      ⟨B.val.row x.2,w70ActualMu_row_mem_F η B x.2⟩ +
      ⟨C.val.row x.2,w70ActualMu_row_mem_F η C x.2⟩ := Subtype.ext rfl
    change f.repr _ x.1 = _
    rw [h,map_add]
    rfl
  map_smul' := by
    intro c B
    funext x
    have h : (⟨(c•B).val.row x.2,w70ActualMu_row_mem_F η (c•B) x.2⟩ : coordinateHyperplane η) =
      c • ⟨B.val.row x.2,w70ActualMu_row_mem_F η B x.2⟩ := Subtype.ext rfl
    change f.repr _ x.1 = _
    rw [h,map_smul]
    rfl

theorem w70MuCoordRead_injective {K : Type*} [Field K] (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η)) :
    Function.Injective (w70MuCoordRead η f) := by
  intro B C h
  apply Subtype.ext
  ext s q
  let BF : coordinateHyperplane η := ⟨B.val.row s,w70ActualMu_row_mem_F η B s⟩
  let CF : coordinateHyperplane η := ⟨C.val.row s,w70ActualMu_row_mem_F η C s⟩
  have hh : BF=CF := by
    apply f.repr.injective
    ext α
    exact congrFun h (α,s)
  exact congrArg (fun x : coordinateHyperplane η => x.val q) hh

theorem w70MuCoordRead_eq_big {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (a : Fin 2 → Vec K) :
    w70MuCoordRead η f (alg.w70ActualMu η z a) =
      MMRank.W70.big (alg.w70ActualBlocks η f z) *ᵥ
        (fun x : Fin 2 × Fin 3 => a x.1 x.2) := by
  classical
  funext x
  rcases x with ⟨α,s⟩
  have hrow : (⟨(alg.w70ActualMu η z a).val.row s,
      w70ActualMu_row_mem_F η (alg.w70ActualMu η z a) s⟩ : coordinateHyperplane η) =
      ∑ j, alg.w70BlockValue η (z j) (a j) (Pi.single s 1) := by
    apply Subtype.ext
    funext q
    simp [w70ActualMu,w70BlockValue,hyperplaneSecondConductorFamily,
      secondConductorLinearFamily_apply,Matrix.single_one_vecMul,
      Matrix.vecMulLinear_apply,Submodule.coe_sum,Matrix.sum_apply,Matrix.row]
  change f.repr _ α = _
  rw [hrow,map_sum,Finsupp.finsetSum_apply]
  change (∑ j, (alg.w70ActualBlockLin η f z α j (a j)) s) = _
  simp_rw [← alg.w70ActualBlocks_mulVec η f z]
  simp [MMRank.W70.big, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The actual M Z dimension is the rank of the untransposed block matrix. -/
theorem w70ActualBlocks_rank_eq_MZ {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) (hη : η ≠ 0)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    (MMRank.W70.big (alg.w70ActualBlocks η f z)).rank =
      finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) * ZSpace alg η) := by
  let μ := alg.w70ActualMu η z
  let L := w70MuCoordRead η f
  let A := MMRank.W70.big (alg.w70ActualBlocks η f z)
  have hRange : (L.comp μ).range = A.mulVecLin.range := by
    ext y
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨fun i => s i.1 i.2,(alg.w70MuCoordRead_eq_big η f z s).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨fun j p => x (j,p),alg.w70MuCoordRead_eq_big η f z (fun j p => x (j,p))⟩
  have hi : Function.Injective (L.domRestrict μ.range) :=
    (w70MuCoordRead_injective η f).comp Subtype.val_injective
  have hd := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_domRestrict,← LinearMap.range_comp,hRange] at hd
  rw [← Matrix.finrank_range_mulVecLin]
  exact hd.trans (alg.w70ActualMu_rank_eq_product η hη z)

end MMRank.ExactAlgorithm
