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

/-- The Phi output on an input basis vector is a doubly indexed sum of the
    actual second-conductor row reads (each already lies in F). -/
theorem w70Phi_basis_read_expansion {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (s : Fin 2 → Vec K) (p : Fin 3) :
    alg.w70Phi η (fun j => z j) s (Pi.single p 1) =
      (∑ j : Fin 2, ∑ r : Fin 3, s j r •
        alg.w70BlockValue η (z j) (Pi.single p 1) (Pi.single r 1)).val := by
  classical
  change (∑ j, (alg.hyperplaneSecondConductorFamily η (z j)).flip (s j)) (Pi.single p 1) = _
  simp only [LinearMap.sum_apply, LinearMap.flip_apply, Submodule.coe_sum, Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro j _
  let L := alg.hyperplaneSecondConductorFamily η (z j) (Pi.single p 1)
  have hsum : ∑ r : Fin 3, s j r • Pi.single r (1 : K) = s j := by
    ext r
    simp [Pi.single_apply]
  calc
    L (s j) = L (∑ r, s j r • Pi.single r 1) := by rw [hsum]
    _ = _ := by simp [w70BlockValue,L,map_sum,map_smul]

theorem w70Phi_range_basis_mem_F {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (x : (alg.w70Phi η (fun j => z j)).range) (p : Fin 3) :
    x.val (Pi.single p 1) ∈ coordinateHyperplane η := by
  obtain ⟨s,hs⟩ := x.property
  rw [← hs, alg.w70Phi_basis_read_expansion η z s p]
  exact (∑ j : Fin 2, ∑ r : Fin 3, s j r •
    alg.w70BlockValue η (z j) (Pi.single p 1) (Pi.single r 1)).property

noncomputable def w70PhiRangeRead {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    (alg.w70Phi η (fun j => z j)).range →ₗ[K] (Fin 2 × Fin 3 → K) where
  toFun x r := f.repr ⟨x.val (Pi.single r.2 1),
    alg.w70Phi_range_basis_mem_F η z x r.2⟩ r.1
  map_add' := by
    intro x y
    funext r
    have h : (⟨(x+y).val (Pi.single r.2 1),
        alg.w70Phi_range_basis_mem_F η z (x+y) r.2⟩ : coordinateHyperplane η) =
        ⟨x.val (Pi.single r.2 1), alg.w70Phi_range_basis_mem_F η z x r.2⟩ +
        ⟨y.val (Pi.single r.2 1), alg.w70Phi_range_basis_mem_F η z y r.2⟩ :=
      Subtype.ext rfl
    change f.repr _ r.1 = _
    rw [h,map_add]
    rfl
  map_smul' := by
    intro c x
    funext r
    have h : (⟨(c • x).val (Pi.single r.2 1),
        alg.w70Phi_range_basis_mem_F η z (c • x) r.2⟩ : coordinateHyperplane η) =
        c • ⟨x.val (Pi.single r.2 1), alg.w70Phi_range_basis_mem_F η z x r.2⟩ :=
      Subtype.ext rfl
    change f.repr _ r.1 = _
    rw [h,map_smul]
    rfl

theorem w70PhiRangeRead_injective {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    Function.Injective (alg.w70PhiRangeRead η f z) := by
  classical
  intro x y h
  have hb (p : Fin 3) : x.val (Pi.single p 1) = y.val (Pi.single p 1) := by
    let xF : coordinateHyperplane η := ⟨x.val (Pi.single p 1),
      alg.w70Phi_range_basis_mem_F η z x p⟩
    let yF : coordinateHyperplane η := ⟨y.val (Pi.single p 1),
      alg.w70Phi_range_basis_mem_F η z y p⟩
    have hF : xF=yF := by
      apply f.repr.injective
      ext α
      exact congrFun h (α,p)
    exact congrArg Subtype.val hF
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  have hsum : ∑ p, a p • Pi.single p (1 : K) = a := by
    ext p
    simp [Pi.single_apply]
  rw [← hsum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul,map_smul,hb]

/-- A block entry is the actual coordinate read. -/
theorem w70ActualBlock_entry_eq {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (α j : Fin 2) (p r : Fin 3) :
    f.repr (alg.w70BlockValue η (z j) (Pi.single p 1) (Pi.single r 1)) α =
      alg.w70ActualBlocks η f z α j r p := by
  have hh := congrFun (alg.w70ActualBlocks_mulVec η f z α j (Pi.single p 1)) r
  rw [Matrix.mulVec_single_one] at hh
  exact hh.symm

theorem w70PhiRangeRead_eq_big_partialTranspose {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (s : Fin 2 → Vec K) :
    alg.w70PhiRangeRead η f z ⟨alg.w70Phi η (fun j => z j) s, ⟨s,rfl⟩⟩ =
      MMRank.W70.big (MMRank.W70.partialTranspose (alg.w70ActualBlocks η f z)) *ᵥ
        (fun x : Fin 2 × Fin 3 => s x.1 x.2) := by
  classical
  funext r
  rcases r with ⟨α,p⟩
  let σ : coordinateHyperplane η := ∑ j : Fin 2, ∑ r : Fin 3,
    s j r • alg.w70BlockValue η (z j) (Pi.single p 1) (Pi.single r 1)
  have hσ : (⟨alg.w70Phi η (fun j => z j) s (Pi.single p 1),
      alg.w70Phi_range_basis_mem_F η z
        ⟨alg.w70Phi η (fun j => z j) s,⟨s,rfl⟩⟩ p⟩ : coordinateHyperplane η) = σ :=
    Subtype.ext (alg.w70Phi_basis_read_expansion η z s p)
  change f.repr _ α = _
  rw [hσ]
  simp [σ,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    alg.w70ActualBlock_entry_eq,MMRank.W70.big,MMRank.W70.partialTranspose,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, mul_comm]

/-- Exact rank identification of the actual exchanged-index reads with the
    four-block partial transpose. -/
theorem w70Phi_rank_eq_big_partialTranspose {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    (MMRank.W70.big (MMRank.W70.partialTranspose (alg.w70ActualBlocks η f z))).rank =
      finrank K (alg.w70Phi η (fun j => z j)).range := by
  let Φ := alg.w70Phi η (fun j => z j)
  let L := alg.w70PhiRangeRead η f z
  let B := MMRank.W70.big (MMRank.W70.partialTranspose (alg.w70ActualBlocks η f z))
  have hRange : L.range = B.mulVecLin.range := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨s,hs⟩ := x.property
      have he : x = (⟨Φ s,⟨s,rfl⟩⟩ : Φ.range) := Subtype.ext hs.symm
      rw [he]
      refine ⟨fun i => s i.1 i.2, ?_⟩
      exact (alg.w70PhiRangeRead_eq_big_partialTranspose η f z s).symm
    · rintro ⟨x,rfl⟩
      let s : Fin 2 → Vec K := fun j p => x (j,p)
      exact ⟨⟨Φ s,⟨s,rfl⟩⟩, alg.w70PhiRangeRead_eq_big_partialTranspose η f z s⟩
  have hd := LinearMap.finrank_range_of_inj (alg.w70PhiRangeRead_injective η f z)
  change finrank K L.range = finrank K Φ.range at hd
  rw [hRange,Matrix.finrank_range_mulVecLin] at hd
  exact hd

end MMRank.ExactAlgorithm

