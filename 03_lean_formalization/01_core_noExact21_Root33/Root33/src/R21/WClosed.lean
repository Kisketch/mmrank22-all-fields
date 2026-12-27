import R21.WRead
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

noncomputable def dualRead (d : Full K) (η z : Col K) :
    closed d η →ₗ[K] Box K →ₗ[K] K where
  toFun w := (dotProductBilin K K z).comp (decode d η w.val)
  map_add' := by intros;ext;simp [dotProduct_add]
  map_smul' := by intros;ext;simp [dotProduct_smul]

theorem reading (h : Five d η) (hp : PureOn d η) (z : Col K) (hz : z ⬝ᵥ η = 1)
    (w : closed d η) (y : Col K) :
    separableMap (dualRead d η z) y w = decode d y w.val := by
  apply Matrix.ext_linearMap
  intro a b
  apply LinearMap.ext_ring
  change separableMap (dualRead d η z) y w (Matrix.single a b 1) = decode d y w.val (Matrix.single a b 1)
  rw [Matrix.single_eq_single_vecMulVec_single]
  obtain ⟨k,hk⟩ := hp.simple h w.val w.property (Pi.single a 1) (Pi.single b 1)
  funext c
  rw [separableMap_apply,hk]
  change (z ⬝ᵥ (decode d η w.val (vecMulVec (Pi.single a 1) (Pi.single b 1)))) * y c = _
  rw [hk,dotProduct_smul,hz,smul_eq_mul,mul_one,Pi.smul_apply,smul_eq_mul]

theorem decode_support (h : Five d η) (w : closed d η) (y : Col K) :
    decode d y w.val = ∑ j : G d η, w.val j.val • d.toCoefficients.physicalContraction y j.val := by
  rw [Fintype.linearCombination_apply]
  exact Finset.sum_congr_set (G d η) _ _ (fun _ _ => rfl) (by
    intro j hj
    rw [keep h w.val w.property j hj,zero_smul])

theorem dual_inj [IsAlgClosed K] (h : Five d η) (hp : PureOn d η)
    (z : Col K) (hz : z ⬝ᵥ η = 1) : Function.Injective (dualRead d η z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have he := reading h hp z hz w η
  have hh : decode d η w.val = 0 := by
    rw [← he]
    apply LinearMap.ext
    intro T
    funext i
    rw [separableMap_apply,hw,LinearMap.zero_apply,zero_mul]
    rfl
  rw [decode_support h w η] at hh
  have hl := Fintype.linearIndependent_iff.mp (h.independent hp)
    (fun i : G d η => w.val i.val) hh
  apply Subtype.ext
  funext j
  by_cases hj : j ∈ G d η
  · exact hl ⟨j,hj⟩
  · exact keep h w.val w.property j hj

theorem Five.closure [IsAlgClosed K] (h : Five d η) (hp : PureOn d η) :
    conductor (M d η * (M d η * D d η)) (M d η) = M d η * D d η := by
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one η h.good.1
  have hs (w : closed d η) (y : Col K) :
      separableMap (dualRead d η z) y w ∈ activeSpan d η := by
    rw [reading h hp z hz,decode_support h]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨a,ha⟩ := hp.scale j.val j.property y
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,rfl⟩))
  have ht := finrank_le_of_separable_maps_and_line (dualRead d η z) (dual_inj h hp z hz)
    ⊤ (activeSpan d η) η h.good.1 (fun w => hs w η) (fun w _ => hs w)
  rw [finrank_top,Fintype.card_fin] at ht
  have hu : finrank K (activeSpan d η) ≤ (G d η).ncard :=
    d.toCoefficients.finrank_physicalContractionSpan_le η (G d η)
  have hv : (G d η).ncard ≤ 17 := by
    apply pure_count d
    intro i hi
    obtain ⟨r,hr⟩ := hp i hi
    rw [← hr]
    exact Matrix.rank_vecMulVec_le _ _
  have ht2 := ht.trans (hu.trans hv)
  have hl : code d η ≤ closed d η :=
    fun _ hw => mem_conductor.mpr fun _ hm => Submodule.mul_mem_mul hm hw
  have he : finrank K (code d η) = 5 := h.dimE
  exact (Submodule.eq_of_le_of_finrank_eq hl
    (le_antisymm (Submodule.finrank_mono hl) (by omega))).symm

end R21.W
