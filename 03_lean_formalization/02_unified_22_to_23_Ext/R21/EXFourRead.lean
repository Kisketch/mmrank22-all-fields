import R21.EXInj
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)} {d : Full K}

universe u
theorem select_four {Y : Type*} {I : Type u} [Fintype I] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (hd : finrank K Y = 4)
    (v : I → Module.Dual K Y) (ha : ∀ y : Y, (∀ i, v i y = 0) → y = 0) :
    ∃ (J : Type u) (_inst : Fintype J) (idx : J → I),
      Fintype.card J = 4 ∧ (∀ j, v (idx j) ≠ 0) ∧
      ∀ u : J → K, ∃ y, ∀ j, v (idx j) y = u j := by
  classical
  obtain ⟨J,idx,hi,hs,hlin⟩ := exists_linearIndependent' K v
  let : Finite J := Finite.of_injective idx hi
  let : Fintype J := Fintype.ofFinite J
  let T : Y →ₗ[K] (J → K) := LinearMap.pi (fun j => v (idx j))
  have hT : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    apply ha y
    intro i
    have hz : ∀ f ∈ Submodule.span K (Set.range (v ∘ idx)), f y = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨j,rfl⟩ := hz
          exact congrFun hy j
      | zero => simp
      | add x z _ _ hx hz => simp [hx,hz]
      | smul c z _ hz => simp [hz]
    exact hz (v i) (by rw [hs];exact Submodule.subset_span ⟨i,rfl⟩)
  have hlo := LinearMap.finrank_le_finrank_of_injective hT
  have hhi := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi] at hlo
  rw [Subspace.dual_finrank_eq] at hhi
  have hdim : finrank K Y = Fintype.card J := le_antisymm hlo hhi
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K Y = finrank K (J → K) by rw [Module.finrank_pi,hdim])).mp hT
  refine ⟨J,inferInstance,idx,hdim.symm.trans hd,fun j => hlin.ne_zero j,?_⟩
  intro u
  obtain ⟨y,hy⟩ := hu u
  exact ⟨y,fun j => congrFun hy j⟩

theorem no_scalar_on_four (hd : finrank K S = 4) (i : Fin 21) (l : Module.Dual K S)
    (hn : l ≠ 0) (he : ∀ T : S, sand d i T.val = (l T) • (1 : Box K)) : False := by
  obtain ⟨T,hT⟩ := DFunLike.ne_iff.mp hn
  change l T ≠ 0 at hT
  have hdet : IsUnit (sand d i T.val) := by
    rw [he,Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,Matrix.det_one,mul_one,isUnit_iff_ne_zero]
    exact pow_ne_zero _ hT
  change IsUnit (d.V i * T.val * d.U i) at hdet
  rw [Matrix.isUnit_iff_isUnit_det,det_mul,det_mul,isUnit_iff_ne_zero] at hdet
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hdet
  have hv := (Matrix.isUnit_iff_isUnit_det (d.V i)).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp h1).1)
  have hu := (Matrix.isUnit_iff_isUnit_det (d.U i)).mpr (isUnit_iff_ne_zero.mpr h2)
  have hi : Function.Injective l := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hX
    have h0 := he X
    rw [hX,zero_smul] at h0
    change d.V i * X.val * d.U i = 0 at h0
    have hh := congrArg (fun M : Box K => hv.unit.inv * M * hu.unit.inv) h0
    have hvl : hv.unit.inv * d.V i = 1 := hv.unit.inv_val
    have hur : d.U i * hu.unit.inv = 1 := hu.unit.val_inv
    change hv.unit.inv * (d.V i * X.val * d.U i) * hu.unit.inv = hv.unit.inv * 0 * hu.unit.inv at hh
    rw [Matrix.mul_zero,Matrix.zero_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hvl,
      Matrix.one_mul,Matrix.mul_assoc,hur,Matrix.mul_one] at hh
    exact Subtype.ext hh
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [hd,Module.finrank_self] at hh
  omega

end R21.W
