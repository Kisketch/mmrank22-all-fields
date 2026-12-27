import R21.TFull
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem exact_rotation (x y : Fin 21 → K) (N B : Words K)
    (hB : B ≤ coordinateOrthogonal ((Submodule.span K (Set.range ![1,x,y])) * N))
    (hn : finrank K N = 9) (hb : finrank K B = 6)
    (hd : finrank K (conductor N (Submodule.span K (Set.range ![1,x,y]))) = 2)
    (hz : finrank K (conductor B (Submodule.span K (Set.range ![1,x,y]))) = 1) :
    (conductorProjection x y B).range.map symplecticRotation.toLinearMap =
      coordinateOrthogonal (conductorProjection x y N).range := by
  let f := conductorProjection x y N
  let g := conductorProjection x y B
  have horth : g.range.map symplecticRotation.toLinearMap ≤ coordinateOrthogonal f.range := by
    rintro _ ⟨_, ⟨b,rfl⟩, rfl⟩
    apply Submodule.mem_orthogonalBilin.mpr
    rintro _ ⟨n,rfl⟩
    exact conductorProjection_orthogonal x y N B hB n b
  apply Submodule.eq_of_le_of_finrank_eq horth
  rw [LinearEquiv.finrank_map_eq,finrank_coordinateOrthogonal,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  rw [(conductorProjectionKernelEquiv x y N).finrank_eq,hd] at hf
  rw [(conductorProjectionKernelEquiv x y B).finrank_eq,hz] at hg
  simp only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,hn,hb] at hf hg
  omega

theorem lambda_exists (x y : Fin 21 → K) (N B : Words K)
    (he : (conductorProjection x y B).range.map symplecticRotation.toLinearMap =
      coordinateOrthogonal (conductorProjection x y N).range)
    (t : Fin 21 → K) (a b c : K)
    (hX : a • (x*t) - b • t ∈ coordinateOrthogonal N)
    (hY : a • (y*t) - c • t ∈ coordinateOrthogonal N)
    (hZ : c • (x*t) - b • (y*t) ∈ coordinateOrthogonal N) :
    ∃ z : Fin 21 → K, z - a • t ∈ B ∧ x*z - b • t ∈ B ∧ y*z - c • t ∈ B := by
  let U := a • (x*t) - b • t
  let V := a • (y*t) - c • t
  let l : Fin 2 × Fin 21 → K := fun ji => ![U,V] ji.1 ji.2
  have hmem : symplecticRotation l ∈ coordinateOrthogonal (conductorProjection x y N).range := by
    apply Submodule.mem_orthogonalBilin.mpr
    rintro _ ⟨n,rfl⟩
    have hx : (n 2).val ⬝ᵥ U = 0 := hX _ (n 2).property
    have hy : (n 1).val ⬝ᵥ V = 0 := hY _ (n 1).property
    have hz : (n 0).val ⬝ᵥ (c • (x*t) - b • (y*t)) = 0 := hZ _ (n 0).property
    change conductorProjection x y N n ⬝ᵥ symplecticRotation l = 0
    rw [← show (n 1).val ⬝ᵥ V - (n 2).val ⬝ᵥ U +
      (n 0).val ⬝ᵥ (c • (x*t) - b • (y*t)) = 0 by rw [hx,hy,hz];ring]
    simp only [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,conductorProjection,
      LinearMap.coe_mk,AddHom.coe_mk,symplecticRotation,LinearEquiv.coe_mk,
      Matrix.cons_val_zero,Matrix.cons_val_one,l,U,V,Pi.sub_apply,Pi.mul_apply,
      Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← he] at hmem
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := hmem
  have hm' : conductorProjection x y B m = l := symplecticRotation.injective hm
  have h0 : (m 1).val - x*(m 0).val = U := funext (fun i => congrFun hm' (0,i))
  have h1 : (m 2).val - y*(m 0).val = V := funext (fun i => congrFun hm' (1,i))
  refine ⟨(m 0).val + a • t,by rw [add_sub_cancel_right];exact (m 0).property,?_,?_⟩
  · rw [mul_add,mul_smul_comm,add_sub_assoc,← show (m 1).val - x*(m 0).val = a • (x*t) - b • t from h0,
      add_sub_cancel]
    exact (m 1).property
  · rw [mul_add,mul_smul_comm,add_sub_assoc,← show (m 2).val - y*(m 0).val = a • (y*t) - c • t from h1,
      add_sub_cancel]
    exact (m 2).property

#print axioms exact_rotation
#print axioms lambda_exists
end R21.Joint
