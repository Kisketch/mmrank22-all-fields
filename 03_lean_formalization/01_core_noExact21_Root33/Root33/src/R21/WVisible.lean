import R21.WCover
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

noncomputable def twice :
    (f.K₁ × f.K₁) →ₗ[K] f.nullRow where
  toFun p := ⟨p.1.val + p.2.val * f.t,
    f.nullRow.add_mem (f.toNull p.1.property).1 (f.toNull p.2.property).2⟩
  map_add' := by intros;apply Subtype.ext;simp [add_mul,add_add_add_comm]
  map_smul' := by intros;apply Subtype.ext;simp [smul_add,smul_mul_assoc]

theorem twice_onto [IsAlgClosed K] (hb : Bounds d) : Function.Surjective f.twice := by
  have hh : finrank K (f.K₁ × f.K₁) = finrank K f.nullRow := by
    rw [Module.finrank_prod,f.two hb,(f.dims hb).2]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hh).mp
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ hab
  have he : a.val + b.val * f.t = 0 := congrArg Subtype.val hab
  have hz := f.toNull b.property
  have hneg : b.val * f.t = -a.val := eq_neg_of_add_eq_zero_right he
  have hb0 : b.val = 0 := f.no_three _ hz.1 hz.2 (by
    rw [hneg,neg_mul]
    exact f.nullRow.neg_mem (f.toNull a.property).2)
  rw [hb0,zero_mul,add_zero] at he
  exact Prod.ext (Subtype.ext he) (Subtype.ext hb0)

theorem visible [IsAlgClosed K] (hb : Bounds d) (i : Fin 21) (hi : i ∈ f.J) :
    Active f.K₁ i := by
  obtain ⟨w,hw,hn⟩ := f.visible₂ hb i hi
  obtain ⟨⟨a,b⟩,he⟩ := f.twice_onto hb ⟨w,hw⟩
  have hv : a.val + b.val * f.t = w := congrArg Subtype.val he
  by_cases ha : a.val i = 0
  · refine ⟨b.val,b.property,?_⟩
    intro hh
    exact hn (by rw [← hv];simp [ha,hh])
  · exact ⟨a.val,a.property,ha⟩

end Frame
end R21.W
