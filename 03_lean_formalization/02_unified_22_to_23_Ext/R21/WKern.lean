import R21.WTriple
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

noncomputable abbrev hrange := f.S₂.map f.row
noncomputable abbrev nullRow := f.S₂ ⊓ f.row.ker
noncomputable abbrev K₁ := f.pair.ker.map f.S₁.subtype

theorem dimK : finrank K f.K₁ = finrank K f.pair.ker := Submodule.finrank_map_subtype_eq _ _

theorem zeroRow (w : Word K) (hw : w ∈ f.nullRow) : readV d (w*f.x) = 0 := by
  have he := f.moment_read w hw.1 η
  rw [f.unit_r,mul_one,LinearMap.mem_ker.mp hw.2] at he
  simpa using he

theorem no_three [IsAlgClosed K] (w : Word K) (hw : w ∈ f.nullRow)
    (h1 : w*f.t ∈ f.nullRow) (h2 : w*f.t*f.t ∈ f.nullRow) : w = 0 := by
  have hs : w * f.x ∈ sel f.J := by
    intro j hj
    rw [Pi.mul_apply,f.onS₂ w hw.1 j hj,zero_mul]
  have h0 := f.triple_zero _ hs (f.zeroRow _ hw)
    (by rw [mul_right_comm];exact f.zeroRow _ h1)
    (by rw [show w * f.x * f.t * f.t = w * f.t * f.t * f.x by ring];exact f.zeroRow _ h2)
  funext j
  by_cases hj : j ∈ f.J
  · exact (mul_eq_zero.mp (show w j * f.x j = 0 from congrFun h0 j)).resolve_right (f.unit j hj)
  · exact f.onS₂ w hw.1 j hj

theorem pair_iff (w : Word K) :
    w ∈ f.K₁ ↔ w ∈ f.S₁ ∧ f.row w = 0 ∧ f.row (w*f.t) = 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    have he := LinearMap.mem_ker.mp hv
    exact ⟨v.property,congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro ⟨hw,h1,h2⟩
    exact ⟨⟨w,hw⟩,LinearMap.mem_ker.mpr (Prod.ext h1 h2),rfl⟩

theorem toNull {w : Word K} (hw : w ∈ f.K₁) :
    w ∈ f.nullRow ∧ w*f.t ∈ f.nullRow := by
  obtain ⟨h1,h2,h3⟩ := (f.pair_iff w).mp hw
  exact ⟨⟨stay h1,h2⟩,⟨shift h1,h3⟩⟩

theorem double [IsAlgClosed K] : 2 * finrank K f.K₁ ≤ finrank K f.nullRow := by
  let g : (f.K₁ × f.K₁) →ₗ[K] f.nullRow := {
    toFun p := ⟨p.1.val + p.2.val * f.t,
      f.nullRow.add_mem (f.toNull p.1.property).1 (f.toNull p.2.property).2⟩
    map_add' := by intros;apply Subtype.ext;simp [add_mul,add_add_add_comm]
    map_smul' := by intros;apply Subtype.ext;simp [smul_add,smul_mul_assoc] }
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ hab
    have he : a.val + b.val * f.t = 0 := congrArg Subtype.val hab
    have hb := f.toNull b.property
    have hneg : b.val * f.t = -a.val := eq_neg_of_add_eq_zero_right he
    have hb0 : b.val = 0 := f.no_three _ hb.1 hb.2 (by
      rw [hneg,neg_mul]
      exact f.nullRow.neg_mem (f.toNull a.property).2)
    rw [hb0,zero_mul,add_zero] at he
    exact Prod.ext (Subtype.ext he) (Subtype.ext hb0)
  have ht := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_prod] at ht
  omega

theorem row_dim [IsAlgClosed K] :
    finrank K f.hrange + finrank K f.nullRow = finrank K f.S + 2 := by
  have he := (f.row.domRestrict f.S₂).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq f.S₂,
    Submodule.map_comap_subtype,f.next_gain] at he
  exact he

end Frame
end R21.W
