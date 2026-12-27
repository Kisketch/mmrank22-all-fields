import R21.WKern
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

theorem size : 4 ≤ finrank K f.S ∧ finrank K f.S ≤ 5 := by
  have he : finrank K f.S = finrank K f.A + 2 := f.cost
  have hb := f.base
  have hl : f.S ≤ code d η := fun w hw => ((f.exactA w).mp hw).1
  exact ⟨by omega,(Submodule.finrank_mono hl).trans f.five.dimE.le⟩

noncomputable def triple : f.S →ₗ[K] f.hrange × f.hrange × f.hrange where
  toFun w := (⟨f.row w.val,_,stay (stay w.property),rfl⟩,
    ⟨f.row (w.val * f.t),_,stay (shift w.property),rfl⟩,
    ⟨f.row (w.val * f.t * f.t),_,shift (shift w.property),rfl⟩)
  map_add' := by intros;apply Prod.ext <;> simp [add_mul] <;> first | rfl | exact ⟨rfl,rfl⟩
  map_smul' := by intros;apply Prod.ext <;> simp [smul_mul_assoc] <;> first | rfl | exact ⟨rfl,rfl⟩

theorem triple_inj [IsAlgClosed K] : Function.Injective f.triple := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have h1 : f.row w.val = 0 := congrArg Subtype.val (congrArg Prod.fst hw)
  have h2 : f.row (w.val*f.t) = 0 := congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd hw))
  have h3 : f.row (w.val*f.t*f.t) = 0 := congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd hw))
  exact Subtype.ext (f.no_three _ ⟨stay (stay w.property),h1⟩
    ⟨stay (shift w.property),h2⟩ ⟨shift (shift w.property),h3⟩)

theorem row_lower [IsAlgClosed K] : 2 ≤ finrank K f.hrange := by
  have he := LinearMap.finrank_le_finrank_of_injective f.triple_inj
  rw [Module.finrank_prod,Module.finrank_prod] at he
  have hs := f.size.1
  omega

theorem pair_size [IsAlgClosed K] :
    finrank K f.K₁ = 1 ∨ finrank K f.K₁ = 2 := by
  have hh := f.row_dim
  have hm := f.size.2
  have h1 := f.double
  have h2 := f.row_lower
  have h3 := f.pair_pos
  have he := f.dimK
  omega

theorem null_feed (w : f.S₁) (hw : w ∈ f.pair.ker) :
    (f.feed w).range ≤ f.pairV.ker := by
  rintro _ ⟨y,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext a
  rw [f.read_feed,LinearMap.mem_ker.mp hw,smul_zero]
  rfl

theorem small_feed (h : finrank K f.K₁ = 1) (w : f.S₁) (hw : w ∈ f.pair.ker) :
    finrank K (f.feed w).range ≤ 2 := by
  have hb := f.pair_budget.trans f.card
  have he := f.pair.finrank_range_add_finrank_ker
  rw [f.gain,← f.dimK,h] at he
  have hh := Submodule.finrank_mono (f.null_feed w hw)
  change 3 * finrank K f.pair.range + finrank K f.pairV.ker ≤ 3 * finrank K f.S + 2 at hb
  omega

end Frame
end R21.W
