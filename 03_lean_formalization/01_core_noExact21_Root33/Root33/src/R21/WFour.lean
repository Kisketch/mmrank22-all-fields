import R21.WFlags
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

theorem row_first [IsAlgClosed K] (hb : Bounds d) : f.S₁.map f.row = ⊤ := by
  by_contra hn
  have ht := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at ht
  have hz : coordinateOrthogonal (f.S₁.map f.row) ≠ ⊥ := by
    intro e
    have hh := finrank_coordinateOrthogonal (f.S₁.map f.row)
    rw [e,finrank_bot,Fintype.card_fin] at hh
    exact ht.not_ge (Nat.le_of_sub_eq_zero hh.symm)
  obtain ⟨s,hs,h0⟩ := (coordinateOrthogonal (f.S₁.map f.row)).ne_bot_iff.mp hz
  have he (w : Word K) (hw : w ∈ f.S₁) : f.row w ⬝ᵥ s = 0 :=
    hs _ (Submodule.mem_map_of_mem hw)
  apply h0
  apply f.no_band
  · apply (mem_traceComplement _ _).mpr
    intro C hC
    rw [f.read_a]
    apply he
    apply stay
    rw [f.all_code hb]
    exact hC
  · apply (mem_traceComplement _ _).mpr
    intro C hC
    have hc : d.toCoefficients.gamma C ∈ f.S := by rw [f.all_code hb];exact hC
    rw [f.read_b _ _ hc]
    exact he _ (shift hc)

theorem bottom [IsAlgClosed K] (hb : Bounds d) :
    finrank K (f.K₁ ⊓ f.S : Submodule K (Word K)) = 1 := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq f.K₁ f.S
  have hl : f.K₁ ⊔ f.S ≤ f.S₁ := sup_le
    (fun w hw => ((f.pair_iff w).mp hw).1) stay
  have he := (Submodule.finrank_mono hl).trans f.gain.le
  have hk := f.two hb
  have hle : f.K₁ ⊓ f.S ≤ f.K₁ := inf_le_left
  have hhi : finrank K (f.K₁ ⊓ f.S : Submodule K (Word K)) ≤ 2 :=
    (Submodule.finrank_mono hle).trans hk.le
  rw [(f.dims hb).1] at he hh
  by_contra hne
  have heq : f.K₁ ⊓ f.S = f.K₁ := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hsub : f.K₁ ≤ f.S := inf_eq_left.mp heq
  have hm : f.nullRow ≤ f.S₁ := by
    intro w hw
    obtain ⟨⟨a,b⟩,he⟩ := f.twice_onto hb ⟨w,hw⟩
    have hv : a.val + b.val * f.t = w := congrArg Subtype.val he
    rw [← hv]
    exact f.S₁.add_mem (stay (hsub a.property)) (shift (hsub b.property))

  have hdim := (f.row.domRestrict f.S₁).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq f.S₁,
    Submodule.map_comap_subtype,LinearMap.range_domRestrict,f.gain] at hdim
  have he' : f.S₁ ⊓ f.row.ker = f.nullRow :=
    le_antisymm (inf_le_inf_right _ (show f.S₁ ≤ f.S₂ from stay)) (le_inf hm inf_le_right)
  rw [he',(f.dims hb).2,(f.dims hb).1,f.row_first hb,finrank_top,Module.finrank_pi,
    Fintype.card_fin] at hdim
  omega

noncomputable def combine [IsAlgClosed K] (hb : Bounds d) :
    (f.R × f.R) →ₗ[K] L d η where
  toFun z := ⟨f.front z.1 + f.back z.2,(L d η).add_mem (f.front_mem hb _) (f.back_mem hb _)⟩
  map_add' := by intros;apply Subtype.ext;simp [add_add_add_comm]
  map_smul' := by intros;apply Subtype.ext;simp [smul_add]

theorem combine_bij [IsAlgClosed K] (hb : Bounds d) : Function.Bijective (f.combine hb) := by
  have hi : Function.Injective (f.combine hb) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨z,w⟩ he
    have hz : f.front z + f.back w = 0 := congrArg Subtype.val he
    have hw (i : Fin 3) : w.val.2 i = 0 := by
      let c : Col K := ![z.val.1 i,z.val.2 i + w.val.1 i,w.val.2 i]
      have hh : ∑ j, c j • ![f.a,f.b,f.c] j = 0 := by
        funext k
        have ht := congrArg (fun A : Box K => A i k) hz
        simp only [front,back,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_apply,vecMulVec_apply,
          Matrix.zero_apply] at ht
        simp [c,Fin.sum_univ_succ]
        linear_combination ht
      exact Fintype.linearIndependent_iff.mp f.abc c hh 2
    have hw' := f.axis_zero hb w (funext hw)
    rw [hw',map_zero,add_zero] at hz
    have hz2 : z.val.2 = 0 := by
      funext i
      have hh : z.val.1 i • f.a + z.val.2 i • f.b = 0 := by
        funext k
        exact congrArg (fun A : Box K => A i k) hz
      exact (LinearIndependent.pair_iff.mp f.ab _ _ hh).2
    exact Prod.ext (f.axis_zero hb z hz2) hw'
  have hd : finrank K (f.R × f.R) = finrank K (L d η) := by
    rw [Module.finrank_prod,f.dimR hb,f.five.dimL]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

end Frame
end R21.W
