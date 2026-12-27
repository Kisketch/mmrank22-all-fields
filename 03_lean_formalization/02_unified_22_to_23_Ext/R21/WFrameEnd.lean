import R21.WScalar
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

theorem scale_limit [IsAlgClosed K] (hb : Bounds d) (b : Word K) (hB : b ∈ f.K₁ ⊓ f.S)
    (hB0 : b ≠ 0) (i : Fin 21) (hi : i ∈ f.J) (w : Word K) (hw : w ∈ f.K₁)
    (hn : w ≠ 0) (hwi : w i = 0) : False := by
  let Z := {j ∈ f.J | w j = 0}
  let T := f.J \ Z
  have hfull := f.base_full hb b hB hB0
  obtain ⟨v,hv⟩ := f.factor hb b hB hB0 w hw η
  rw [f.unit_r,mul_one] at hv
  have hv0 : v ≠ 0 := by intro h;rw [h,map_zero,mul_zero] at hv;exact hn hv
  have hz : Z.ncard ≤ 7 := by
    apply hb.planeU v hv0
    intro j hj
    have hj0 : w j = 0 := hj.2
    have h' : b j * f.r v j = 0 := (congrFun hv j).symm.trans hj0
    rw [f.actual j hj.1,(mul_eq_zero.mp h').resolve_left (hfull j hj.1),zero_smul]
  have ht : 7 < T.ncard := by
    have h1 := f.five.lower
    rw [← f.total hb] at h1
    have h2 : T.ncard + Z.ncard = f.J.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (show Z ⊆ f.J from fun _ h => h.1)
    omega
  let op (a : Word K) := (LinearMap.mulLeft K a).comp f.r
  have inj : Function.Injective (op w) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y he
    by_contra hne
    apply ht.not_ge
    apply hb.planeU y hne
    intro j hj
    have hwj : w j ≠ 0 := fun h => hj.2 ⟨hj.1,h⟩
    have h' : w j * f.r y j = 0 := congrFun he j
    rw [f.actual j hj.1,(mul_eq_zero.mp h').resolve_left hwj,zero_smul]
  let l : Col K →ₗ[K] K := (LinearMap.proj i).comp f.r
  have hl : l ≠ 0 := by
    intro he
    have h0 : l η = 1 := congrFun f.unit_r i
    rw [he,LinearMap.zero_apply] at h0
    exact zero_ne_one h0
  have hle : (op w).range ≤ l.ker.map (op b) := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := f.factor hb b hB hB0 w hw y
    have he := congrFun hz i
    rw [Pi.mul_apply,Pi.mul_apply,hwi,zero_mul] at he
    exact ⟨z,(mul_eq_zero.mp he.symm).resolve_left (hfull i hi),hz.symm⟩
  have hdim := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le (op b) l.ker)
  rw [LinearMap.finrank_range_of_inj inj] at hdim
  have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hl
  have hb' := hh.le.trans hdim
  exact Nat.not_succ_le_self _ hb'

include f in
theorem impossible [IsAlgClosed K] (hb : Bounds d) : False := by
  have hne : (f.K₁ ⊓ f.S : Submodule K (Word K)) ≠ ⊥ := by
    intro he;have hh := f.bottom hb;rw [he,finrank_bot] at hh;omega
  obtain ⟨b,hB,hB0⟩ := (f.K₁ ⊓ f.S : Submodule K (Word K)).ne_bot_iff.mp hne
  have hlt : K ∙ b < f.K₁ := lt_of_le_of_ne
    (by rw [Submodule.span_singleton_le_iff_mem];exact hB.1)
    (by intro he;have hh := f.two hb;rw [← he,finrank_span_singleton hB0] at hh;omega)
  obtain ⟨v,hv,hn⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hB0
  change b i ≠ 0 at hi
  have hj : i ∈ f.J := by by_contra he;exact hi (f.onS _ hB.2 i he)
  refine f.scale_limit hb b hB hB0 i hj (v - (v i / b i) • b)
    (f.K₁.sub_mem hv (f.K₁.smul_mem _ hB.1)) ?_ ?_
  · exact fun e => hn (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp e).symm⟩)
  · simp [div_mul_cancel₀ _ hi]

end Frame
end R21.W
