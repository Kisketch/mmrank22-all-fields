import R21.WGrow
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)
noncomputable abbrev S := M d η * f.A
noncomputable abbrev P := Part f.A f.x
noncomputable abbrev S₁ := grow f.t f.S
noncomputable abbrev S₂ := grow f.t f.S₁

def OnJ (T : Submodule K (Word K)) : Prop := ∀ w ∈ T, ∀ j ∉ f.J, w j = 0

theorem onA : f.OnJ f.A := fun w hw j hj => by
  by_contra hn
  exact hj (f.supp w hw j hn)
theorem onS : f.OnJ f.S := fun w hw => ((f.exactA w).mp hw).2
theorem onGrow (T : Submodule K (Word K)) (hs : f.OnJ T) : f.OnJ (grow f.t T) := by
  intro w hw j hj
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
  change x j + z j * f.t j = 0
  rw [hs x hx j hj,hs z hz j hj,zero_mul,zero_add]
theorem onS₁ : f.OnJ f.S₁ := f.onGrow _ f.onS
theorem onS₂ : f.OnJ f.S₂ := f.onGrow _ f.onS₁

theorem dimPart (T : Submodule K (Word K)) (hs : f.OnJ T) :
    finrank K (Part T f.x) = finrank K T := by
  let g := (LinearMap.mulRight K f.x).domRestrict T
  have hin : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ f.J
    · exact mul_right_cancel₀ (f.unit j hj) (congrFun he j)
    · rw [hs _ a.property j hj,hs _ b.property j hj]
  have hr : g.range = Part T f.x := LinearMap.range_domRestrict _ _
  rw [← hr,LinearMap.finrank_range_of_inj hin]

theorem coords (T : Submodule K (Word K)) (hs : f.OnJ T) (w : Word K) (hw : w ∈ T) :
    f.y*w = (w*f.x)*f.t ∧ f.z*w = ((w*f.x)*f.t)*f.t := by
  constructor <;> funext j <;> simp only [Pi.mul_apply]
  · by_cases hj : j ∈ f.J
    · rw [f.step j hj];ring
    · rw [hs _ hw j hj];ring
  · by_cases hj : j ∈ f.J
    · rw [f.step₂ j hj];ring
    · rw [hs _ hw j hj];ring

theorem grow_twice (T : Submodule K (Word K)) (hs : f.OnJ T) :
    grow f.t (grow f.t (Part T f.x)) = M d η * T := by
  let Z := M d η * T
  have h0 : Part T f.x ≤ Z := by
    rintro _ ⟨w,hw,rfl⟩
    change w * f.x ∈ Z
    rw [mul_comm]
    exact Submodule.mul_mem_mul f.hx hw
  have h1 : ∀ v ∈ Part T f.x, v*f.t ∈ Z := by
    rintro _ ⟨w,hw,rfl⟩
    change (w*f.x)*f.t ∈ Z
    rw [← (f.coords T hs w hw).1]
    exact Submodule.mul_mem_mul f.hy hw
  apply le_antisymm
  · apply grow_le (grow_le h0 h1)
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hb
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
    rw [add_mul]
    apply Z.add_mem (h1 a ha)
    change ((u*f.x)*f.t)*f.t ∈ Z
    rw [← (f.coords T hs u hu).2]
    exact Submodule.mul_mem_mul f.hz hu
  · apply Submodule.mul_le.mpr
    intro m hm w hw
    obtain ⟨a,b,c,rfl⟩ := f.expand m hm
    have hw' : w*f.x ∈ Part T f.x := ⟨w,hw,rfl⟩
    rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      (f.coords T hs w hw).1,(f.coords T hs w hw).2,mul_comm f.x w]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (stay (stay hw')))
      (Submodule.smul_mem _ _ (stay (shift hw')))) (Submodule.smul_mem _ _ (shift (shift hw')))

end Frame
end R21.W
