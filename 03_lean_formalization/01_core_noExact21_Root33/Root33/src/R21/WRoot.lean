import R21.WOne
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {f : Frame d η}
namespace OneCase
variable (p : OneCase f)

theorem null_y : ∃ y : Col K, y ≠ 0 ∧ p.rho y = 0 := by
  have hh := p.rho.finrank_range_add_finrank_ker
  have hp := Submodule.finrank_le p.rho.range
  have he : finrank K (Col K) = 3 := by simp [Col]
  rw [Module.finrank_self] at hp
  have hn : p.rho.ker ≠ ⊥ := by intro hz;rw [hz,finrank_bot] at hh;omega
  obtain ⟨y,hy,h⟩ := p.rho.ker.ne_bot_iff.mp hn
  exact ⟨y,h,hy⟩

theorem kill [IsAlgClosed K] (v : Word K) (hv : v ∈ f.S)
    (hz : ∀ j ∈ p.T, v j = 0) : v = 0 := by
  obtain ⟨y,hy,hh⟩ := p.null_y
  apply f.supported_zero v hv y hy
  funext j
  by_cases hj : j ∈ p.O
  · rw [Pi.mul_apply,p.shared j hj,hh,mul_zero];rfl
  by_cases hJ : j ∈ f.J
  · rw [Pi.mul_apply,Pi.mul_apply,hz j ⟨hJ,hj⟩,zero_mul,zero_mul];rfl
  · rw [Pi.mul_apply,Pi.mul_apply,f.onS _ hv j hJ,zero_mul,zero_mul];rfl

theorem inj [IsAlgClosed K] : Function.Injective (coordinateRestriction f.S p.T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v he
  exact Subtype.ext (p.kill v.val v.property (fun j hj => congrFun he ⟨j,hj⟩))

theorem out [IsAlgClosed K] : p.w.val ∉ f.S := by
  intro h
  exact p.hn (Subtype.ext (p.kill p.w.val h (fun j hj => by
    by_contra hh
    exact hj.2 hh)))

theorem decomp [IsAlgClosed K] (v : Word K) (hv : v ∈ f.S₁) :
    ∃ b ∈ f.S, ∃ c : K, v = b + c • p.w.val := by
  have hl : f.S ⊔ K ∙ p.w.val ≤ f.S₁ :=
    sup_le stay (by rw [Submodule.span_singleton_le_iff_mem];exact p.w.property)
  have ht : f.S < f.S ⊔ K ∙ p.w.val := lt_of_le_not_ge le_sup_left
    (fun hh => p.out (hh (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
  have he := Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl)
    (by rw [f.gain];exact Submodule.finrank_lt_finrank_of_lt ht))
  rw [← he] at hv
  obtain ⟨b,hb,a,ha,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨b,hb,c,rfl⟩

theorem multiple [IsAlgClosed K] (v : Word K) (hv : v ∈ f.S₁)
    (hz : ∀ j ∈ p.T, v j = 0) : ∃ a : K, v = a • p.w.val := by
  obtain ⟨b,hb,c,rfl⟩ := p.decomp v hv
  have he : b = 0 := p.kill b hb (by
    intro j hj
    have hw : p.w.val j = 0 := by by_contra hn;exact hj.2 hn
    simpa [hw] using hz j hj)
  exact ⟨c,by rw [he,zero_add]⟩

def Root (a : K) (v : Word K) : Prop :=
  v ∈ f.S ∧ ∀ j ∈ p.T, v j ≠ 0 → f.t j = a

def group (a : K) := {j | j ∈ p.T ∧ f.t j = a}

theorem root_rel [IsAlgClosed K] {a : K} {v : Word K} (hr : p.Root a v) :
    ∃ c : K, v * f.t = a • v + c • p.w.val := by
  have hm : v * f.t - a • v ∈ f.S₁ := f.S₁.sub_mem (shift hr.1) (stay (f.S.smul_mem _ hr.1))
  obtain ⟨c,hc⟩ := p.multiple _ hm (by
    intro j hj
    by_cases hv : v j = 0
    · simp [hv]
    · simp [hr.2 j hj hv,mul_comm])
  exact ⟨c,by rw [sub_eq_iff_eq_add.mp hc,add_comm]⟩

end OneCase
end R21.W
