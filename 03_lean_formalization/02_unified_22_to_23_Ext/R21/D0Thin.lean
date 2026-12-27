import R21.D0Trap

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.SingleChart
variable {K J : Type*} [Field K] [Fintype J] (C : SingleChart K J)

theorem thin (x t y : J → K) (hx : x ∈ C.X) (hn : x ∉ C.Y)
    (hy : y ∈ C.Y) (hy' : y ∉ K ∙ (1 : J → K))
    (hp : C.P = K ∙ t ⊔ (K ∙ x ⊔ C.Y))
    (ht : x * t ∈ C.X) (h : ∀ b ∈ C.Q, x * b ∈ K ∙ x ⊔ C.Y) : False := by
  classical
  let V := K ∙ x ⊔ C.Y
  let f := LinearMap.mulLeft K x
  let U := C.Q.map f
  have hv : finrank K V = 3 := by unfold V; rw [line_sum _ hn,C.rY]
  have hl : U ≤ V := by rintro _ ⟨b,hb,rfl⟩; exact h b hb
  have hz : ∃ i, x i = 0 := by
    by_contra! h0
    have hi : Function.Injective f := by
      intro u v he
      funext i
      exact mul_left_cancel₀ (h0 i) (congrFun he i)
    have hq := (Submodule.equivMapOfInjective f hi C.Q).finrank_eq
    have hu : finrank K U ≤ 3 := (Submodule.finrank_mono hl).trans hv.le
    change finrank K C.Q = finrank K U at hq
    rw [C.rQ] at hq
    omega
  obtain ⟨i,hi⟩ := hz
  have hnot : (1 : J → K) ∉ U := by
    rintro ⟨u,_,hu⟩
    have he : x i * u i = 1 := congrFun hu i
    rw [hi,zero_mul] at he
    exact zero_ne_one he
  have hr := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl (fun he =>
    hnot (he.symm ▸ (show (1 : J → K) ∈ V from Submodule.mem_sup_right C.hY))))
  have hn1 : x ∉ K ∙ (1 : J → K) := fun h => hn ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hY h)
  have hx0 : x ≠ 0 := by intro h; apply hn; rw [h]; exact C.Y.zero_mem
  have htx : t*x ∈ K ∙ x := by
    obtain ⟨a,b,he⟩ := axis_decompose C.hX C.rX hx hn1 ht
    have hb := congrFun he i
    simp [hi] at hb
    rw [mul_comm, he, ← hb, zero_smul, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩
  by_cases hU : U ≤ K ∙ x
  · exact C.product_line x t hx hx0 hp hU (Or.inl htx)
  obtain ⟨z,hz,hz'⟩ := IsConcreteLE.not_le_iff_exists.mp hU
  obtain ⟨k,w,hw,he⟩ := expand_one (hl hz)
  have hxU : x ∈ U := ⟨1,C.hYQ C.hY,mul_one x⟩
  have hwU : w ∈ U := by
    rw [he] at hz
    exact (U.add_mem_iff_right (U.smul_mem k hxU)).mp hz
  have hw0 : w ∉ K ∙ x := by
    intro h'
    apply hz'
    rw [he]
    exact Submodule.add_mem _ (Submodule.mem_span_singleton.mpr ⟨k,rfl⟩) h'
  have hne : w ≠ 0 := by intro h'; apply hw0; rw [h']; exact Submodule.zero_mem _
  have hle : K ∙ w ⊔ K ∙ x ≤ U :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hwU)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hxU)
  have h2 := Submodule.finrank_mono hle
  rw [line_sum _ hw0, finrank_span_singleton hx0] at h2
  have hu : finrank K U = 2 := by omega
  have hu' := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [line_sum _ hw0, finrank_span_singleton hx0, hu])
  rw [sup_comm] at hu'
  exact C.product_plane x t y w hx hx0 hp hy hy' hw hne hu'.symm hu htx

end Kernel21.D0.SingleChart