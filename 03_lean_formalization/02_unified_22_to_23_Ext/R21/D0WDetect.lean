import R21.D0Level

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.DoubleChart
variable {K J : Type*} [Field K] [Fintype J] (C : DoubleChart K J)

theorem W_detect (eq : C.X = C.Y) (h : J → K) (hh : h ∈ C.W) (hn : h ∉ C.X)
    (z : J → K) (hz : z ∈ C.P ⊔ C.Q) (he : h*z ∈ C.B) : z ∈ C.X := by
  classical
  have hs : K ∙ h ⊔ C.X ≤ C.P :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hh.1) C.XP
  have hnot : ¬C.P ≤ K ∙ h ⊔ C.X := by
    intro h'
    have hdim := Submodule.finrank_mono h'
    rw [C.rP,line_sum _ hn,C.rX] at hdim
    omega
  obtain ⟨t, ht, ht'⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hp : K ∙ t ⊔ (K ∙ h ⊔ C.X) = C.P := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ht) hs)
    rw [line_sum _ ht',line_sum _ hn,C.rP,C.rX]
  have hinc : K ∙ h ⊔ C.X ≤ C.Q := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hh.2) (eq.le.trans C.YQ)
  rw [← hp,sup_assoc,sup_eq_right.mpr hinc] at hz
  obtain ⟨a,u,hu,rfl⟩ := expand_one hz
  have hm : h*u + t*(a • h) ∈ C.B := by
    rw [mul_smul_comm,mul_comm t h,add_comm,← mul_smul_comm,← mul_add]
    exact he
  obtain ⟨h1,h2⟩ := C.product_test h t hh.1 hn ht ht' u _ hu (C.Q.smul_mem a hh.2) hm
  have ha : a = 0 := by
    by_contra hne
    exact hn (eq.ge ((C.Y.smul_mem_iff hne).mp h2))
  rw [ha,zero_smul,zero_add]
  exact eq.ge h1

theorem W_rank_mul (eq : C.X = C.Y) (hw : finrank K C.W = 3)
    (h : J → K) (hh : h ∈ C.W) (hn : h ∉ C.X) :
    4 ≤ finrank K ((C.P ⊔ C.Q : Submodule K (J → K)).map (LinearMap.mulLeft K h)) := by
  classical
  let U := C.P ⊔ C.Q
  let f := LinearMap.mulLeft K h
  have hl : U ⊓ f.ker < C.X := by
    apply lt_of_le_of_ne
    · intro z hz
      have h0 : h*z = 0 := hz.2
      exact C.W_detect eq h hh hn z hz.1 (by rw [h0];exact C.B.zero_mem)
    · intro he
      have hm : (1 : J → K) ∈ U ⊓ f.ker := he.ge C.unitX
      have hz : h*1 = 0 := hm.2
      rw [mul_one] at hz
      exact hn (by rw [hz]; exact C.X.zero_mem)
  have hi := Submodule.finrank_lt_finrank_of_lt hl
  rw [C.rX] at hi
  have hs := Submodule.finrank_sup_add_finrank_inf_eq C.P C.Q
  change finrank K U + finrank K C.W = _ at hs
  rw [hw,C.rP,C.rQ] at hs
  have hr := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U,Submodule.map_comap_subtype] at hr
  change 4 ≤ finrank K (U.map f)
  omega

theorem x_nonlinear : ¬ C.Q.map (LinearMap.mulLeft K C.x) ≤ K ∙ C.x := by
  classical
  intro hl
  let f := LinearMap.mulLeft K C.x
  have h0 : C.x ≠ 0 := fun h => C.nx (by rw [h]; exact Submodule.zero_mem _)
  have h1 := cost_pos (C.X_le C.xX) h0 C.costX {i | C.x i ≠ 0} (fun _ h => h)
  have h2 := Submodule.finrank_mono hl
  rw [finrank_span_singleton h0] at h2
  have hm : (⊤ : Submodule K (J → K)).map f ≤ C.B.map f := by
    rw [Submodule.map_le_iff_le_comap, ← C.total]
    apply sup_le
    · exact fun v hv => ⟨v,hv,rfl⟩
    apply Submodule.mul_le.mpr
    intro a ha b hb
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hl ⟨b,hb,rfl⟩)
    change c • C.x = C.x * b at hc
    change C.x*(a*b) ∈ C.B.map f
    rw [mul_left_comm,← hc,mul_smul_comm,mul_comm a]
    exact Submodule.smul_mem _ _ ⟨a,C.P_le ha,rfl⟩
  have ht := rank_step C.Q C.B C.Q_le f
  rw [C.rQ,C.rB] at ht
  have hb := Submodule.finrank_mono hm
  rw [show f = LinearMap.mulLeft K C.x from rfl,full_times] at hb
  change finrank K (C.Q.map f) ≤ 1 at h2
  change _ ≤ finrank K (C.B.map f) at hb
  omega

end Kernel21.D0.DoubleChart