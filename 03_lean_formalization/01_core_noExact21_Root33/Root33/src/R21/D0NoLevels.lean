import R21.D0WDetect
import R21.D0WStable

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.DoubleChart
variable {K J : Type*} [Field K] [Fintype J] (C : DoubleChart K J)

theorem blocked (eq : C.X = C.Y) (hw : finrank K C.W = 3) (s : Set J)
    (hs : s.Nonempty) (ht : sᶜ.Nonempty) (he : coordinateProjection K s 1 ∈ C.X)
    (v : J → K) (hv : v ∈ C.R) (hv0 : coordinateProjection K s v = 0) : v ∈ C.W := by
  classical
  by_contra hn
  have hl : K ∙ v ⊔ C.W ≤ C.R :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) C.W_le
  have hi := Submodule.finrank_mono hl
  rw [line_sum _ hn,hw] at hi
  have hr := C.rR
  have hr' : finrank K C.R = 4 := by omega
  have hh := Submodule.eq_of_le_of_finrank_eq hl (by rw [line_sum _ hn,hw,hr'])
  apply C.unstable eq s hs ht he hr'
  intro u hu
  rw [← hh] at hu
  obtain ⟨a,w,hw',rfl⟩ := expand_one hu
  rw [map_add,map_smul,hv0,smul_zero,zero_add]
  exact C.W_le (C.Wstable eq hw s hs ht he w hw')

theorem hit_side (eq : C.X = C.Y) (hw : finrank K C.W = 3) (s : Set J)
    (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (he : coordinateProjection K s 1 ∈ C.X) (he' : coordinateProjection K sᶜ 1 ∈ C.X)
    (h : J → K) (hh : h ∈ C.W) (hn : h ∉ C.X) (hf : coordinateProjection K s h = h) :
    ∃ a : K, a ≠ 0 ∧ ∀ i ∈ s, C.x i = a := by
  classical
  obtain ⟨a,b,hab,ha,hb⟩ := local_value C.unitX C.nx C.xX C.rX s hs ht he
  refine ⟨a,?_,ha⟩
  intro h0
  have hb0 : b ≠ 0 := fun h => hab (h0.trans h.symm)
  apply C.x_nonlinear
  rintro _ ⟨w, hw', rfl⟩
  have hz : coordinateProjection K s (C.x*w) = 0 := by
    funext i
    by_cases hi : i ∈ s
    · simp [hi, ha i hi,h0]
    · simp [hi]
  have hx := C.blocked eq hw s hs ht he _ (C.xQ _ hw') hz
  rw [(C.one_of_W eq hw h hh hn).1] at hx
  obtain ⟨k,v,hv,hkv⟩ := expand_one hx
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (axis_parts C.X C.rX s hs ht he he' v hv).2
  have h' : coordinateProjection K sᶜ h = 0 := by rw [← hf,cut_off]
  have heq := coordinateProjection_add_compl s (C.x*w)
  rw [hz,zero_add] at heq
  have ho : C.x*w = c • coordinateProjection K sᶜ 1 := by
    rw [← heq,hkv,map_add,map_smul,h',smul_zero,zero_add,hc]
  have hx' : C.x = b • coordinateProjection K sᶜ 1 := by
    ext i
    by_cases hi : i ∈ s
    · simp [hi,ha i hi,h0]
    · simp [hi,hb i hi]
  change C.x*w ∈ K ∙ C.x
  exact Submodule.mem_span_singleton.mpr ⟨c/b, by rw [ho,hx',smul_smul,div_mul_cancel₀ _ hb0]⟩

theorem no_side (eq : C.X = C.Y) (hw : finrank K C.W = 3) (s : Set J)
    (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (he : coordinateProjection K s 1 ∈ C.X) (he' : coordinateProjection K sᶜ 1 ∈ C.X)
    (h : J → K) (hh : h ∈ C.W) (hn : h ∉ C.X) (hf : coordinateProjection K s h = h) :
    False := by
  classical
  obtain ⟨a,ha,hx⟩ := C.hit_side eq hw s hs ht he he' h hh hn hf
  have hw' : finrank K C.flip.W = 3 := by rw [C.dual_W, hw]
  obtain ⟨b,hb,hy⟩ := C.flip.hit_side eq.symm hw' s hs ht (eq.le he) (eq.le he') h
    (by rw [C.dual_W];exact hh) (show h ∉ C.Y by rwa [← eq]) hf
  change ∀ i ∈ s, C.y i = b at hy
  let f := LinearMap.mulLeft K h
  have hzero (i : J) (hi : i ∉ s) : h i = 0 := by
    have h := congrFun hf i
    simpa [hi] using h.symm
  have hle : (C.P ⊔ C.Q : Submodule K (J → K)).map f ≤ C.R.map f := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply sup_le
    · intro u hu
      refine ⟨b⁻¹ • (C.y*u),C.R.smul_mem _ (C.yP _ hu), ?_⟩
      change h * (b⁻¹ • (C.y*u)) = h*u
      ext i
      by_cases hi : i ∈ s
      · simp [hy i hi,hb]
      · simp [hzero i hi]
    · intro u hu
      refine ⟨a⁻¹ • (C.x*u),C.R.smul_mem _ (C.xQ _ hu), ?_⟩
      change h * (a⁻¹ • (C.x*u)) = h*u
      ext i
      by_cases hi : i ∈ s
      · simp [hx i hi,ha]
      · simp [hzero i hi]
  let v := coordinateProjection K sᶜ (1 : J → K)
  have hn' : v ≠ 0 := by
    obtain ⟨i,hi⟩ := ht
    intro h0
    have h := congrFun h0 i
    simp [v,hi] at h
  have hker : K ∙ v ≤ f.ker := by
    rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
    change h*v = 0
    ext i
    by_cases hi : i ∈ s
    · simp [v,hi]
    · simp [hzero i hi]
  have hbound := finrank_map_add_le_of_le_ker f C.R (K ∙ v)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.X_le he')) hker
  rw [finrank_span_singleton hn'] at hbound
  have hlo := (C.W_rank_mul eq hw h hh hn).trans (Submodule.finrank_mono hle)
  have hr := C.rR
  omega

theorem no_shared_levels (eq : C.X = C.Y) (hw : finrank K C.W = 3) (s : Set J)
    (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (he : coordinateProjection K s 1 ∈ C.X) (he' : coordinateProjection K sᶜ 1 ∈ C.X) : False := by
  classical
  obtain ⟨h,hh,hn⟩ := C.h_exists eq hw
  have hst := C.Wstable eq hw s hs ht he
  have hst' := coordinateProjection_compl_stable C.W s hst
  by_cases h1 : coordinateProjection K s h ∈ C.X
  · have hn' : coordinateProjection K sᶜ h ∉ C.X := by
      intro h2
      exact hn (by simpa only [coordinateProjection_add_compl] using C.X.add_mem h1 h2)
    exact C.no_side eq hw sᶜ ht (by rwa [compl_compl]) he' (by rwa [compl_compl])
      _ (hst' h hh) hn' (cut_idem sᶜ h)
  · exact C.no_side eq hw s hs ht he he' _ (hst h hh) h1 (cut_idem s h)

end Kernel21.D0.DoubleChart