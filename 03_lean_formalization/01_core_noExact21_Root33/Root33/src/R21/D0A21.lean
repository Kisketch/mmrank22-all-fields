import R21.D0A2

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.SingleChart
variable {K J : Type*} [Field K] [Fintype J] (C : SingleChart K J)

theorem basis_x (x : J → K) (hx : x ∈ C.X) (hx' : x ∉ C.Y)
    (hYP : C.Y ≤ C.P) (hxQ : x ∈ C.Q) :
    K ∙ x ⊔ C.Y = C.P ⊓ C.Q := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨C.hXP hx,hxQ⟩,le_inf hYP C.hYQ⟩
  · rw [line_sum _ hx',C.rY,C.inter]

theorem shared_tail (hYP : C.Y ≤ C.P) (x : J → K) (hx : x ∈ C.X)
    (hx' : x ∉ C.Y) (hxQ : x ∈ C.Q) :
    ∃ t ∈ C.P, t ∉ C.X ⊔ C.Y ∧ C.R = K ∙ t ⊔ C.Q := by
  classical
  have hn : ¬ C.P ≤ C.Q := by
    intro h
    have hm := C.inter
    rw [inf_eq_left.mpr h,C.rP] at hm
    omega
  obtain ⟨t,ht,ht'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  refine ⟨t,ht,?_,?_⟩
  · rw [← C.dim_plane x hx hx',C.basis_x x hx hx' hYP hxQ]
    exact fun h => ht' h.2
  · symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.pR ht)) C.qR
    · rw [line_sum _ ht',C.rQ,C.rR]

theorem shared_transfer (hYP : C.Y ≤ C.P) (x y : J → K) (hx : x ∈ C.X)
    (hx' : x ∉ C.Y) (hy : y ∈ C.Y) (hy' : y ∉ C.X) (hxQ : x ∈ C.Q) :
    x*x ∈ C.X ∧ x*y ∈ K ∙ x ⊔ C.Y ∧ ∀ b ∈ C.Q, x*b ∈ C.Q := by
  classical
  obtain ⟨t,ht,ht',hR⟩ := C.shared_tail hYP x hx hx' hxQ
  have hn : y ∉ K ∙ (1 : J → K) :=
    fun h => hy' ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hX h)
  have hX (b) (hb : b ∈ C.Q) : x*b ∈ C.R := C.left (Submodule.mul_mem_mul hx hb)
  have hY (b) (hb : b ∈ C.P) : y*b ∈ C.R := by
    rw [mul_comm]; exact C.right (Submodule.mul_mem_mul hb hy)
  have hsat := C.two_rows hYP y t hy hy' ht (by rw [C.dim_plane' y hy hy']; exact ht')
  have hex (b) (hb : b ∈ C.Q) : ∃ a : K, ∃ w ∈ C.Q, x*b = a • t + w :=
    expand_one (hR ▸ hX b hb)
  obtain ⟨r,u,hu,he⟩ := hex x hxQ
  obtain ⟨k,v,hv,hf⟩ := hex y (C.hYQ hy)
  have hm : y*u + t*((-k) • x) ∈ C.R := by
    have heq : y*u + t*((-k) • x) = x*v - r • (y*t) := by
      rw [show u = x*x-r • t from by rw [he,add_sub_cancel_left],
        show v = x*y-k • t from by rw [hf,add_sub_cancel_left]]
      ext i
      simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [heq]
    exact C.R.sub_mem (hX _ hv) (C.R.smul_mem _ (hY _ ht))
  obtain ⟨huP,hky⟩ := hsat _ _ hu (C.Q.smul_mem (-k) hxQ) hm
  have hk : k = 0 := by
    by_contra h
    exact hx' ((C.Y.smul_mem_iff (neg_ne_zero.mpr h)).mp hky)
  rw [hk,zero_smul,zero_add] at hf
  have hC := C.basis_x x hx hx' hYP hxQ
  obtain ⟨a,w,hw,hew⟩ := expand_one (show u ∈ K ∙ x ⊔ C.Y from by rw [hC]; exact ⟨huP,hu⟩)
  obtain ⟨γ,δ,hw'⟩ := axis_decompose C.hY C.rY hy hn hw
  rw [hew,hw'] at he
  have key (b) (hb : b ∈ C.Q) :
      γ • b ∈ C.P ∧ ∃ l : K, r • b - l • x ∈ C.Y ∧ x*b - l • t ∈ C.Q := by
    obtain ⟨l,q,hq,hbq⟩ := hex b hb
    have heq : y*(γ • b) + t*(r • b - l • x) = x*q - a • (x*b) - δ • b := by
      rw [show q = x*b-l • t from by rw [hbq,add_sub_cancel_left]]
      have hmul : (x*x)*b = (r • t + (a • x + (γ • y + δ • (1 : J → K))))*b := by rw [he]
      have he' : y*(γ • b) + t*(r • b - l • x) = x*(x*b - l • t) - a • (x*b) - δ • b +
          ((r • t + (a • x + (γ • y + δ • (1 : J → K))))*b - (x*x)*b) := by
        ext i
        simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul]
        ring
      rw [he',hmul,sub_self,add_zero]
    have hmem : y*(γ • b) + t*(r • b - l • x) ∈ C.R := by
      rw [heq]
      exact C.R.sub_mem (C.R.sub_mem (hX _ hq) (C.R.smul_mem _ (hX _ hb)))
        (C.R.smul_mem _ (C.qR hb))
    obtain ⟨h1,h2⟩ := hsat _ _ (C.Q.smul_mem γ hb)
      (C.Q.sub_mem (C.Q.smul_mem _ hb) (C.Q.smul_mem _ hxQ)) hmem
    exact ⟨h1,l,h2,by rw [hbq,add_sub_cancel_left]; exact hq⟩
  have hne : ¬ C.Q ≤ C.P := by
    intro h
    have hle := Submodule.finrank_mono h
    rw [C.rQ,C.rP] at hle
    omega
  have hγ : γ = 0 := by
    by_contra h
    exact hne (fun b hb => (C.P.smul_mem_iff h).mp (key b hb).1)
  have hρ : r = 0 := by
    by_contra h
    apply hne
    intro b hb
    obtain ⟨l,hl,_⟩ := (key b hb).2
    apply (C.P.smul_mem_iff h).mp
    simpa using C.P.add_mem (hYP hl) (C.P.smul_mem l (C.hXP hx))
  have hmul (b) (hb : b ∈ C.Q) : x*b ∈ C.Q := by
    obtain ⟨l,hl,hl'⟩ := (key b hb).2
    rw [hρ,zero_smul,zero_sub] at hl
    have h0 : l = 0 := by
      by_contra h
      exact hx' ((C.Y.smul_mem_iff h).mp (C.Y.neg_mem_iff.mp hl))
    rwa [h0,zero_smul,sub_zero] at hl'
  refine ⟨?_,?_,hmul⟩
  · rw [he,hγ,hρ,zero_smul,zero_add,zero_smul,zero_add]
    exact C.X.add_mem (C.X.smul_mem _ hx) (C.X.smul_mem _ C.hX)
  · rw [hC]
    have hyt := hY t ht
    rw [hR] at hyt
    obtain ⟨b,q,hq,hq'⟩ := expand_one hyt
    have hmem : y * 0 + t * (x*y - b • x) ∈ C.R := by
      have hform : y * 0 + t * (x*y - b • x) = x*q := by
        rw [show q = y*t - b • t from by rw [hq',add_sub_cancel_left]]
        ext i
        simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul]
        ring
      rw [hform]
      exact hX _ hq
    have h' := (hsat _ _ C.Q.zero_mem (C.Q.sub_mem (hmul _ (C.hYQ hy)) (C.Q.smul_mem b hxQ)) hmem).2
    exact ⟨by simpa using C.P.add_mem (hYP h') (C.P.smul_mem b (C.hXP hx)),hmul _ (C.hYQ hy)⟩

end Kernel21.D0.SingleChart