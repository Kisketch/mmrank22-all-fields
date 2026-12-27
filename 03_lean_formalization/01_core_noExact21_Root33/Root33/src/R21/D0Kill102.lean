import R21.D0Vanishing

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.SingleChart
variable {K J : Type*} [Field K] [Fintype J] (C : SingleChart K J)

theorem not102 [Infinite K] (rightU : C.P * C.Y ≤ C.U)
    (hcross : C.X * (C.Q ⊓ C.U) ≤ C.U) : C.X ≤ C.Q := by
  classical
  by_contra hn
  obtain ⟨x,hx,hx',y,hy,hy',hX,hY⟩ := C.shifts hn rightU hcross
  obtain ⟨h,hh,hh',hx0,hy0⟩ := C.zero_pair hn x y hx hx' hy hy' hX hY
  have hxne : x ≠ 0 := by intro h; apply hx'; rw [h]; exact C.Y.zero_mem
  have hyne : y ≠ 0 := by intro h; apply hy'; rw [h]; exact C.X.zero_mem
  let L := C.V ⊓ (LinearMap.mulLeft K h).ker
  have hlt : L < C.V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have h1 : (1 : J → K) ∈ L := he.ge C.oneV
    have h0 : h*1 = 0 := h1.2
    rw [mul_one] at h0
    exact hh' (by rw [h0]; exact Submodule.zero_mem _)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [C.dimV] at hdim
  have hxL : x ∈ L := ⟨Submodule.mem_sup_left hx, show h*x = 0 by rw [mul_comm,hx0]⟩
  have hyL : y ∈ L := ⟨Submodule.mem_sup_right hy, show h*y = 0 by rw [mul_comm,hy0]⟩
  have hxy : x ∉ K ∙ y := fun he => hx' ((Submodule.span_singleton_le_iff_mem _ _).mpr hy he)
  have hsp : K ∙ x ⊔ K ∙ y = L := by
    have hs : K ∙ x ⊔ K ∙ y ≤ L :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hxL)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hyL)
    exact Submodule.eq_of_le_of_finrank_eq hs (Nat.le_antisymm (Submodule.finrank_mono hs) (by
      rw [line_sum _ hxy,finrank_span_singleton hyne]; omega))
  have hL : finrank K L = 2 := by rw [← hsp,line_sum _ hxy,finrank_span_singleton hyne]
  let F := C.Q.map (LinearMap.mulLeft K x)
  have hF : F ≤ L := by
    rintro _ ⟨q,hq,rfl⟩
    change x*q ∈ L
    have h0 : h * (x*q) = 0 := by rw [← mul_assoc,mul_comm h,hx0,zero_mul]
    exact ⟨C.W_detect hn hh hh' (C.left (Submodule.mul_mem_mul hx hq))
      (by rw [h0]; exact C.R.zero_mem),h0⟩
  have hYP (p) (hp : p ∈ C.P) : y*p ∈ L := by
    have h0 : h * (y*p) = 0 := by rw [← mul_assoc,mul_comm h,hy0,zero_mul]
    exact ⟨C.W_detect hn hh hh' (by rw [mul_comm]; exact C.right (Submodule.mul_mem_mul hp hy))
      (by rw [h0]; exact C.R.zero_mem),h0⟩
  have hb : C.P * F ≤ K ∙ (x*x) ⊔ F := by
    have H (p) (hp : p ∈ C.P) : p*x ∈ K ∙ (x*x) ⊔ F := by
      rw [C.sum_XW hn] at hp
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hp
      obtain ⟨a,b,rfl⟩ := axis_decompose C.hX C.rX hx
        (fun hi => hx' ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hY hi)) hu
      rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,mul_comm w x]
      refine Submodule.add_mem _ (Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr
        ⟨a,rfl⟩,_,F.smul_mem b ⟨1,C.hYQ C.hY,mul_one x⟩,rfl⟩)
        (Submodule.mem_sup_right ⟨w,hw.2,rfl⟩)
    have hXF : x ∈ F := ⟨1,C.hYQ C.hY,mul_one x⟩
    by_cases hline : F ≤ K ∙ x
    · apply Submodule.mul_le.mpr
      intro p hp q hq
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hline hq)
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ (H p hp)
    · have hlt' : K ∙ x < F := lt_of_le_of_ne
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hXF) (fun he => hline he.ge)
      have hi := Submodule.finrank_lt_finrank_of_lt hlt'
      rw [finrank_span_singleton hxne] at hi
      have he := Submodule.eq_of_le_of_finrank_eq hF
        (Nat.le_antisymm (Submodule.finrank_mono hF) (by omega))
      apply Submodule.mul_le.mpr
      intro p hp q hq
      rw [he,← hsp] at hq
      obtain ⟨a,u,hu,rfl⟩ := expand_one hq
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [mul_add,mul_smul_comm,mul_smul_comm,mul_comm p y]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (H p hp))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right (he.ge (hYP p hp))))
  have hsize : {i | x i ≠ 0}.ncard ≤ 1 + finrank K F :=
    (C.product_support x).trans ((Submodule.finrank_mono hb).trans (one_more _ _))
  have hshort := C.short x hx hxne
  have he := Submodule.eq_of_le_of_finrank_eq hF (le_antisymm (Submodule.finrank_mono hF) (by omega))
  obtain ⟨q,hq,hqy⟩ := (show y ∈ F from he.ge hyL)
  have hcost := C.overlap x hx hxne y hy hyne (fun i hi => by
    change x*q = y at hqy
    rw [← hqy,Pi.mul_apply] at hi
    exact left_ne_zero_of_mul hi)
  change 3 + finrank K F ≤ _ at hcost
  omega

end Kernel21.D0.SingleChart