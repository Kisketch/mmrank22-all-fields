import R21.D0DoubleD4

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K J : Type*} [Field K] [Fintype J]

structure Mixed (C : DoubleChart K J) where
  h : J → K
  t : J → K
  n : J → K
  hW : h ∈ C.W
  hx : h ∉ C.X
  hy : h ∉ C.Y
  tP : t ∈ C.P
  tR : t ∉ C.R
  nQ : n ∈ C.Q
  nR : n ∉ C.R
  rR : finrank K C.R = 4
  rW : finrank K C.W = 2
  diff : C.X ≠ C.Y

namespace Mixed
variable {C : DoubleChart K J} (T : Mixed C)

def flip : Mixed C.flip where
  h := T.h
  t := T.n
  n := T.t
  hW := by rw [C.dual_W];exact T.hW
  hx := T.hy
  hy := T.hx
  tP := T.nQ
  tR := T.nR
  nQ := T.tP
  nR := T.tR
  rR := T.rR
  rW := by rw [C.dual_W];exact T.rW
  diff := Ne.symm T.diff

theorem xny (T : Mixed C) : C.x ∉ C.Y :=
  fun h => C.nx (axis_line C.X C.Y C.rX C.unitX C.unitY
    (fun h' => T.diff (Submodule.eq_of_le_of_finrank_eq h' (C.rX.trans C.rY.symm))) C.x C.xX h)

theorem XQ (T : Mixed C) : ¬ C.X ≤ C.Q := by
  intro h
  have hl : C.X ≤ C.W := le_inf C.XP h
  have he := Submodule.eq_of_le_of_finrank_eq hl (C.rX.trans T.rW.symm)
  exact T.hx (he.ge T.hW)

theorem yPout (T : Mixed C) : C.y ∉ C.P := by
  intro h
  exact C.ny (axis_line C.Y C.P C.rY C.unitY (C.XP C.unitX) T.flip.XQ C.y C.yY h)

theorem hR : T.h ∈ C.R := C.W_le T.hW

theorem R_form : C.R = K ∙ C.y ⊔ (K ∙ T.h ⊔ C.X) := by
  have hn : C.y ∉ K ∙ T.h ⊔ C.X := by
    intro h
    exact T.yPout ((sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr T.hW.1) C.XP) h)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [sup_le_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem]
    exact ⟨C.Y_le C.yY,T.hR,C.X_le⟩
  · rw [line_sum _ hn,line_sum _ T.hx,C.rX,T.rR]

theorem P_form : C.P = K ∙ T.t ⊔ (K ∙ T.h ⊔ C.X) := by
  have hn : T.t ∉ K ∙ T.h ⊔ C.X := fun h =>
    T.tR ((sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr T.hR) C.X_le) h)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [sup_le_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem]
    exact ⟨T.tP,T.hW.1,C.XP⟩
  · rw [line_sum _ hn,line_sum _ T.hx,C.rX,C.rP]

theorem Q_form : C.Q = K ∙ T.n ⊔ (K ∙ T.h ⊔ C.Y) := T.flip.P_form

theorem hc : T.h ∉ K ∙ (1 : J → K) :=
  fun h => T.hx ((Submodule.span_singleton_le_iff_mem _ _).mpr C.unitX h)

theorem h2 : T.h*T.h ∉ C.B :=
  fun h => T.hy (C.product_nz T.h T.h T.hW.1 T.hx T.hW.2 h)

theorem xh : C.x * T.h ∈ C.R := C.xQ _ T.hW.2
theorem yh : C.y * T.h ∈ C.R := C.yP _ T.hW.1

def H := K ∙ (T.h*T.h) ⊔ C.R

theorem vec (r : J → K) (hr : r ∈ C.R) :
    ∃ a b c d : K, r = a • C.y + (b • T.h + (c • C.x + d • (1 : J → K))) := by
  rw [T.R_form] at hr
  obtain ⟨a,w,hw,rfl⟩ := expand_one hr
  obtain ⟨b,u,hu,rfl⟩ := expand_one hw
  obtain ⟨c,d,rfl⟩ := axis_decompose C.unitX C.rX C.xX C.nx hu
  exact ⟨a,b,c,d,rfl⟩

theorem h_mul (r : J → K) (hr : r ∈ C.R) : T.h*r ∈ T.H := by
  obtain ⟨a,b,c,d,rfl⟩ := T.vec r hr
  rw [mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    mul_one,mul_comm T.h C.x,mul_comm T.h C.y]
  exact T.H.add_mem (T.H.smul_mem _ (Submodule.mem_sup_right T.yh)) (T.H.add_mem
    (T.H.smul_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    (T.H.add_mem (T.H.smul_mem _ (Submodule.mem_sup_right T.xh))
      (T.H.smul_mem _ (Submodule.mem_sup_right T.hR))))

theorem h_sq_test (v : J → K) (hv : v ∈ C.Q) (h : T.h*v ∈ T.H) :
    v ∈ K ∙ T.h ⊔ C.Y := by
  obtain ⟨k,u,hu,he⟩ := expand_one h
  have he' : T.h * (v - k • T.h) ∈ C.B := by
    rw [mul_sub,mul_smul_comm,he,add_sub_cancel_left]
    exact C.RB hu
  have hm := C.product_nz T.h _ T.hW.1 T.hx (C.Q.sub_mem hv (C.Q.smul_mem _ T.hW.2)) he'
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨k,rfl⟩,
    _,hm,by rw [add_comm,sub_add_cancel]⟩

end Mixed
end Kernel21.D0