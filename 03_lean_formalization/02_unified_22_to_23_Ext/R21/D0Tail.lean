import R21.D0Final111

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

structure Tail (C : SingleChart K J) where
  x : J → K
  y : J → K
  h : J → K
  u : J → K
  hx : x ∈ C.X
  hx' : x ∉ K ∙ (1 : J → K)
  hy : y ∈ C.Y
  hy' : y ∉ C.X
  hh : h ∈ C.W
  hh' : h ∉ C.X
  hu : u ∈ C.P
  hu' : u ∉ C.Q
  shared : C.X ≤ C.Q
  xQ : ∀ a ∈ C.Q, x*a ∈ C.U
  PY : C.P * C.Y ≤ C.U
  supportX : 4 ≤ {i | x i ≠ 0}.ncard
  supportY : ∀ b ∈ C.Y, b ≠ 0 → 4 ≤ {i | b i ≠ 0}.ncard

namespace Tail
variable {C : SingleChart K J} (T : Tail C)

def D (C : SingleChart K J) := C.Q ⊓ C.U

theorem xY : T.x ∉ C.Y := fun h =>
  T.hx' (axis_line C.X C.Y C.rX C.hX C.hY (fun hle =>
    C.hXY (Submodule.eq_of_le_of_finrank_eq hle (C.rX.trans C.rY.symm))) T.x T.hx h)
theorem yP : T.y ∉ C.P := fun h => T.hy' (C.inX _ (Submodule.mem_sup_right T.hy) h)
theorem hV : T.h ∉ C.V := fun h => T.hh' (C.inX _ h T.hh.1)
theorem oneD : (1 : J → K) ∈ D C := ⟨C.hYQ C.hY,Submodule.mem_sup_right C.hY⟩
theorem yD : T.y ∈ D C := ⟨C.hYQ T.hy,Submodule.mem_sup_right T.hy⟩
theorem hD : T.h ∈ D C := ⟨T.hh.2,Submodule.mem_sup_left T.hh.1⟩
theorem xD : T.x ∈ D C := ⟨T.shared T.hx,Submodule.mem_sup_left (C.hXP T.hx)⟩
theorem UR (C : SingleChart K J) : C.U ≤ C.R := sup_le C.pR (C.hYQ.trans C.qR)
theorem XV : C.X ≤ C.V := le_sup_left
theorem VD (T : Tail C) : C.V ≤ D C := by
  have hQ := T.shared
  exact sup_le (fun _ h => ⟨hQ h,Submodule.mem_sup_left (C.hXP h)⟩)
    (fun _ h => ⟨C.hYQ h,Submodule.mem_sup_right h⟩)

theorem W_form : C.W = K ∙ T.h ⊔ C.X := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr T.hh) (le_inf C.hXP T.shared)
  · rw [line_sum _ T.hh',C.rX,show finrank K C.W = 3 from C.inter]

theorem P_form : C.P = K ∙ T.u ⊔ (K ∙ T.h ⊔ C.X) := by
  rw [← T.W_form]
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr T.hu) inf_le_left
  · rw [line_sum _ (show T.u ∉ C.W from fun h => T.hu' h.2),C.rP,
      show finrank K C.W = 3 from C.inter]

theorem U_dim (T : Tail C) : finrank K C.U = 5 := by
  have h : C.U = K ∙ T.y ⊔ C.P := by
    unfold SingleChart.U
    calc
      C.P ⊔ C.Y = C.P ⊔ (C.X ⊔ C.Y) := by rw [← sup_assoc, sup_eq_left.mpr C.hXP]
      _ = K ∙ T.y ⊔ C.P := by rw [← C.dim_plane' T.y T.hy T.hy',sup_comm C.P,
          sup_assoc,sup_eq_right.mpr C.hXP]
  rw [h,line_sum _ T.yP,C.rP]

theorem D_dim (T : Tail C) : finrank K (D C) = 4 := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq C.Q C.U
  have he : C.Q ⊔ C.U = C.R := le_antisymm (sup_le C.qR (UR C))
    (C.sum.ge.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
  rw [he,C.rR,C.rQ,T.U_dim] at hh
  unfold D
  omega

theorem D_form : D C = K ∙ T.h ⊔ C.V := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr T.hD) T.VD
  · rw [line_sum _ T.hV,C.dimV,T.D_dim]

theorem U_form : C.U = K ∙ T.u ⊔ D C := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show T.u ∈ C.U from Submodule.mem_sup_left T.hu)) inf_le_right
  · rw [line_sum _ (show T.u ∉ D C from fun h => T.hu' h.1),T.D_dim,T.U_dim]

theorem R_form : C.R = K ∙ T.u ⊔ C.Q := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.pR T.hu)) C.qR
  · rw [line_sum _ T.hu',C.rQ,C.rR]

theorem hV_mem (v : J → K) (hv : v ∈ C.V) : T.h*v ∈ C.U := by
  unfold SingleChart.V at hv
  rw [← C.dim_plane T.x T.hx T.xY] at hv
  obtain ⟨a,z,hz,rfl⟩ := expand_one hv
  rw [mul_add,mul_smul_comm,mul_comm T.h T.x]
  exact C.U.add_mem (C.U.smul_mem _ (T.xQ _ T.hh.2)) (T.PY (Submodule.mul_mem_mul T.hh.1 hz))

theorem test (a b : J → K) (ha : a ∈ C.Q) (hb : b ∈ C.Q)
    (hm : T.h*a + T.u*b ∈ C.R) : a ∈ C.V ∧ b ∈ C.Y :=
  saturated_pair C.P C.Q C.R C.X C.Y C.V T.h T.u C.card C.rQ C.rR C.dimV C.rY
    (T.VD.trans inf_le_left) C.hYQ C.left (fun v hv => UR C (T.hV_mem v hv))
    (fun v hv => C.right (Submodule.mul_mem_mul T.hu hv)) T.P_form
    (by rw [C.total,sup_top_eq]) a b ha hb hm

end Tail
end Kernel21.D0