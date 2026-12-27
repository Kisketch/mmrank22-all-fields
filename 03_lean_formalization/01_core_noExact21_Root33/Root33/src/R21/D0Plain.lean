import R21.D0SharedKernel

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem axis_line (U V : Submodule K (J → K)) (hu : finrank K U = 2)
    (h1 : (1 : J → K) ∈ U) (h2 : (1 : J → K) ∈ V) (hn : ¬ U ≤ V)
    (z : J → K) (hz : z ∈ U) (hv : z ∈ V) : z ∈ K ∙ (1 : J → K) := by
  by_contra h
  apply hn
  intro u hu'
  obtain ⟨a,b,rfl⟩ := axis_decompose h1 hu hz h hu'
  exact V.add_mem (V.smul_mem _ hv) (V.smul_mem _ h2)

theorem outside_line (U : Submodule K (J → K)) (hu : finrank K U = 3) :
    ∃ h ∈ U, h ∉ K ∙ (1 : J → K) := by
  apply IsConcreteLE.not_le_iff_exists.mp
  intro h
  have hl := Submodule.finrank_mono h
  rw [hu] at hl
  by_cases h0 : (1 : J → K) = 0
  · rw [h0,Submodule.span_zero_singleton,finrank_bot] at hl
    omega
  · rw [finrank_span_singleton h0] at hl
    omega

namespace SingleChart
variable (C : SingleChart K J)

def W := C.P ⊓ C.Q
def V := C.X ⊔ C.Y
def U := C.P ⊔ C.Y

theorem oneW : (1 : J → K) ∈ C.W := ⟨C.hXP C.hX,C.hYQ C.hY⟩

theorem oneV : (1 : J → K) ∈ C.V := Submodule.mem_sup_left C.hX
theorem dimV : finrank K C.V = 3 := by
  obtain ⟨x,hx,hx',_⟩ := C.axes
  unfold V
  rw [← C.dim_plane x hx hx', line_sum _ hx', C.rY]

theorem inX (z : J → K) (hz : z ∈ C.V) (hp : z ∈ C.P) : z ∈ C.X := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  have hvP := (C.P.add_mem_iff_right (C.hXP hu)).mp hp
  have hv1 := axis_line C.Y C.P C.rY C.hY (C.hXP C.hX) C.no_Y_in_P v hv hvP
  exact C.X.add_mem hu ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hX hv1)

theorem inY (hn : ¬ C.X ≤ C.Q) (z : J → K) (hz : z ∈ C.V) (hq : z ∈ C.Q) : z ∈ C.Y := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  have huQ := (C.Q.add_mem_iff_left (C.hYQ hv)).mp hq
  have hu1 := axis_line C.X C.Q C.rX C.hX (C.hYQ C.hY) hn u hu huQ
  exact C.Y.add_mem ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hY hu1) hv

theorem WV (hn : ¬ C.X ≤ C.Q) {u : J → K} (hw : u ∈ C.W) (hv : u ∈ C.V) :
    u ∈ K ∙ (1 : J → K) :=
  axis_line C.X C.Q C.rX C.hX (C.hYQ C.hY) hn u (C.inX u hv hw.1) hw.2

theorem sum_XW (hn : ¬ C.X ≤ C.Q) : C.P = C.X ⊔ C.W := by
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  have hn' : x ∉ C.W := fun h => hx' h.2
  have hl : K ∙ x ⊔ C.W ≤ C.P :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.hXP hx)) inf_le_left
  have he := Submodule.eq_of_le_of_finrank_eq hl (by
    rw [line_sum _ hn', show finrank K C.W = 3 from C.inter,C.rP])
  exact le_antisymm (he.ge.trans (sup_le_sup ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    le_rfl)) (sup_le C.hXP inf_le_left)

theorem sum_XQ (hn : ¬ C.X ≤ C.Q) : C.R = C.X ⊔ C.Q := by
  rw [← C.sum,C.sum_XW hn,sup_assoc,sup_eq_right.mpr (show C.W ≤ C.Q from inf_le_right)]

theorem sum_VW (hn : ¬ C.X ≤ C.Q) : C.U = C.V ⊔ C.W := by
  unfold U V
  rw [C.sum_XW hn,sup_right_comm]

theorem W_basis (hn : ¬ C.X ≤ C.Q) (h : J → K) (hh : h ∈ C.W)
    (hh' : h ∉ K ∙ (1 : J → K)) :
    ∃ k ∈ C.W, k ∉ K ∙ (1 : J → K) ∧ K ∙ k ⊔ (K ∙ h ⊔ C.X) = C.P ∧
      K ∙ k ⊔ (K ∙ h ⊔ K ∙ (1 : J → K)) = C.W := by
  classical
  let H := K ∙ h ⊔ K ∙ (1 : J → K)
  have h0 : (1 : J → K) ≠ 0 := by
    intro hz
    have he : h = 0 := by calc
      h = h * 1 := (mul_one _).symm
      _ = 0 := by rw [hz,mul_zero]
    exact hh' (he.symm ▸ Submodule.zero_mem _)
  have hsub : H ≤ C.W := by
    unfold H
    rw [sup_le_iff,Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem]
    exact ⟨hh,C.oneW⟩
  have hr : finrank K H = 2 := by unfold H; rw [line_sum _ hh',finrank_span_singleton h0]
  have hw : finrank K C.W = 3 := C.inter
  obtain ⟨k,hk,hk'⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne hsub (fun he => by rw [he] at hr; omega))
  have he : K ∙ k ⊔ H = C.W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hk) hsub
    · rw [line_sum _ hk', hr, hw]
  refine ⟨k,hk,fun h => hk' (Submodule.mem_sup_right h),?_,he⟩
  rw [C.sum_XW hn, ← he]
  unfold H
  rw [sup_comm C.X, sup_assoc, sup_assoc, sup_eq_right.mpr
    ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hX)]

theorem W_kernel (h k : J → K) (hh : h ∈ C.W) (hk : k ∈ C.W)
    (hk' : k ∉ K ∙ (1 : J → K)) (he : K ∙ k ⊔ (K ∙ h ⊔ C.X) = C.P)
    (a b : J → K) (ha : a ∈ C.Q) (hb : b ∈ C.Q) (hm : h*a + k*b ∈ C.R) :
    ∃ c : K, a - c • k ∈ C.Y ∧ b + c • h ∈ C.Y := by
  have hy : k ∉ C.Y := fun h' => hk' (axis_line C.Y C.P C.rY C.hY
    (C.hXP C.hX) C.no_Y_in_P k h' hk.1)
  exact two_shared C.P C.Q C.R C.X C.Y h k C.card C.rQ C.rR C.rY C.hYQ C.left
    hh.2 hk.2 hy (fun u hu => C.right (Submodule.mul_mem_mul hh.1 hu))
    (fun u hu => C.right (Submodule.mul_mem_mul hk.1 hu)) he.symm (by rw [C.total,sup_top_eq])
    a b ha hb hm

end SingleChart
end Kernel21.D0