import R21.D0MixedKill

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.DoubleChart
variable {K J : Type*} [Field K] [Fintype J] (C : DoubleChart K J)

theorem either_axis (C : DoubleChart K J) (hr : finrank K C.R = 4) :
    C.X ≤ C.Q ∨ C.Y ≤ C.P := by
  classical
  by_contra! h
  obtain ⟨hx,hy⟩ := h
  have hd : C.X ≠ C.Y := fun he => hx (he.le.trans C.YQ)
  have hl : C.W < C.L := by
    apply lt_of_le_of_ne (le_inf inf_le_left C.W_le)
    exact fun he => hx (C.X_sub.trans (he.ge.trans inf_le_right))
  have hm := Submodule.finrank_lt_finrank_of_lt hl
  rw [C.L_dim (Or.inl hr)] at hm
  have hh := Submodule.finrank_sup_add_finrank_inf_eq C.P C.Q
  have hu := Submodule.finrank_mono C.upper
  rw [C.rB] at hu
  rw [C.rP,C.rQ] at hh
  change _ + finrank K C.W = _ at hh
  have hw : finrank K C.W = 2 := by omega
  have hs : C.P ⊔ C.Q = C.B := Submodule.eq_of_le_of_finrank_eq C.upper (by rw [C.rB];omega)
  have hf : C.P*C.Q = ⊤ := by
    have he : C.B ≤ C.P*C.Q := by
      rw [← hs]
      apply sup_le
      · intro a ha
        simpa only [mul_one] using Submodule.mul_mem_mul ha (C.YQ C.unitY)
      · intro b hb
        simpa only [one_mul] using Submodule.mul_mem_mul (C.XP C.unitX) hb
    have ht := C.total
    rwa [sup_eq_right.mpr he] at ht
  have hn : ¬ C.W ≤ K ∙ (1 : J → K) := by
    intro h
    have hi := Submodule.finrank_mono h
    rw [hw] at hi
    by_cases hz : (1 : J → K) = 0
    · rw [hz,Submodule.span_zero_singleton,finrank_bot] at hi
      omega
    · rw [finrank_span_singleton hz] at hi
      omega
  obtain ⟨z,hz,hz'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  obtain ⟨t,ht,ht'⟩ := IsConcreteLE.not_le_iff_exists.mp C.pOut
  obtain ⟨n,hN,hN'⟩ := IsConcreteLE.not_le_iff_exists.mp C.qOut
  have hx' : z ∉ C.X := fun h => hz' (axis_line C.X C.Q C.rX C.unitX (C.YQ C.unitY) hx z h hz.2)
  have hy' : z ∉ C.Y := fun h => hz' (axis_line C.Y C.P C.rY C.unitY (C.XP C.unitX) hy z h hz.1)
  let T : Mixed C := ⟨z,t,n,hz,hx',hy',ht,ht',hN,hN',hr,hw,hd⟩
  exact T.impossible hf

end Kernel21.D0.DoubleChart