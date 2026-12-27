import R21.D0DoubleD4
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.DoubleChart
variable {K J : Type*} [Field K] [Fintype J] (C : DoubleChart K J)

theorem inside_strip05 (hd : C.X ≠ C.Y) (hw : finrank K C.W = 2)
    (hr : finrank K C.R = 4) (hy : C.Y ≤ C.P) (hxy : C.x*C.y ∈ C.P) :
    (∃ i, C.x i = 0) ∧ C.Q.map (LinearMap.mulLeft K C.x) ≤ C.X ⊔ C.Y := by
  have he : C.Y = C.W := Submodule.eq_of_le_of_finrank_eq (le_inf hy C.YQ) (C.rY.trans hw.symm)
  have hx : C.x ∉ C.Y := by
    intro h
    apply hd
    apply Submodule.eq_of_le_of_finrank_eq _ (C.rX.trans C.rY.symm)
    intro u hu
    obtain ⟨a,b,rfl⟩ := axis_decompose C.unitX C.rX C.xX C.nx hu
    exact C.Y.add_mem (C.Y.smul_mem _ h) (C.Y.smul_mem _ C.unitY)
  have hny : C.y ∉ C.X := by
    intro h
    apply hd.symm
    apply Submodule.eq_of_le_of_finrank_eq _ (C.rY.trans C.rX.symm)
    intro u hu
    obtain ⟨a,b,rfl⟩ := axis_decompose C.unitY C.rY C.yY C.ny hu
    exact C.X.add_mem (C.X.smul_mem _ h) (C.X.smul_mem _ C.unitX)
  have hnq : C.x ∉ C.Q := fun h => hx (he.ge ⟨C.XP C.xX,h⟩)
  have hL : K ∙ C.x ⊔ C.Y = C.L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.X_sub C.xX))
        (le_inf hy C.Y_le)
    · rw [line_sum _ hx,C.rY,C.L_dim (Or.inl hr)]
  have hM : K ∙ C.x ⊔ C.M = C.R := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.X_le C.xX)) inf_le_right
    · have h3 : finrank K C.M = 3 := C.flip.L_dim (Or.inl hr)
      rw [line_sum _ (show C.x ∉ C.M from fun h => hnq h.1),h3,hr]
  obtain ⟨b,w,hw',h1⟩ := expand_one (hL.ge (show C.x*C.y ∈ C.L from
    ⟨hxy,C.xQ C.y (C.YQ C.yY)⟩))
  obtain ⟨c,a,h2⟩ := axis_decompose C.unitY C.rY C.yY C.ny hw'
  rw [h2] at h1
  have key (q) (hq : q ∈ C.Q) :
      ∃ r : K, ∃ v ∈ C.M, C.x*q = r • C.x + v ∧ v - c • q ∈ C.Y := by
    obtain ⟨r,v,hv,hv'⟩ := expand_one (hM.ge (C.xQ q hq))
    refine ⟨r,v,hv,hv',C.product_nz C.y _ (hy C.yY) hny (C.Q.sub_mem hv.1 (C.Q.smul_mem c hq)) ?_⟩
    have eq : C.y*(v-c • q) = b • (C.x*q) + a • q - r • (C.y*C.x) := by
      have hex : C.y*(C.x*q) = (C.x*C.y)*q := by ring
      conv_lhs at hex => rw [hv']
      conv_rhs at hex => rw [h1]
      simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul] at hex
      rw [mul_sub,mul_smul_comm]
      rw [show C.y*v = (b • (C.x*q) + (c • (C.y*q) + a • q)) - r • (C.y*C.x)
        from eq_sub_of_add_eq' hex]
      abel
    rw [eq]
    exact C.B.sub_mem (C.B.add_mem (C.B.smul_mem _ (C.RB (C.xQ q hq)))
      (C.B.smul_mem _ (C.Q_le hq))) (C.B.smul_mem _ (C.RB (C.yP C.x (C.XP C.xX))))
  obtain ⟨q,hq,hout⟩ := Set.not_subset.mp C.qOut
  obtain ⟨r,v,hv,hxv,hvy⟩ := key q hq
  have hc : c = 0 := by
    by_contra hn
    apply hout
    apply (C.R.smul_mem_iff hn).mp
    simpa using C.R.sub_mem hv.2 (C.Y_le hvy)
  have hmap : C.Q.map (LinearMap.mulLeft K C.x) ≤ C.X ⊔ C.Y := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨k,z,_,he,hz⟩ := key u hu
    rw [hc,zero_smul,sub_zero] at hz
    exact Submodule.mem_sup.mpr ⟨_,C.X.smul_mem k C.xX,z,hz,he.symm⟩
  rw [hc,zero_smul,zero_add] at h1
  have ha : a = 0 := by
    by_contra hn
    apply hout
    apply (C.R.smul_mem_iff hn).mp
    have hP : C.x*q ∈ C.P :=
      (show C.X ⊔ C.Y ≤ C.P from sup_le C.XP hy) (hmap ⟨q,hq,rfl⟩)
    have hR := C.yP _ hP
    rw [← mul_assoc,mul_comm C.y C.x,h1,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul] at hR
    simpa using C.R.sub_mem hR (C.R.smul_mem b (C.xQ q hq))
  rw [ha,zero_smul,add_zero] at h1
  refine ⟨?_,hmap⟩
  by_contra! hn
  apply C.ny
  refine Submodule.mem_span_singleton.mpr ⟨b,?_⟩
  funext i
  have hi : C.x i*C.y i = b*C.x i := congrFun h1 i
  change b * 1 = C.y i
  rw [mul_one]
  apply mul_right_cancel₀ (hn i)
  rw [mul_comm (C.y i),hi]

#print axioms inside_strip05
end Kernel21.D0.DoubleChart
