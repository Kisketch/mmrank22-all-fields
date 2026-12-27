import R21.D0XDim

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

namespace DoubleChart

variable (C : DoubleChart K J)

def F := C.Q.map (LinearMap.mulLeft K C.x)
def G := C.P.map (LinearMap.mulLeft K C.y)

theorem Fx : C.x ∈ C.F := ⟨1,C.YQ C.unitY,mul_one _⟩
theorem Gy : C.y ∈ C.G := C.flip.Fx
theorem F_le : C.F ≤ C.R := by rintro _ ⟨a,ha,rfl⟩;exact C.xQ a ha
theorem G_le : C.G ≤ C.R := C.flip.F_le

theorem F_budget (h : C.P * C.Q = ⊤) : finrank K C.F + 3 ≤ finrank K (C.P * C.F :
    Submodule K (J → K)) := by
  classical
  let s := {i | C.x i ≠ 0}
  have hl : C.F ≤ coordinateSection K C.R s := by
    rintro _ ⟨a,ha,rfl⟩
    exact mem_coordinateSection.mpr ⟨C.xQ _ ha,fun i hi =>
      mul_eq_zero_of_left (Classical.byContradiction hi) (a i)⟩
  have hs := (Nat.add_le_add_right (Submodule.finrank_mono hl) 3).trans
    (C.costX s (fun _ h => h)).1
  have hr : (⊤ : Submodule K (J → K)).map (LinearMap.mulLeft K C.x) ≤ C.P * C.F := by
    rw [Submodule.map_le_iff_le_comap,← h]
    apply Submodule.mul_le.mpr
    intro a ha b hb
    change C.x*(a*b) ∈ C.P * C.F
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul ha ⟨b,hb,rfl⟩
  have h' := Submodule.finrank_mono hr
  rw [full_times] at h'
  exact hs.trans h'

theorem F_two : 2 ≤ finrank K C.F := by
  classical
  have hn := C.x_nonlinear
  have hx : K ∙ C.x ≤ C.F := (Submodule.span_singleton_le_iff_mem _ _).mpr C.Fx
  have h := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hx (fun he => hn he.ge))
  rw [finrank_span_singleton (Mixed.x0 C)] at h
  exact h

end DoubleChart

namespace Mixed
variable {C : DoubleChart K J} (T : Mixed C)

theorem F_cut (T : Mixed C) (hxy : C.x*C.y ∉ K ∙ C.x) :
    C.F = K ∙ (C.x*C.y) ⊔ K ∙ C.x := by
  classical
  obtain ⟨k,w,hw,he⟩ := expand_one (T.xh_cut hxy)
  obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp hw
  let v := k • C.y + l • (1 : J → K)
  have hv : v ∈ C.Y := C.Y.add_mem (C.Y.smul_mem _ C.yY) (C.Y.smul_mem _ C.unitY)
  have hz : (T.h - v)*C.x = 0 := by
    unfold v
    rw [sub_mul,he,← hl,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,mul_comm C.y,sub_self]
  have ht : finrank K C.F ≤ 2 := by
    apply bound_two C.R T.rR T.h T.hR T.hc C.oneR C.F C.F_le
    intro a b h
    obtain ⟨q,hq,hq'⟩ := h
    change C.x*q = _ at hq'
    have h0 : (T.h - v)*(a • T.h + b • (1 : J → K)) = 0 := by
      rw [← hq',← mul_assoc,hz,zero_mul]
    have hb : a • (T.h*T.h) ∈ C.R := by
      have hid : a • (T.h*T.h) = a • (T.h*v) - b • (T.h-v) := by
        rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one,sub_mul,mul_comm v,smul_sub] at h0
        have hi := eq_neg_of_add_eq_zero_left h0
        rw [sub_eq_iff_eq_add] at hi
        rw [hi,add_comm]; exact (sub_eq_add_neg _ _).symm
      rw [hid]
      have hv' : T.h*v ∈ C.R := C.YC (Submodule.mul_mem_mul ⟨T.hW.1,T.hR⟩ hv)
      exact C.R.sub_mem (C.R.smul_mem _ hv') (C.R.smul_mem _ (C.R.sub_mem T.hR (C.Y_le hv)))
    have ha : a = 0 := by
      by_contra h'
      exact T.h2 (C.RB ((C.R.smul_mem_iff h').mp hb))
    rw [ha,zero_smul,zero_add,mul_smul_comm,mul_one] at h0
    refine ⟨ha, (smul_eq_zero.mp h0).resolve_right ?_⟩
    intro h'
    exact T.hy ((sub_eq_zero.mp h').symm ▸ hv)
  exact two_fill (x0 C) hxy C.F ht C.Fx ⟨C.y,C.YQ C.yY,rfl⟩

end Mixed
end Kernel21.D0