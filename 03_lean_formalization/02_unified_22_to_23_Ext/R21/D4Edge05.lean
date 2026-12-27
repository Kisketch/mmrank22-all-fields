import R21.D4Stable05

set_option autoImplicit false

open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.FinalSpace.Reads

variable {K J : Type*} [Field K] [Fintype J] {C : FinalSpace K J}
  {x y h t n : J → K} (F : Reads C x y h t n)

include F

theorem edge_impossible05 (hxy : x * y = 0) (hxh : x * h = h) : False := by
  have rankD : finrank K C.D = 4 := C.hd
  have rankV : finrank K C.V = 3 := C.rv
  have decompQ : K ∙ n ⊔ C.D = C.Q := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr F.hn) inf_le_right
    · rw [line_sum C.D F.nn, rankD, C.rq]
  have xnQ := F.stable_Q n F.hn
  rw [← decompQ] at xnQ
  obtain ⟨a, d, hd, xn_eq⟩ := expand_one xnQ
  have yn_read : F.L 0 (y * n) = 1 := (F.dual 0 0).trans (if_pos rfl)
  have yd_read : F.L 0 (y * d) = 0 := F.onY 0 d hd.1
  have yxn : y * (x * n) = 0 := by
    rw [← mul_assoc, mul_comm y x, hxy, zero_mul]
  have read_zero : F.L 0 (y * (x * n)) = 0 := by
    rw [yxn, map_zero]
  rw [xn_eq, mul_add, mul_smul_comm, map_add, map_smul, yn_read, yd_read] at read_zero
  have a_zero : a = 0 := by
    simpa only [smul_eq_mul, mul_one, add_zero] using read_zero
  have xnD : x * n ∈ C.D := by
    rw [xn_eq, a_zero, zero_smul, zero_add]
    exact hd
  have decompD : K ∙ h ⊔ C.V = C.D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr F.hh) C.vp
    · rw [line_sum C.V F.nh, rankV, rankD]
  rw [← decompD] at xnD
  obtain ⟨b, v, hv, xn_eq'⟩ := expand_one xnD
  have hvR : h * v ∈ C.R := by
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    rw [mul_add]
    apply C.R.add_mem
    · rw [mul_comm h u]
      exact C.left (Submodule.mul_mem_mul hu F.hh.2)
    · exact C.right (Submodule.mul_mem_mul F.hh.1 hw)
  have hh_read : F.L 2 (h * h) = 0 := (F.dual 2 1).trans (if_neg (by decide))
  have hn_read : F.L 2 (h * n) = 1 := (F.dual 2 2).trans (if_pos rfl)
  have hn_eq : h * n = h * (x * n) := by
    rw [← mul_assoc, mul_comm h x, hxh]
  rw [hn_eq, xn_eq', mul_add, mul_smul_comm, map_add, map_smul,
    hh_read, F.zero 2 _ hvR, smul_zero, zero_add] at hn_read
  exact zero_ne_one hn_read

#print axioms edge_impossible05
end Kernel21.D0.FinalSpace.Reads
