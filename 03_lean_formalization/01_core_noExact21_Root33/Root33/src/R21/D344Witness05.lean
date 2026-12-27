import R21.D0DoubleD4

set_option autoImplicit false
open Module

namespace Kernel21.D0.DoubleChart

variable {K J : Type*} [Field K] [Fintype J]

theorem witness_rank05 (C : DoubleChart K J) (hY : C.Y ≤ C.P)
    (w : J → K) (hw : w ∈ C.Y) (hn : w ∉ C.X) :
    3 ≤ finrank K (C.Q.map (LinearMap.mulLeft K w)) := by
  classical
  let f := LinearMap.mulLeft K w
  have kernel_le : C.Q ⊓ f.ker ≤ C.Y := by
    intro v hv
    have hz : w * v = 0 := LinearMap.mem_ker.mp hv.2
    apply C.product_nz w v (hY hw) hn hv.1
    rw [hz]
    exact C.B.zero_mem
  have kernel_lt : C.Q ⊓ f.ker < C.Y := by
    refine lt_of_le_of_ne kernel_le ?_
    intro heq
    have hone : (1 : J → K) ∈ C.Q ⊓ f.ker := heq.symm ▸ C.unitY
    have hz : w * 1 = 0 := LinearMap.mem_ker.mp hone.2
    have hwzero : w = 0 := by simpa using hz
    exact hn (hwzero.symm ▸ C.X.zero_mem)
  have hsmall := Submodule.finrank_lt_finrank_of_lt kernel_lt
  rw [C.rY] at hsmall
  have hdim := (f.domRestrict C.Q).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq C.Q, Submodule.map_comap_subtype, C.rQ] at hdim
  change 3 ≤ finrank K (C.Q.map f)
  omega

#print axioms Kernel21.D0.DoubleChart.witness_rank05

end Kernel21.D0.DoubleChart
