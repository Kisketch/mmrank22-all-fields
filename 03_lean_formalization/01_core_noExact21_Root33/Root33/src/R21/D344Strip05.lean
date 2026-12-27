import R21.D344Inside05
import R21.D344Rank05
import R21.D344Witness05
set_option autoImplicit false
open Module
namespace Kernel21.D0.DoubleChart

theorem strip_end {K J : Type*} [Field K] [Fintype J] (C : DoubleChart K J)
    (hd : C.X ≠ C.Y) (hw : finrank K C.W = 2)
    (hr : finrank K C.R = 4) (_h : C.P * C.Q = ⊤)
    (hy : C.Y ≤ C.P) (hxy : C.x*C.y ∈ C.P) (_hy2 : C.y*C.y ∈ C.P) : False := by
  obtain ⟨hz,hle⟩ := C.inside_strip05 hd hw hr hy hxy
  obtain ⟨w,hw,hn,hsmall⟩ := C.small_witness05 hd hy hz hle
  have hlarge := C.witness_rank05 hy w hw hn
  omega

#print axioms strip_end
end Kernel21.D0.DoubleChart
