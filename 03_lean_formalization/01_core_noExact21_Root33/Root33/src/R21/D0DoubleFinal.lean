import R21.D0Flexible
import R21.D344Strip05

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K J : Type*} [Field K] [Fintype J]

namespace DoubleChart
variable (C : DoubleChart K J)

theorem vary_strip [Infinite K] (hd : C.X ≠ C.Y) (hw : finrank K C.W = 2)
    (hr : finrank K C.R = 4) (ht : C.P * C.Q = ⊤)
    (ha : Flexible C.X C.Y C.P C.Q) (hb : Flexible C.Y C.X C.Q C.P)
    (hy : C.Y ≤ C.P) : False := by
  have hle : C.Y ≤ C.W := le_inf hy C.YQ
  have heq := Submodule.eq_of_le_of_finrank_eq hle (C.rY.trans hw.symm)
  have hx : C.x ∉ C.Q := by
    intro h
    have hx' : C.x ∈ C.Y := heq.ge ⟨C.XP C.xX,h⟩
    have hxy : C.X ≤ C.Y := by
      intro u hu
      obtain ⟨a,b,rfl⟩ := axis_decompose C.unitX C.rX C.xX C.nx hu
      exact C.Y.add_mem (C.Y.smul_mem _ hx') (C.Y.smul_mem _ C.unitY)
    exact hd (Submodule.eq_of_le_of_finrank_eq hxy (C.rX.trans C.rY.symm))
  obtain ⟨hxy,hy2⟩ := vary_axis _ _ _ _ ha hb hy C.x C.xX hx C.y C.yY
  exact C.strip_end hd hw hr ht hy hxy hy2

theorem double_end [Infinite K] (hd : C.X ≠ C.Y) (hw : finrank K C.W = 2)
    (hr : finrank K C.R = 4) (ht : C.P * C.Q = ⊤)
    (ha : Flexible C.X C.Y C.P C.Q) (hb : Flexible C.Y C.X C.Q C.P) : False := by
  rcases C.either_axis hr with h|h
  · exact C.flip.vary_strip (Ne.symm hd) (by rw [C.dual_W]; exact hw) hr
      (by change C.Q*C.P = ⊤;rw [mul_comm,ht]) hb ha h
  · exact C.vary_strip hd hw hr ht ha hb h

end DoubleChart
namespace Pair
variable {I : Type*} [Fintype I] {d : Alg K I} (p : Pair d)

theorem double_impossible [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4) :
    False := by
  classical
  obtain ⟨e⟩ := p.frame_exists
  obtain ⟨y,hy⟩ := p.sees_exists
  obtain ⟨x,hx,_,C,hP,hQ,hA,hB,_,_,hne,hw,hr,ht⟩ :=
    p.double_frontier e len allY cap hd hX hY y hy
  apply C.double_end hne hw hr ht
  · rw [hA,hB,hP,hQ]
    exact p.flexible_X e len allY cap hd hX hY x y hx hy
  · rw [hA,hB,hP,hQ]
    exact p.flexible_Y e len allY cap hd hX hY x y hx hy

theorem double_transfer (len : Fintype.card I = 21)
    (cap : ∀ g : Alg (RatFunc K) I, WPlanes g) (allY : EveryY (RatFunc K) I)
    (hd : (p.ZX ∩ p.ZY).ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4) :
    False := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let r := p.extend (algebraMap K (RatFunc K))
  apply r.double_impossible len allY (cap _)
  · rw [← r.count_dark]
    unfold r
    rw [p.lift_X,p.lift_Y,hd]
  · unfold r
    rw [p.lift_X,hX]
  · unfold r
    rw [p.lift_Y,hY]

end Pair
end Kernel21.D0

#print axioms Kernel21.D0.Pair.double_transfer
