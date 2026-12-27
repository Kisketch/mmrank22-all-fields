import R21.D0TwoLeft05b
import R21.D4Reduce05
import R21.D4SharedAxes05
import R21.RawBA
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem final_equal_structure05 (len : Fintype.card I = 21)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    let q := p.extend (algebraMap K (RatFunc K))
    ∃ (e : q.Frame) (x y : Vec (RatFunc K)),
      let M := (q.projection e x y).range
      let X := (q.readULin q.q).range.map (q.normalizeWord (q.readU q.q x))
      let Y := (q.readVLin q.r).range.map (q.normalizeWord (q.readV q.r y))
      let D := q.left12 e x ⊓ q.right12 e y
      q.TwelveCore e x y ∧ finrank (RatFunc K) (q.matching e x y) = 4 ∧
      finrank (RatFunc K) (M.map (LinearMap.fst (RatFunc K) (Vec (RatFunc K)) (Vec (RatFunc K)))) = 2 ∧
      finrank (RatFunc K) (M.map (LinearMap.snd (RatFunc K) (Vec (RatFunc K)) (Vec (RatFunc K)))) = 2 ∧
      X ≤ D ∧ Y ≤ D := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let q := p.extend (algebraMap K (RatFunc K))
  obtain ⟨e,x,y,ht,hm,_⟩ := p.actual_matching_four len hX hY
  have hx : q.ZX.ncard = 3 := by unfold q;rw [p.lift_X,hX]
  have hy : q.ZY.ncard = 3 := by unfold q;rw [p.lift_Y,hY]
  obtain ⟨h1,h2⟩ := q.two_projections05 e len x y ht.2.1 ht.2.2.1 hx hy
  exact ⟨e,x,y,ht,hm,h1,h2,q.shared_axes05 e len x y ht.2.1 ht.2.2.1 hx hy h1 h2⟩

#print axioms final_equal_structure05
#print axioms D4R21.raw_disjoint_remaining2

end Kernel21.D0.Pair
