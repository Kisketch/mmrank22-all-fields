import R21.D333Five
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem remaining_four (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    finrank K (p.matching e x y) = 4 ∧
    finrank K (p.projection e x y).ker = 1 ∧
    (p.difference e x y).range = p.synth.ker ∧
    p.left12 e x ⊔ p.right12 e y = p.relations12 x y ∧
    finrank K (p.left12 e x ⊓ p.right12 e y : Submodule K (↥(p.darkᶜ) → K)) = 4 := by
  have hd : p.dark.ncard = 3 := by rw [← p.count_dark,p.actual_three len]
  have allY : EveryY K I := actual_every_Y len
  rcases p.delta_three_dimensions e len allY x y hx hy hd with ⟨hm,hk⟩|⟨hm,_⟩
  · obtain ⟨hr,hp,hq,hsub,hint⟩ := p.normalized_dimensions e len allY x y hx hy hd hX hY
    have hi := hint.trans hm
    refine ⟨hm,hk,(p.match_rank e len x y).2 hm,?_,hi⟩
    apply Submodule.eq_of_le_of_finrank_eq hsub
    have h := Submodule.finrank_sup_add_finrank_inf_eq (p.left12 e x) (p.right12 e y)
    rw [hi,hp,hq] at h
    omega
  · exact False.elim (p.five_impossible e len allY x y hx hy hd hX hY hm)

theorem actual_matching_four (len : Fintype.card I = 21)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    let r := p.extend (algebraMap K (RatFunc K))
    ∃ (f : r.Frame) (x y : Vec (RatFunc K)),
      r.TwelveCore f x y ∧ finrank (RatFunc K) (r.matching f x y) = 4 ∧
      finrank (RatFunc K) (r.projection f x y).ker = 1 ∧
      (r.difference f x y).range = r.synth.ker ∧
      r.left12 f x ⊔ r.right12 f y = r.relations12 x y := by
  let r := p.extend (algebraMap K (RatFunc K))
  obtain ⟨f,x,y,h⟩ := p.actual_twelve_core len hX hY
  obtain ⟨h1,h2,h3,h4,_⟩ := r.remaining_four f len x y h.2.1 h.2.2.1
    (by unfold r; rw [p.lift_X,hX]) (by unfold r; rw [p.lift_Y,hY])
  exact ⟨f,x,y,h,h1,h2,h3,h4⟩

#print axioms remaining_four
#print axioms actual_matching_four
end Kernel21.D0.Pair
