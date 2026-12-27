import R21.D333Algebra2
import R21.D0RawThree
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

def TwelveCore (e : p.Frame) (x y : Vec K) : Prop :=
  let P := p.left12 e x
  let Q := p.right12 e y
  let R := p.relations12 x y
  let M := (p.projection e x y).range
  let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
  let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
  Fintype.card (↥(p.darkᶜ)) = 12 ∧
  p.seesX x ∧ p.sees y ∧ finrank K (p.image p.dark) = 3 ∧
  finrank K M = 3 ∧
  Submodule.span K {z | ∃ a ∈ M, ∃ b ∈ M, alternateMap a b = z} = p.image p.dark ∧
  finrank K R = 6 ∧ finrank K P = 5 ∧ finrank K Q = 5 ∧ P ⊔ Q ≤ R ∧
  ((finrank K (P ⊓ Q : Submodule K (↥(p.darkᶜ) → K)) = 4 ∧ finrank K (p.projection e x y).ker = 1) ∨
   (finrank K (P ⊓ Q : Submodule K (↥(p.darkᶜ) → K)) = 5 ∧ finrank K (p.projection e x y).ker = 2)) ∧
  R ⊔ P * Q = ⊤ ∧
  (1 : ↥(p.darkᶜ) → K) ∈ X ∧ (1 : ↥(p.darkᶜ) → K) ∈ Y ∧
  X ≤ P ∧ Y ≤ Q ∧
  (∀ a ∈ X, ∀ b ∈ Q, a*b ∈ R) ∧
  (∀ b ∈ Y, ∀ a ∈ P, a*b ∈ R) ∧
  (∀ w ∈ p.spaceE e, ∀ z ∈ p.spaceG e,
    p.normalizeWord (p.readU p.q x) w * p.normalizeWord (p.readV p.r y) z ∈ R ↔
      vecMulVec (p.parameterV e z) (p.parameter e w) ∈ p.image p.dark)

theorem core_of_three (e : p.Frame) (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) : p.TwelveCore e x y := by
  have hd : p.dark.ncard = 3 := by rw [← p.count_dark,p.actual_three len]
  have allY : EveryY K I := actual_every_Y len
  obtain ⟨hR,hP,hQ,hs,hdim⟩ := p.normalized_dimensions e len allY x y hx hy hd hX hY
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := p.pure12 e x y hx hy hd hX hY
  refine ⟨p.twelve_active len hd,hx,hy,p.dark_rank_three e len allY x y hx hy hd hX hY,
    p.projected_exact e len allY x y hx hy (Or.inr hd),
    p.full_alternating_space e len allY x y hx hy hd hX hY,
    hR,hP,hQ,hs,?_,p.generate12 e x y hx hy hd hX hY,h1,h2,h3,h4,h5,h6,
    fun w hw z hz => p.normalized_outer e x y hx hy hd hX hY w z hw hz⟩
  rw [hdim]
  exact p.delta_three_dimensions e len allY x y hx hy hd

theorem actual_twelve_core (len : Fintype.card I = 21)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    let q := p.extend (algebraMap K (RatFunc K))
    ∃ (e : q.Frame) (x y : Vec (RatFunc K)), q.TwelveCore e x y := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let q := p.extend (algebraMap K (RatFunc K))
  obtain ⟨e⟩ := q.frame_exists
  obtain ⟨x,hx⟩ := q.seesX_exists
  obtain ⟨y,hy⟩ := q.sees_exists
  refine ⟨e,x,y,q.core_of_three e len x y hx hy ?_ ?_⟩
  · unfold q; rw [p.lift_X,hX]
  · unfold q; rw [p.lift_Y,hY]

#print axioms core_of_three
#print axioms actual_twelve_core
end Kernel21.D0.Pair
