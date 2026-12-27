import R21.D333Quotient2
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem generate12 (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    p.relations12 x y ⊔ p.left12 e x * p.right12 e y = ⊤ := by
  let U := p.relations12 x y ⊔ p.left12 e x * p.right12 e y
  let b := p.readU p.q x * p.readV p.r y
  let N := p.normalizeWord b
  have hn : ∀ i ∈ p.darkᶜ, b i ≠ 0 := by
    intro i hi
    obtain ⟨h1,h2⟩ := p.sees_active x y hx hy hd hX hY i hi
    exact mul_ne_zero h1 h2
  have hall : U.comap N = ⊤ := by
    apply p.generate e
    · intro w hw
      exact Submodule.mem_sup_left ⟨w,hw,rfl⟩
    · intro u v
      change p.normalizeWord (p.readU p.q x * p.readV p.r y)
        (p.readU e.t u * p.readV e.τ v) ∈ U
      rw [← p.normalize_product]
      apply Submodule.mem_sup_right
      exact Submodule.mul_mem_mul
        ⟨_,Submodule.mem_sup_right ⟨u,rfl⟩,rfl⟩
        ⟨_,Submodule.mem_sup_right ⟨v,rfl⟩,rfl⟩
  apply top_unique
  intro z _
  let w := fun i : p.J => if hi : i ∈ p.darkᶜ then z ⟨i,hi⟩ * b i else 0
  have hN : N w = z := by
    funext i
    change w i.val / b i.val = z i
    unfold w
    rw [dif_pos i.property,mul_div_cancel_right₀ _ (hn i.val i.property)]
  have hw : w ∈ U.comap N := by rw [hall]; exact Submodule.mem_top
  exact hN ▸ (show N w ∈ U from hw)

theorem pure12 (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
    let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
    (1 : ↥(p.darkᶜ) → K) ∈ X ∧ (1 : ↥(p.darkᶜ) → K) ∈ Y ∧
    X ≤ p.left12 e x ∧ Y ≤ p.right12 e y ∧
    (∀ a ∈ X, ∀ b ∈ p.right12 e y, a*b ∈ p.relations12 x y) ∧
    (∀ b ∈ Y, ∀ a ∈ p.left12 e x, a*b ∈ p.relations12 x y) := by
  have hh := p.sees_active x y hx hy hd hX hY
  refine ⟨⟨p.readU p.q x,⟨x,rfl⟩,?_⟩,⟨p.readV p.r y,⟨y,rfl⟩,?_⟩,
    Submodule.map_mono le_sup_left,Submodule.map_mono le_sup_left,?_,?_⟩
  · funext i; exact div_self (hh i.val i.property).1
  · funext i; exact div_self (hh i.val i.property).2
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [p.normalize_product]
    exact ⟨_,p.vanish_product_G e u hw,rfl⟩
  · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [p.normalize_product]
    exact ⟨_,p.vanish_product e v hw,rfl⟩

theorem normalized_outer (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (w z : p.J → K) (hw : w ∈ p.spaceE e) (hz : z ∈ p.spaceG e) :
    p.normalizeWord (p.readU p.q x) w * p.normalizeWord (p.readV p.r y) z ∈ p.relations12 x y ↔
      vecMulVec (p.parameterV e z) (p.parameter e w) ∈ p.image p.dark := by
  rw [p.normalize_product,p.quotient_test x y hx hy hd hX hY,p.combine e hw hz]

#print axioms generate12
#print axioms pure12
#print axioms normalized_outer
end Kernel21.D0.Pair
