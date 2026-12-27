import R21.D333Active
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

noncomputable def relations12 (x y : Vec K) :=
  p.synth.ker.map (p.normalizeWord (p.readU p.q x * p.readV p.r y))
noncomputable def left12 (x : Vec K) := (p.spaceE e).map (p.normalizeWord (p.readU p.q x))
noncomputable def right12 (y : Vec K) := (p.spaceG e).map (p.normalizeWord (p.readV p.r y))

theorem quotient_test (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (w : p.J → K) :
    p.normalizeWord (p.readU p.q x * p.readV p.r y) w ∈ p.relations12 x y ↔
    p.synth w ∈ p.image p.dark := by
  have hh := p.sees_active x y hx hy hd hX hY
  have hb : ∀ i ∈ p.darkᶜ, (p.readU p.q x * p.readV p.r y) i ≠ 0 :=
    fun i hi => mul_ne_zero (hh i hi).1 (hh i hi).2
  rw [p.synth_mem_dark_iff_projected]
  constructor
  · rintro ⟨u,hu,he⟩; exact ⟨u,hu,(p.normalize_eq _ hb u w).mp he⟩
  · rintro ⟨u,hu,he⟩; exact ⟨u,hu,(p.normalize_eq _ hb u w).mpr he⟩

theorem normalized_projection (b : p.J → K) (hb : ∀ i ∈ p.darkᶜ, b i ≠ 0)
    (hd : p.dark.ncard = 3) (hr : finrank K (p.image p.dark) = 3) :
    Function.Injective ((p.normalizeWord b).domRestrict p.synth.ker) := by
  intro u v h
  exact Subtype.ext (p.projected_dark_inj hd hr u.property v.property
    ((p.normalize_eq b hb u.val v.val).mp h))

theorem normalized_dimensions (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    finrank K (p.relations12 x y) = 6 ∧
    finrank K (p.left12 e x) = 5 ∧ finrank K (p.right12 e y) = 5 ∧
    p.left12 e x ⊔ p.right12 e y ≤ p.relations12 x y ∧
    finrank K (p.left12 e x ⊓ p.right12 e y : Submodule K (↥(p.darkᶜ) → K)) =
      finrank K (p.matching e x y) := by
  have hh := p.sees_active x y hx hy hd hX hY
  let b := p.readU p.q x * p.readV p.r y
  let f := p.normalizeWord b
  have hin := p.normalized_projection b (fun i hi => mul_ne_zero (hh i hi).1 (hh i hi).2)
    hd (p.dark_rank_three e len allY x y hx hy hd hX hY)
  have hdims (A : Submodule K (p.J → K)) (ha : A ≤ p.synth.ker) :
      finrank K (A.map f) = finrank K A := by
    rw [← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    intro u v h
    have eq : (⟨u.val,ha u.property⟩ : p.synth.ker) = ⟨v.val,ha v.property⟩ := hin h
    exact Subtype.ext (congrArg (fun t : p.synth.ker => t.val) eq)
  have hL : (p.subE e y).map f = p.left12 e x := by
    unfold subE left12
    rw [← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro w
    change p.normalizeWord (p.readU p.q x * p.readV p.r y) (w * p.readV p.r y) = _
    rw [← p.normalize_product]
    have h : p.normalizeWord (p.readV p.r y) (p.readV p.r y) = 1 := by
      funext i; exact div_self (hh i.val i.property).2
    rw [h,mul_one]
  have hR : (p.subG e x).map f = p.right12 e y := by
    unfold subG right12
    rw [← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro w
    change p.normalizeWord (p.readU p.q x * p.readV p.r y) (p.readU p.q x * w) = _
    rw [← p.normalize_product]
    have h : p.normalizeWord (p.readU p.q x) (p.readU p.q x) = 1 := by
      funext i; exact div_self (hh i.val i.property).1
    rw [h,one_mul]
  obtain ⟨hl,hr,hle,hi,_⟩ := p.subspace_dimensions e len allY x y hx hy hd hX hY
  rw [← hL,← hR]
  have h1 := hdims _ ((le_sup_left : p.subE e y ≤ p.subE e y ⊔ p.subG e x).trans hle)
  have h2 := hdims _ ((le_sup_right : p.subG e x ≤ p.subE e y ⊔ p.subG e x).trans hle)
  refine ⟨(hdims _ le_rfl).trans (p.rank_kernel len),h1.trans hl,h2.trans hr,?_,?_⟩
  · rw [← Submodule.map_sup]
    exact Submodule.map_mono hle
  · have h := Submodule.finrank_sup_add_finrank_inf_eq ((p.subE e y).map f) ((p.subG e x).map f)
    rw [← Submodule.map_sup,hdims _ hle,h1,h2] at h
    have := Submodule.finrank_sup_add_finrank_inf_eq (p.subE e y) (p.subG e x)
    omega

#print axioms quotient_test
#print axioms normalized_dimensions
end Kernel21.D0.Pair
