import R21.D0Graph

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def sees (v : Vec K) : Prop := ∀ i ∈ p.activeY, p.readV p.r v i ≠ 0

def faithful : Prop := ∀ w ∈ p.spaceE e, (∀ i ∈ p.activeY, w i = 0) → w = 0

theorem relation_product (v : Vec K) (w : p.J → K) (hw : w ∈ p.spaceE e) :
    p.readV p.r v * w ∈ p.relationsY := by
  rw [relationsY, mem_coordinateSection]
  refine ⟨by rw [mul_comm]; exact p.vanish_product e v hw, ?_⟩
  intro i hi
  have hzero : p.readV p.r v i = 0 := Classical.byContradiction (fun hn => hi ⟨v, hn⟩)
  rw [Pi.mul_apply, hzero, zero_mul]

theorem relations_eq (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (v : Vec K) (hv : p.sees v) :
    (p.spaceE e).map (LinearMap.mulLeft K (p.readV p.r v)) = p.relationsY := by
  classical
  let f := LinearMap.mulLeft K (p.readV p.r v)
  have hinj : Function.Injective (f.domRestrict (p.spaceE e)) := by
    intro w w' he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ ((p.spaceE e).sub_mem w.property w'.property)
    intro i hi
    exact sub_eq_zero.mpr (mul_left_cancel₀ (hv i hi) (congrFun he i))
  have hle : (p.spaceE e).map f ≤ p.relationsY := by
    rintro _ ⟨w, hw, rfl⟩
    exact p.relation_product e v w hw
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hr := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict, p.rankE e len] at hr
  exact Nat.le_antisymm (Submodule.finrank_mono hle)
    ((p.relations_bound len holes).trans hr.ge)

def ratio (b a : Vec K) : p.J → K := fun i => p.readV p.r b i / p.readV p.r a i

theorem stable_ratio (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (b : Vec K) :
    ∀ x ∈ p.relationsY, p.ratio b a * x ∈ p.relationsY := by
  intro x hx
  rw [← p.relations_eq e len holes h a ha] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  change p.ratio b a * (p.readV p.r a * w) ∈ p.relationsY
  have he : p.ratio b a * p.readV p.r a = p.readV p.r b := by
    ext i
    change p.readV p.r b i / p.readV p.r a i * p.readV p.r a i = p.readV p.r b i
    by_cases hi : i ∈ p.activeY
    · exact div_mul_cancel₀ _ (ha i hi)
    · have hz : p.readV p.r b i = 0 := Classical.byContradiction (fun hn => hi ⟨b, hn⟩)
      simp [hz]
  rw [← mul_assoc, he]
  exact p.relation_product e b w hw

theorem project_ratio (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (b : Vec K) (c : K) :
    ∀ x ∈ p.relationsY, coordinateProjection K {i | p.ratio b a i = c} x ∈ p.relationsY := by
  classical
  exact fiber_stable _ _ (p.stable_ratio e len holes h a ha b) c

end Kernel21.D0.Pair