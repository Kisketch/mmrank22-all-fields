import R21.D0Extension

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def block (s : Set p.J) := coordinateSection K (⊤ : Submodule K (p.J → K)) s
noncomputable def image (s : Set p.J) := (p.block s).map p.synth

def groupY (a b : Vec K) (c : K) := p.activeY ∩ {i | p.ratio b a i = c}
def restY (a b : Vec K) (c : K) := p.activeY ∩ {i | p.ratio b a i = c}ᶜ

theorem faithful_ranks (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) :
    finrank K p.relationsY = 5 ∧ finrank K (p.image p.activeY) = 6 := by
  classical
  have hr : finrank K p.relationsY = 5 := by
    let f := LinearMap.mulLeft K (p.readV p.r a)
    have hi : Function.Injective (f.domRestrict (p.spaceE e)) := by
      intro w w' he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply h _ ((p.spaceE e).sub_mem w.property w'.property)
      intro i hi
      exact sub_eq_zero.mpr (mul_left_cancel₀ (ha i hi) (congrFun he i))
    rw [← p.relations_eq e len holes h a ha, ← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj hi, p.rankE e len]
  refine ⟨hr, ?_⟩
  have hcard := p.activeY.ncard_add_ncard_compl
  rw [holes, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hcard
  have ht := finrank_map_add_le_of_le_ker p.synth p.visible p.relationsY
    (inf_le_inf_right _ le_top) inf_le_left
  have hb : finrank K p.visible ≤ p.activeY.ncard := section_bound p.activeY
  have hl := p.graph_bound
  change finrank K (p.visible.map p.synth) = 6
  omega

theorem complementary (s t : Set p.J) (hs : s ⊆ p.activeY) (ht : t ⊆ p.activeY)
    (hd : Disjoint s t)
    (hp : ∀ w ∈ p.relationsY, coordinateProjection K s w ∈ p.relationsY) :
    Disjoint (p.image s) (p.image t) := by
  classical
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hx' := (mem_coordinateSection.mp hx).2
  have hy' := (mem_coordinateSection.mp hy).2
  have hk : x - y ∈ p.relationsY := by
    rw [relationsY, mem_coordinateSection, LinearMap.mem_ker, map_sub, he, sub_self]
    refine ⟨rfl, ?_⟩
    intro i hi
    rw [Pi.sub_apply, hx' i (fun h => hi (hs h)), hy' i (fun h => hi (ht h)), sub_self]
  have hm := hp _ hk
  have eq : coordinateProjection K s (x - y) = x := by
    ext i
    by_cases hi : i ∈ s
    · have hn := Set.disjoint_left.mp hd hi
      simp [hi, hy' i hn]
    · simp [hi, hx' i hi]
  rw [eq] at hm
  exact LinearMap.mem_ker.mp (mem_coordinateSection.mp hm).1

theorem group_disjoint (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (b : Vec K) (c : K) :
    Disjoint (p.image (p.groupY a b c)) (p.image (p.restY a b c)) := by
  classical
  apply p.complementary _ _ Set.inter_subset_left Set.inter_subset_left
  · exact Set.disjoint_left.mpr fun _ hi hj => hj.2 hi.2
  · intro w hw
    have he : coordinateProjection K (p.groupY a b c) w =
        coordinateProjection K {i | p.ratio b a i = c} w := by
      ext i
      by_cases hi : i ∈ p.activeY
      · by_cases he : p.ratio b a i = c <;> simp [groupY, hi, he]
      · have hz := (mem_coordinateSection.mp hw).2 i hi
        by_cases he : p.ratio b a i = c <;> simp [groupY, hi, hz, he]
    change coordinateProjection K (p.groupY a b c) w ∈ p.relationsY
    rw [he]
    exact p.project_ratio e len holes h a ha b c w hw

theorem block_mono {s t : Set p.J} (hst : s ⊆ t) : p.image s ≤ p.image t := by
  apply Submodule.map_mono
  intro x hx
  exact mem_coordinateSection.mpr ⟨Submodule.mem_top, fun i hi =>
    (mem_coordinateSection.mp hx).2 i (fun h => hi (hst h))⟩

theorem group_budget (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (b : Vec K) (c : K) :
    finrank K (p.image (p.groupY a b c)) + finrank K (p.image (p.restY a b c)) ≤ 6 := by
  classical
  have hi := p.group_disjoint e len holes h a ha b c
  have hr := (p.faithful_ranks e len holes h a ha).2
  have he := Submodule.finrank_sup_add_finrank_inf_eq (p.image (p.groupY a b c))
    (p.image (p.restY a b c))
  rw [hi.eq_bot, finrank_bot, add_zero] at he
  rw [← he, ← hr]
  exact Submodule.finrank_mono (sup_le (p.block_mono Set.inter_subset_left)
    (p.block_mono Set.inter_subset_left))

end Kernel21.D0.Pair