import R21.D0ZeroAxis

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem invisible {i : p.J} (hi : i ∉ p.activeY) (y : Vec K) : p.readV p.r y i = 0 :=
  Classical.byContradiction fun hn => hi ⟨y, hn⟩

theorem on_axis (s : Vec K) (axis : ∀ i ∈ p.ZY, e.τ ᵥ* d.V i ∈ K ∙ s)
    (v : Vec K) (hv : s ⬝ᵥ v = 0) (i : p.J) (hi : i ∉ p.activeY) :
    p.readV e.τ v i = 0 := by
  have hmem : i.val ∈ p.ZY := ⟨i.property, p.invisible hi⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (axis i.val hmem)
  change trace (d.V i.val * vecMulVec v e.τ) = 0
  rw [trace_mul_comm, vecMulVec_mul, trace_vecMulVec, ← hc, dotProduct_comm, smul_dotProduct,
    hv, smul_zero]

theorem zero_restricted (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 0)
    (s : Vec K) (hs : s ≠ 0) (axis : ∀ i ∈ p.ZY, e.τ ᵥ* d.V i ∈ K ∙ s) :
    finrank K (p.synth.ker.map (coordinateProjection K p.activeYᶜ)) ≤ 1 := by
  classical
  obtain ⟨v, hv⟩ := exists_dotProduct_eq_one s hs
  rw [dotProduct_comm] at hv
  let z := coordinateProjection K p.activeYᶜ (p.readU p.q x * p.readV e.τ v)
  have hl : p.synth.ker.map (coordinateProjection K p.activeYᶜ) ≤ K ∙ z := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← (p.small_dark e len allY x y hx hy (by omega)).2.2.2] at hw
    obtain ⟨u, rfl⟩ := hw
    obtain ⟨b, hb⟩ := p.expandG e u.2.property
    let a := p.parameterV e u.2.val
    let c := s ⬝ᵥ a
    refine Submodule.mem_span_singleton.mpr ⟨-c, ?_⟩
    funext i
    rw [Pi.smul_apply, coordinateProjection_apply]
    by_cases hi : i ∈ p.activeY
    · simp [z, hi]
    have ht := p.on_axis e s axis (a - c • v) (by
      rw [dotProduct_sub, dotProduct_smul, hv, smul_eq_mul, mul_one, sub_self]) i hi
    change p.readVLin e.τ (a - c • v) i = 0 at ht
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at ht
    change p.readV e.τ (p.parameterV e u.2.val) i = c * p.readV e.τ v i at ht
    rw [Set.indicator_of_mem (show i ∈ p.activeYᶜ from hi)]
    change -c • z i = (u.1.val * p.readV p.r y - p.readU p.q x * u.2.val) i
    rw [hb, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, Pi.add_apply, ht]
    simp [z, hi, p.invisible hi, mul_left_comm]
  have hbound := Submodule.finrank_mono hl
  by_cases hz : z = 0
  · rw [hz, Submodule.span_zero_singleton, finrank_bot] at hbound
    exact hbound.trans (by decide)
  · rw [finrank_span_singleton hz] at hbound
    exact hbound

theorem zero_rank (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 0) :
    finrank K (p.image p.activeY) ≤ 6 := by
  classical
  obtain ⟨s, hs, axis⟩ := p.zero_axis e len allY x y hx hy hd
  have hb := p.zero_restricted e len allY x y hx hy hd s hs axis
  let f := coordinateProjection K p.activeYᶜ
  have he : p.synth.ker ⊓ f.ker = coordinateSection K p.synth.ker p.activeY := by
    ext w
    rw [Submodule.mem_inf, LinearMap.mem_ker, mem_coordinateSection]
    constructor
    · rintro ⟨h, ht⟩
      refine ⟨h, fun i hi => ?_⟩
      simpa [f, hi] using congrFun ht i
    · rintro ⟨h, ht⟩
      refine ⟨h, ?_⟩
      ext i
      by_cases hi : i ∈ p.activeY
      · simp [f, hi]
      · simp [f, hi, ht i hi]
  have hr := (f.domRestrict p.synth.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq p.synth.ker,
    Submodule.map_comap_subtype, he, p.rank_kernel len] at hr
  have hc := p.activeY.ncard_add_ncard_compl
  obtain ⟨_, _, _, h4⟩ := p.zero_witness e len allY x y hx hy hd
  rw [← p.count_Y, h4, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hc
  have hm := p.card_rel p.activeY
  change finrank K (p.synth.ker.map f) ≤ 1 at hb
  omega

end Kernel21.D0.Pair