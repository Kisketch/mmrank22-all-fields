import R21.D0Dimensions

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I]

theorem strip_four (M : Submodule K (Vec K × Vec K)) (A : Submodule K (Mat K))
    (hm : finrank K M = 3) (a : Vec K × Vec K) (ha : a.2 ≠ 0)
    (hline : ∀ b ∈ M, b.2 ∈ K ∙ a.2)
    (halt : ∀ b ∈ M, alternateMap a b ∈ A)
    (c : Vec K) (hc : c ≠ 0) (hrow : ∀ v, vecMulVec v c ∈ A) : 4 ≤ finrank K A := by
  classical
  by_contra hn
  let f : Vec K →ₗ[K] Mat K := (vecMulVecBilin K K).flip c
  have hi : Function.Injective f := by
    intro x y he
    change vecMulVec x c = vecMulVec y c at he
    have hh := congrArg Matrix.transpose he
    rw [transpose_vecMulVec, transpose_vecMulVec] at hh
    exact fixedColumnMap_injective hc hh
  have hl : f.range ≤ A := by rintro _ ⟨v, rfl⟩; exact hrow v
  have hr : finrank K f.range = 3 := by
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]
  have heq := Submodule.eq_of_le_of_finrank_eq hl
    (Nat.le_antisymm (Submodule.finrank_mono hl) (by omega))
  let C : Vec K × Vec K := (c, 0)
  have hs : M ≤ K ∙ a ⊔ K ∙ C := by
    intro b hb
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hline b hb)
    have he := halt b hb
    rw [← heq] at he
    obtain ⟨v, hv⟩ := he
    change vecMulVec v c = vecMulVec b.2 a.1 - vecMulVec a.2 b.1 at hv
    obtain ⟨t, ht⟩ := exists_dotProduct_eq_one a.2 ha
    have hh := congrArg (fun N : Mat K => t ᵥ* N) hv
    change t ᵥ* vecMulVec v c = t ᵥ* (vecMulVec b.2 a.1 - vecMulVec a.2 b.1) at hh
    rw [← hk, vecMul_sub, vecMul_vecMulVec, vecMul_vecMulVec, vecMul_vecMulVec,
      dotProduct_smul, ht, smul_eq_mul, mul_one, one_smul] at hh
    refine Submodule.mem_sup.mpr ⟨k • a, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
      (-(t ⬝ᵥ v)) • C, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
    apply Prod.ext
    · change k • a.1 + (-(t ⬝ᵥ v)) • c = b.1
      rw [neg_smul, ← sub_eq_add_neg, hh, sub_sub_cancel]
    · change k • a.2 + (-(t ⬝ᵥ v)) • (0 : Vec K) = b.2
      rw [smul_zero, add_zero, hk]
  have hb := (Submodule.finrank_mono hs).trans (one_more _ _)
  have hc' : C ≠ 0 := fun h => hc (congrArg Prod.fst h)
  rw [hm, finrank_span_singleton hc'] at hb
  omega

variable {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem dark_span {S : Set I} (hS : p.ZX ∩ p.ZY ⊆ S) :
    p.image p.dark ≤ Submodule.span K (d.W '' S) := by
  classical
  rintro _ ⟨w, hw, rfl⟩
  change (∑ i : p.J, w i • d.W i.val) ∈ _
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ p.dark
  · have hs : i.val ∈ S := hS ⟨⟨i.property, hi.1⟩, i.property, p.invisible hi.2⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, hs, rfl⟩)
  · rw [(mem_coordinateSection.mp hw).2 i hi, zero_smul]
    exact Submodule.zero_mem _

theorem right_line_kernel (len : Fintype.card I = 21) (x y : Vec K)
    (hy : p.sees y) (a : Vec K)
    (hline : ∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ a) : p.onSet e p.ZY ≠ ⊥ := by
  classical
  have hl : (p.rightRead e x y).range ≤ K ∙ p.readVLin e.τ a ⊔ (p.readVLin p.r).range := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := p.expandG e w.val.2.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline _ ⟨w, rfl⟩)
    change c • a = p.parameterV e w.val.2.val at hc
    change w.val.2.val ∈ _
    rw [hu, ← hc, add_comm]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr
      ⟨c, (map_smul (p.readVLin e.τ) c a).symm⟩, _, ⟨u, rfl⟩, rfl⟩
  have hu := (Submodule.finrank_mono hl).trans (one_more _ _)
  rw [p.rankY len] at hu
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := p.J → K) (p.rightRead e x y)
  have hdim := (p.match_rank e len x y).1
  have hn : (p.rightRead e x y).ker ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hr; omega
  obtain ⟨w, hw, hw'⟩ := (p.rightRead e x y).ker.ne_bot_iff.mp hn
  have hz : w.val.2.val = 0 := hw
  have hs : w.val.1.val ∈ p.onSet e p.ZY := by
    apply mem_coordinateSection.mpr
    refine ⟨w.val.1.property, ?_⟩
    intro i hi
    have hai : i ∈ p.activeY := by
      by_contra h
      exact hi ⟨i.property, p.invisible h⟩
    have hm := p.matched e x y w i
    rw [hz, Pi.zero_apply, mul_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_right (hy i hai)
  intro he
  rw [he] at hs
  exact hw' (Subtype.ext (Prod.ext (Subtype.ext hs) (Subtype.ext hz)))

end Kernel21.D0.Pair