import R21.D333Rank2

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I]

theorem row_forces_line (M : Submodule K (Vec K × Vec K)) (A : Submodule K (Mat K))
    (hn : finrank K A ≤ 3) (c : Vec K) (hc : c ≠ 0)
    (hrow : ∀ v, vecMulVec v c ∈ A)
    (a : Vec K × Vec K) (ha : a.2 ≠ 0)
    (halt : ∀ b ∈ M, alternateMap a b ∈ A) :
    (∀ b ∈ M, b.2 ∈ K ∙ a.2) ∨ (∀ b ∈ M, b.1 ∈ K ∙ c) := by
  classical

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
  have hcut (b) (hb : b ∈ M) (u : Vec K) :
      (u ⬝ᵥ b.2) • a.1 - (u ⬝ᵥ a.2) • b.1 ∈ K ∙ c := by
    have h := halt b hb
    rw [← heq] at h
    obtain ⟨v,hv⟩ := h
    change vecMulVec v c = vecMulVec b.2 a.1 - vecMulVec a.2 b.1 at hv
    have hh := congrArg (fun N : Mat K => u ᵥ* N) hv
    simp only [vecMul_sub,vecMul_vecMulVec] at hh
    exact Submodule.mem_span_singleton.mpr ⟨_,hh⟩
  by_cases h : ∀ b ∈ M, b.2 ∈ K ∙ a.2
  · exact Or.inl h
  push Not at h
  obtain ⟨b,hb,hb'⟩ := h
  obtain ⟨w,hw,hw'⟩ := separate ha hb'
  have ham := hcut b hb w
  rw [dotProduct_comm w b.2,hw',dotProduct_comm w a.2,hw,one_smul,zero_smul,sub_zero] at ham
  right
  intro z hz
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one a.2 ha
  have hc' := hcut z hz u
  rw [hu,one_smul] at hc'
  simpa using (K ∙ c).sub_mem ((K ∙ c).smul_mem (u ⬝ᵥ z.2) ham) hc'

variable {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem projection_free (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) (c : Vec K) :
    (¬ ∀ b ∈ (p.projection e x y).range, b.1 ∈ K ∙ c) ∧
    (¬ ∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ c) := by
  obtain ⟨a,ha,ha1,ha2⟩ := p.mixed e len allY x y hx hy
  have hle {v : Vec K} (hv : v ≠ 0) (h : v ∈ K ∙ c) : K ∙ c ≤ K ∙ v := by
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp h
    have hn : k ≠ 0 := by intro h0; rw [h0,zero_smul] at hk; exact hv hk.symm
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact Submodule.mem_span_singleton.mpr ⟨k⁻¹,by rw [← hk,inv_smul_smul₀ hn]⟩
  constructor
  · intro h
    have := p.three_first_line_four e len allY x y hx hy hd a ha ha1
      (fun b hb => hle ha1 (h a ha) (h b hb))
    omega
  · intro h
    have := p.three_second_line_four e len allY x y hx hy hd a ha ha2
      (fun b hb => hle ha2 (h a ha) (h b hb))
    omega

#print axioms row_forces_line
#print axioms projection_free
end Kernel21.D0.Pair
