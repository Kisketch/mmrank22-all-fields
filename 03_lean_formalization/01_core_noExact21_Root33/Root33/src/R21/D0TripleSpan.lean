import R21.D0Triple

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I]

theorem force_first (M : Submodule K (Vec K × Vec K)) (A : Submodule K (Mat K))
    (hm : finrank K M = 3) (hr : finrank K A ≤ 3) (c : Vec K) (hc : c ≠ 0)
    (hrow : ∀ v, vecMulVec v c ∈ A)
    (hn : ∃ b ∈ M, b.2 ≠ 0)
    (halt : ∀ a ∈ M, ∀ b ∈ M, alternateMap a b ∈ A) :
    ∀ a ∈ M, a.1 ∈ K ∙ c := by
  classical
  let f : Vec K →ₗ[K] Mat K := (vecMulVecBilin K K).flip c
  have hi : Function.Injective f := by
    intro x y he
    change vecMulVec x c = vecMulVec y c at he
    have hh := congrArg Matrix.transpose he
    rw [transpose_vecMulVec, transpose_vecMulVec] at hh
    exact fixedColumnMap_injective hc hh
  have hl : f.range ≤ A := by rintro _ ⟨v, rfl⟩; exact hrow v
  have hdim : finrank K f.range = 3 := by
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]
  have heq := Submodule.eq_of_le_of_finrank_eq hl
    (Nat.le_antisymm (Submodule.finrank_mono hl) (hr.trans hdim.ge))
  intro a ha
  by_contra hu
  obtain ⟨t, ht, hta⟩ := separate hc hu
  have hline (b) (hb : b ∈ M) : b.2 ∈ K ∙ a.2 := by
    have h := halt a ha b hb
    rw [← heq] at h
    obtain ⟨v, hv⟩ := h
    change vecMulVec v c = vecMulVec b.2 a.1 - vecMulVec a.2 b.1 at hv
    have he := congrArg (fun N : Mat K => N *ᵥ t) hv
    simp only [sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, ht, hta, zero_smul, one_smul] at he
    exact Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp he.symm).symm⟩
  have ha' : a.2 ≠ 0 := by
    intro hz
    obtain ⟨b, hb, hb'⟩ := hn
    have h := hline b hb
    rw [hz, Submodule.span_zero_singleton] at h
    exact hb' h
  have := strip_four M A hm a ha' hline (halt a ha) c hc hrow
  omega

variable {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem four_span (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 3)
    (hY : p.ZY.ncard = 4) (hk : p.onSet e p.ZY ≠ ⊥) :
    finrank K (Submodule.span K (d.W '' p.ZY)) = 4 := by
  classical
  let A := Submodule.span K (d.W '' p.ZY)
  have hi : finrank K A ≤ 4 := (d.rotate.rotate.finrank_span_coefficients_le_ncard _).trans hY.le
  change finrank K A = 4
  by_contra hn
  have h3 : finrank K A ≤ 3 := by omega
  have hX : p.ZX.ncard ≤ 4 := by
    rw [← p.swap_Y, p.swap.count_Y]
    exact p.swap.holes_le_four allY
  obtain ⟨c, hc, hrow⟩ := p.row_witness e len _ hY.le
    (p.hole_DX (by rw [p.count_dark, hd]; decide)) hk
  have hM := p.projected_exact e len allY x y hx hy (Or.inr hd)
  have hline := force_first _ A hM h3 c hc hrow (p.right_nonzero e len allY x y hy)
    (fun a ha b hb => p.dark_span Set.inter_subset_right (p.alternating e x y hx hy a b ha hb))
  have hk' := p.left_line_kernel e len x y hx c hline
  have hole := p.swap.hole_DX (by rw [p.swap_X, p.swap_Y, Set.inter_comm, p.count_dark, hd]; decide)
  rw [p.swap_Y] at hole
  obtain ⟨v, hv, hcol⟩ := p.swap.row_witness (p.dualFrame e) len p.ZX hX hole hk'
  let B := Submodule.span K (d.W '' p.ZX)
  have hsub : p.image p.dark ≤ A := p.dark_span Set.inter_subset_right
  have he := Submodule.eq_of_le_of_finrank_eq hsub
    (le_antisymm (Submodule.finrank_mono hsub) (h3.trans (p.triple_rank e len allY x y hx hy hd).ge))
  have ha : A ≤ B := he.ge.trans (p.dark_span Set.inter_subset_left)
  have hT : Submodule.span K (d.rotate.reflect.W '' p.ZX) ≤
      B.comap (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change ((d.W i)ᵀ)ᵀ ∈ B
    rw [transpose_transpose]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hb := cross_five B hc hv (fun u => ha (hrow u)) (by
    intro u
    have hh : (vecMulVec u v)ᵀ ∈ B := hT (hcol u)
    rwa [transpose_vecMulVec] at hh)
  exact (by decide : ¬ (5 : ℕ) ≤ 4)
    (hb.trans ((d.rotate.rotate.finrank_span_coefficients_le_ncard p.ZX).trans hX))

end Kernel21.D0.Pair