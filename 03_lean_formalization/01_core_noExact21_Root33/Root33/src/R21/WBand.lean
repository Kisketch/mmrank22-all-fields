import R21.WImage
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

noncomputable def band (s : Col K) : Submodule K (Box K) :=
  ((vecMulVecBilin K K).flip s).range

theorem band_dim {s : Col K} (hs : s ≠ 0) : finrank K (band s) = 3 := by
  have hi : Function.Injective ((vecMulVecBilin K K).flip s : Col K →ₗ[K] Box K) := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hs
    intro x y h
    funext i
    exact mul_right_cancel₀ hj (congrArg (fun A : Box K => A i j) h)
  rw [band,LinearMap.finrank_range_of_inj hi]
  simp [Col]

theorem band_disjoint {s t : Col K} (ht : t ∉ K ∙ s) :
    Disjoint (band s) (band t) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  by_cases h : y = 0
  · rw [← he,h,map_zero]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  change y j ≠ 0 at hj
  apply False.elim
  apply ht
  apply Submodule.mem_span_singleton.mpr
  refine ⟨x j / y j,?_⟩
  funext k
  change x j / y j * s k = t k
  rw [div_mul_eq_mul_div,div_eq_iff hj,mul_comm (t k)]
  exact (congrArg (fun A : Box K => A j k) he).symm

theorem band_six {s t : Col K} (hs : s ≠ 0) (ht : t ∉ K ∙ s)
    (F : Submodule K (Box K)) (h1 : band s ≤ F) (h2 : band t ≤ F) : 6 ≤ finrank K F := by
  have ht0 : t ≠ 0 := fun e => ht (by rw [e];exact Submodule.zero_mem _)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (band s) (band t)
  rw [(band_disjoint ht).eq_bot,finrank_bot,band_dim hs,band_dim ht0] at hh
  exact (show 6 ≤ finrank K (band s ⊔ band t : Submodule K (Box K)) by omega).trans
    (Submodule.finrank_mono (sup_le h1 h2))

theorem add_rank (F : Submodule K (Box K)) (A : Box K) :
    finrank K (F ⊔ K ∙ A : Submodule K (Box K)) ≤ finrank K F + 1 := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq F (K ∙ A)
  by_cases ha : A = 0
  · rw [Submodule.span_singleton_eq_bot.mpr ha,sup_bot_eq]
    omega
  rw [finrank_span_singleton ha] at hh
  omega

variable {d : Full K} {η : Col K} {f : Frame d η} {a : K} {v : Word K}
namespace OneCase
variable (p : OneCase f)

theorem corrected [IsAlgClosed K] (hr : p.Root a v) :
    band (f.row v) ≤ vs d (p.group a) ⊔ K ∙ p.fixup v := by
  rintro _ ⟨y,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,p.image hr y,p.rho y • p.fixup v,
    Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel _ _⟩

theorem at_least_two [IsAlgClosed K] (hr : p.Root a v) (hn : v ≠ 0) :
    2 ≤ (p.group a).ncard := by
  have h := (Submodule.finrank_mono (p.corrected hr)).trans (add_rank _ _)
  rw [band_dim (p.row_nz hr hn)] at h
  have ha := h.trans (Nat.add_le_add_right (spanCost d (p.group a)) 1)
  omega

theorem short [IsAlgClosed K] (hr : p.Root a v) (hn : v ≠ 0) (h2 : (p.group a).ncard = 2) :
    p.fixup v ≠ 0 ∧ p.fixup v ∈ band (f.row v) ∧ vs d (p.group a) ≤ band (f.row v) := by
  have he := p.corrected hr
  have h3 := band_dim (p.row_nz hr hn)
  have ht := spanCost d (p.group a)
  have hm := add_rank (vs d (p.group a)) (p.fixup v)
  have hup := hm.trans (Nat.add_le_add_right (ht.trans h2.le) 1)
  have hq := Submodule.eq_of_le_of_finrank_eq he (le_antisymm (Submodule.finrank_mono he) (hup.trans h3.ge))
  have hnz : p.fixup v ≠ 0 := by
    intro hz
    rw [Submodule.span_singleton_eq_bot.mpr hz,sup_bot_eq] at hq
    exact (show ¬ (3 : ℕ) ≤ 2 by decide) (h3.ge.trans ((Submodule.finrank_mono hq.le).trans (ht.trans h2.le)))
  rw [hq]
  exact ⟨hnz,Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),le_sup_left⟩

end OneCase
end R21.W
