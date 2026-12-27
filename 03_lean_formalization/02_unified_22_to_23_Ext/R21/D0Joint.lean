import R21.D0Small

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem X_image (s : Set p.J) (u : Vec K) (hu : u ∉ K ∙ p.a)
    (hs : ∀ i, p.readU p.q u i ≠ 0 → i ∈ s)
    (P : Submodule K (Vec K))
    (hP : ∀ M ∈ p.image s, (M : Mat K)ᵀ ∈ matricesInto (S := Fin 3) P) : P = ⊤ := by
  classical
  obtain ⟨c, hc, hcu⟩ := separate p.ha hu
  obtain ⟨b, hb⟩ := exists_dotProduct_eq_one p.q p.hq
  apply top_unique
  intro v _
  have he := d.exact_formula (vecMulVec p.q u) (vecMulVec v b)
  rw [outer_mul, hb, one_smul, Coefficients.evaluate] at he
  let f : Mat K →ₗ[K] Vec K := (Matrix.mulVecBilin K K).flip c
  have ht : f (vecMulVec v u) = v := by
    change vecMulVec v u *ᵥ c = v
    simp [vecMulVec_mulVec, hcu]
  rw [← ht, he, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  by_cases hf : i ∈ p.F
  · have hm : (d.W i)ᵀ ∈ fixedColumnSpace (Q := Fin 3) p.a := by
      rw [← p.rowsF]
      exact Submodule.subset_span ⟨i, hf, rfl⟩
    obtain ⟨w, hw⟩ := hm
    change vecMulVec p.a w = (d.W i)ᵀ at hw
    have hw' := congrArg Matrix.transpose hw
    rw [transpose_vecMulVec, transpose_transpose] at hw'
    have hz : f (d.W i) = 0 := by
      change d.W i *ᵥ c = 0
      rw [← hw']
      simp [vecMulVec_mulVec, hc]
    rw [hz, smul_zero]
    exact P.zero_mem
  by_cases hh : i ∈ p.H
  · rw [p.vanishH hh _ _ p.orth, zero_mul, zero_smul]
    exact P.zero_mem
  by_cases hz : trace (d.U i * vecMulVec p.q u) = 0
  · rw [hz, zero_mul, zero_smul]
    exact P.zero_mem
  let j : p.J := ⟨i, fun h => h.elim hf hh⟩
  have hp := (mem_matricesInto _ _).mp (hP _ (p.memImage s j (hs j hz)))
  apply P.smul_mem
  change d.W i *ᵥ c ∈ P
  exact hp ⟨c, by change c ᵥ* (d.W i)ᵀ = _; rw [vecMul_transpose]⟩

theorem joint_lower (s : Set p.J) (u v : Vec K) (hu : u ∉ K ∙ p.a) (hv : v ∉ K ∙ p.z)
    (hsx : ∀ i, p.readU p.q u i ≠ 0 → i ∈ s)
    (hs : ∀ i, p.readV p.r v i ≠ 0 → i ∈ s) : 4 ≤ finrank K (p.image s) := by
  classical
  by_contra hn
  have hr : finrank K (p.image s) ≤ 3 := by omega
  let Z := fixedColumnSpace (Q := Fin 3) p.z
  let V := fixedColumnSpace (Q := Fin 3) v
  let P := K ∙ v ⊔ K ∙ p.z
  have hp : finrank K P = 2 := by
    unfold P
    rw [line_sum _ hv, finrank_span_singleton p.hz]
  have hv0 : v ≠ 0 := fun hz => hv (hz.symm ▸ Submodule.zero_mem _)
  obtain ⟨c, hc, hcv⟩ := separate p.hz hv
  have hd : Disjoint V Z := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨u, rfl⟩ ⟨w, he⟩
    change vecMulVec p.z w = vecMulVec v u at he
    have hh := congrArg (fun A : Mat K => c ᵥ* A) he
    change c ᵥ* vecMulVec p.z w = c ᵥ* vecMulVec v u at hh
    rw [vecMul_vecMulVec, vecMul_vecMulVec, dotProduct_comm c, hc, zero_smul,
      dotProduct_comm c, hcv, one_smul] at hh
    change vecMulVec v u = 0
    rw [← hh]
    simp
  have hl := p.imageSupported s v hs
  rw [p.Hspace] at hl
  have hs' : V ⊔ Z ≤ p.image s ⊔ Z := sup_le hl le_sup_right
  have heq : V ⊔ Z = p.image s ⊔ Z := by
    apply Submodule.eq_of_le_of_finrank_eq hs'
    refine Nat.le_antisymm (Submodule.finrank_mono hs') ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V Z
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (p.image s) Z
    rw [hd.eq_bot, finrank_bot, add_zero, show finrank K V = 3 from finrank_fixedColumnSpace hv0] at h1
    exact ((Nat.le_add_right _ _).trans h2.le).trans ((Nat.add_le_add_right hr _).trans h1.ge)
  have hpl : p.image s ⊔ Z ≤
      (matricesInto (S := Fin 3) P).comap (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
    rw [← heq]
    exact sup_le (column_plane P v (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (column_plane P p.z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have htop := p.X_image s u hu hsx P (fun M hm => hpl (Submodule.mem_sup_left hm))
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hp
  omega

end Kernel21.D0.Pair