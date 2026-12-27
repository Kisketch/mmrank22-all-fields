import R21.D0Blocks

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem memImage (s : Set p.J) (j : p.J) (hj : j ∈ s) : d.W j.val ∈ p.image s := by
  classical
  refine ⟨Pi.single j 1, mem_coordinateSection.mpr ⟨Submodule.mem_top, ?_⟩, ?_⟩
  · intro k hk
    exact Pi.single_eq_of_ne (show k ≠ j from fun h => hk (h.symm ▸ hj)) _
  · change (∑ k : p.J, ((Pi.single j (1 : K) : p.J → K) k) • d.W k.val) = d.W j.val
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, zero_smul]
    · simp

theorem imageSupported (s : Set p.J) (v : Vec K)
    (hs : ∀ i, p.readV p.r v i ≠ 0 → i ∈ s) :
    fixedColumnSpace (Q := Fin 3) v ≤ p.image s ⊔ Submodule.span K (d.W '' p.H) := by
  classical
  obtain ⟨c, hc⟩ := exists_dotProduct_eq_one p.r p.hr
  rw [dotProduct_comm] at hc
  rintro _ ⟨u, rfl⟩
  change vecMulVec v u ∈ _
  have h := d.exact_formula (vecMulVec c u) (vecMulVec v p.r)
  rw [outer_mul, hc, one_smul, Coefficients.evaluate] at h
  rw [h]
  apply Submodule.sum_mem
  intro i _
  by_cases hh : i ∈ p.H
  · apply Submodule.smul_mem
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hh, rfl⟩)
  by_cases hf : i ∈ p.F
  · rw [p.vanishF hf v p.r p.orth, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  by_cases hz : trace (d.V i * vecMulVec v p.r) = 0
  · rw [hz, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  let j : p.J := ⟨i, fun h => h.elim hf hh⟩
  exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (p.memImage s j (hs j hz)))

theorem Hspace : Submodule.span K (d.W '' p.H) = fixedColumnSpace (Q := Fin 3) p.z := by
  refine d.rotate.rotate.span_eq_fixedColumnSpace_of_minimal_gamma_support
    p.H p.z p.hz p.r p.hr ?_ (by rw [H, p.right, Fintype.card_fin])
  intro i hi
  exact Classical.byContradiction hi

theorem image_lower (s : Set p.J) (v : Vec K) (hv : v ∉ K ∙ p.z)
    (hs : ∀ i, p.readV p.r v i ≠ 0 → i ∈ s) : 3 ≤ finrank K (p.image s) := by
  classical
  obtain ⟨c, hc, hv'⟩ := separate p.hz hv
  have hd : Disjoint (fixedColumnSpace (Q := Fin 3) v) (fixedColumnSpace (Q := Fin 3) p.z) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨u, rfl⟩ ⟨w, he⟩
    change vecMulVec p.z w = vecMulVec v u at he
    have hh := congrArg (fun A : Mat K => c ᵥ* A) he
    change c ᵥ* vecMulVec p.z w = c ᵥ* vecMulVec v u at hh
    rw [vecMul_vecMulVec, vecMul_vecMulVec, dotProduct_comm c, hc, zero_smul,
      dotProduct_comm c, hv', one_smul] at hh
    change vecMulVec v u = 0
    rw [← hh]
    simp
  have hn : v ≠ 0 := fun hz => hv (hz.symm ▸ Submodule.zero_mem _)
  have hl := p.imageSupported s v hs
  rw [p.Hspace] at hl
  let Z := fixedColumnSpace (Q := Fin 3) p.z
  have ht := Submodule.finrank_mono (sup_le hl (show Z ≤ p.image s ⊔ Z from le_sup_right))
  have ha := Submodule.finrank_sup_add_finrank_inf_eq (fixedColumnSpace (Q := Fin 3) v) Z
  have hb := Submodule.finrank_sup_add_finrank_inf_eq (p.image s) Z
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_fixedColumnSpace hn, Fintype.card_fin] at ha
  exact Nat.le_of_add_le_add_right (ha.ge.trans (ht.trans ((Nat.le_add_right _ _).trans hb.le)))

def readVLin (b : Vec K) : Vec K →ₗ[K] (p.J → K) :=
  (traceCoordinates (fun i : p.J => d.V i.val)).comp ((vecMulVecBilin K K).flip b)

theorem avoids (a : Vec K) (ha : p.sees a) (b : Vec K) (c : K) :
    ∀ i, p.readV p.r (b - c • a) i ≠ 0 → i ∈ p.restY a b c := by
  intro i hi
  have h : i ∈ p.activeY := ⟨_, hi⟩
  refine ⟨h, ?_⟩
  intro he
  change p.readV p.r b i / p.readV p.r a i = c at he
  apply hi
  change p.readVLin p.r (b - c • a) i = 0
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mpr ((div_eq_iff (ha i h)).mp he)

theorem group_cap (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (b : Vec K) (c : K)
    (hb : b - c • a ∉ K ∙ p.z) : finrank K (p.image (p.groupY a b c)) ≤ 3 := by
  have hu := p.group_budget e len holes h a ha b c
  have hl := p.image_lower (p.restY a b c) _ hb (p.avoids a ha b c)
  omega

end Kernel21.D0.Pair