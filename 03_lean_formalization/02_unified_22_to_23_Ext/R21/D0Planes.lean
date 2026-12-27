import R21.D0FiberDim

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

def WPlanes (d : Alg K I) : Prop :=
  ∀ P : Submodule K (Vec K), finrank K P = 2 →
    {i | d.W i ∈ matricesInto (S := Fin 3) P}.ncard ≤ 7 ∧
    {i | (d.W i)ᵀ ∈ matricesInto (S := Fin 3) P}.ncard ≤ 7

def EveryY (K I : Type*) [Field K] [Fintype I] : Prop :=
  ∀ d : Alg K I, ∀ r : Vec K, r ≠ 0 →
    {i | ∀ v : Vec K, trace (d.V i * vecMulVec v r) = 0}.ncard ≤ 7

theorem line_disjoint {E : Type*} [AddCommGroup E] [Module K E] (P : Submodule K E)
    {v : E} (hv : v ∉ P) : Disjoint (K ∙ v) P := by
  rw [Submodule.disjoint_def]
  intro w hw h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  by_cases hc : c = 0
  · rw [hc, zero_smul]
  · exact (hv ((P.smul_mem_iff hc).mp h)).elim

theorem line_sum {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (P : Submodule K E) {v : E} (hv : v ∉ P) :
    finrank K (K ∙ v ⊔ P : Submodule K E) = 1 + finrank K P := by
  have hn : v ≠ 0 := by intro h; rw [h] at hv; exact hv P.zero_mem
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) P
  rwa [(line_disjoint P hv).eq_bot, finrank_bot, add_zero, finrank_span_singleton hn] at h

theorem column_plane (P : Submodule K (Vec K)) (v : Vec K) (hv : v ∈ P) :
    fixedColumnSpace (Q := Fin 3) v ≤
      (matricesInto (S := Fin 3) P).comap (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
  rintro _ ⟨x, rfl⟩
  change (vecMulVec v x)ᵀ ∈ matricesInto P
  rw [transpose_vecMulVec]
  refine ⟨fun i => ⟨x i • v, P.smul_mem _ hv⟩, ?_⟩
  rfl

namespace Pair
variable {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem motion_one (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (cap : WPlanes d)
    (s : Set p.J) (hs : s ⊆ p.activeY) (hr : finrank K (p.image s) = 2) :
    finrank K (p.motion e s).range ≤ 1 := by
  classical
  have hb := p.motion_bound e holes s
  have he := p.size_eq e len holes h a ha s hs
  by_contra hn
  have hj : finrank K (p.motion e s).range = 2 := by omega
  have ht := (p.motion_two e holes s hr hj).1
  have hu := (cap _ hj).1
  have hsub : Subtype.val '' (p.activeYᶜ ∪ s) ⊆
      {i | d.W i ∈ matricesInto (S := Fin 3) (p.motion e s).range} := by
    rintro _ ⟨i, hi, rfl⟩
    change d.W i.val ∈ matricesInto (S := Fin 3) (p.motion e s).range
    rw [ht]
    rcases hi with h0 | h1
    · exact Submodule.mem_sup_left (p.memImage _ _ h0)
    · exact Submodule.mem_sup_right (p.memImage _ _ h1)
  have hm := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hu
  have hd : Disjoint p.activeYᶜ s := Set.disjoint_left.mpr fun _ h0 h1 => h0 (hs h1)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)] at hm
  omega

theorem rest_small (cap : WPlanes d) (v : Vec K) (hv : v ∉ K ∙ p.z)
    (s : Set p.J) (hs : ∀ i, p.readV p.r v i ≠ 0 → i ∈ s)
    (hr : finrank K (p.image s) ≤ 3) : s.ncard ≤ 4 := by
  classical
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
  have hinc : (Subtype.val '' s) ∪ p.H ⊆ {i | (d.W i)ᵀ ∈ matricesInto (S := Fin 3) P} := by
    rintro i (⟨j, hj, rfl⟩ | hi)
    · exact hpl (Submodule.mem_sup_left (p.memImage s j hj))
    · have hm : d.W i ∈ Submodule.span K (d.W '' p.H) := Submodule.subset_span ⟨i, hi, rfl⟩
      rw [p.Hspace] at hm
      exact hpl (Submodule.mem_sup_right hm)
  have hdj : Disjoint (Subtype.val '' s) p.H := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ hi
    exact i.property (Or.inr hi)
  have hu := (Set.ncard_le_ncard hinc (Set.toFinite _)).trans (cap _ hp).2
  rw [Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective, show p.H.ncard = 3 from p.right] at hu
  omega

end Pair
end Kernel21.D0