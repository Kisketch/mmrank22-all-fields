import R21.EXLinkOps
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)} {A B : Box K →ₗ[K] Box K} {q : Col K}

def Detect (S : Submodule K (Box K)) (A : Box K →ₗ[K] Box K) : Prop :=
  ∀ T ∈ S, A T = 0 → T = 0

theorem three_cols (q r : Col K) (hq : q ≠ 0) (hr : r ∉ K ∙ q) :
    ∃ s : Col K, ∀ M : Box K, M *ᵥ q = 0 → M *ᵥ r = 0 → M *ᵥ s = 0 → M = 0 := by
  let P := K ∙ q ⊔ K ∙ r
  have hl : K ∙ q < P := lt_of_le_not_ge le_sup_left (fun h =>
    hr (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
  have hh := Submodule.finrank_lt_finrank_of_lt hl
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ q) (K ∙ r)
  have hr0 : r ≠ 0 := fun e => hr (by rw [e];exact Submodule.zero_mem _)
  rw [finrank_span_singleton hq,finrank_span_singleton hr0] at ht
  rw [finrank_span_singleton hq] at hh
  have hp : finrank K P = 2 := by unfold P at hh ⊢;omega
  have hn : P < ⊤ := lt_top_iff_ne_top.mpr (by
    intro e;rw [e,finrank_top,Module.finrank_pi,Fintype.card_fin] at hp;omega)
  obtain ⟨s,_,hs⟩ := exists_mem_notMem_of_lt hn
  have hlt : P < P ⊔ K ∙ s := lt_of_le_not_ge le_sup_left
    (fun h => hs (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
  have ht' := Submodule.finrank_lt_finrank_of_lt hlt
  have he : P ⊔ K ∙ s = ⊤ := by
    refine Submodule.eq_of_le_of_finrank_eq le_top (le_antisymm (Submodule.finrank_mono le_top) ?_)
    rw [finrank_top,Module.finrank_pi,Fintype.card_fin]
    omega
  refine ⟨s,?_⟩
  intro M h1 h2 h3
  have hk : P ⊔ K ∙ s ≤ M.mulVecLin.ker := by
    unfold P
    simp only [sup_le_iff,Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨h1,h2⟩,h3⟩
  rw [he] at hk
  ext i j
  have hz : M *ᵥ Pi.single j 1 = 0 := hk (show Pi.single j 1 ∈ (⊤ : Submodule K (Col K)) from Submodule.mem_top)
  simpa only [mulVec_single_one,col_apply,Matrix.zero_apply,Pi.zero_apply] using congrFun hz i

theorem Detect.nonzero (h : Detect S A) (hd : finrank K S = 4)
    (hq : q ≠ 0) (ha : ∀ T ∈ S, A T *ᵥ q = 0)
    (r : Col K) (hr : r ∉ K ∙ q) : ∃ T ∈ S, A T *ᵥ r ≠ 0 := by
  by_contra! hz
  obtain ⟨s,hs⟩ := three_cols q r hq hr
  let g := ((Matrix.mulVecBilin K K).flip s).comp (A.domRestrict S)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro T ht
    exact Subtype.ext (h T.val T.property (hs _ (ha _ T.property) (hz _ T.property) ht))
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [hd,Module.finrank_pi,Fintype.card_fin] at hl
  omega

theorem Detect.wide (h : Detect S A) (hd : finrank K S = 4)
    (hq : q ≠ 0) (ha : ∀ T ∈ S, A T *ᵥ q = 0)
    (r : Col K) (hr : r ∉ K ∙ q) (h0 : ∀ T ∈ S, A T *ᵥ r ∈ K ∙ q) :
    ¬ ∀ T ∈ S, ∀ u, A T *ᵥ u ∈ (K ∙ q ⊔ K ∙ r : Submodule K (Col K)) := by
  intro hm
  obtain ⟨s,hs⟩ := three_cols q r hq hr
  let F (x : Col K) := ((Matrix.mulVecBilin K K).flip x).comp (A.domRestrict S)
  let P := K ∙ q ⊔ K ∙ r
  let g := ((F r).codRestrict (K ∙ q) (fun v => h0 _ v.property)).prod
    ((F s).codRestrict P (fun v => hm _ v.property s))
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro T ht
    have h1 : A T.val *ᵥ r = 0 := congrArg Subtype.val (congrArg Prod.fst ht)
    have h2 : A T.val *ᵥ s = 0 := congrArg Subtype.val (congrArg Prod.snd ht)
    exact Subtype.ext (h T.val T.property (hs _ (ha _ T.property) h1 h2))
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [hd,Module.finrank_prod,finrank_span_singleton hq] at hl
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ q) (K ∙ r)
  have hr0 : r ≠ 0 := fun e => hr (by rw [e];exact Submodule.zero_mem _)
  rw [finrank_span_singleton hq,finrank_span_singleton hr0] at hh
  unfold P at hl
  omega
end R21.W
