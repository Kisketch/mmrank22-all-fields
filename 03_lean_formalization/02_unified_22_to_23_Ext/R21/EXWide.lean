import R21.EXAxis
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)} {A B : Box K →ₗ[K] Box K} {q : Col K}

theorem more_cols (q r : Col K) (hq : q ≠ 0) (hr : r ∉ K ∙ q) :
    ∃ s : Col K, s ∉ (K ∙ q ⊔ K ∙ r : Submodule K (Col K)) ∧
      ∀ M : Box K, M *ᵥ q = 0 → M *ᵥ r = 0 → M *ᵥ s = 0 → M = 0 := by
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
  refine ⟨s,hs,?_⟩
  intro M h1 h2 h3
  have hk : P ⊔ K ∙ s ≤ M.mulVecLin.ker := by
    unfold P
    simp only [sup_le_iff,Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨h1,h2⟩,h3⟩
  rw [he] at hk
  ext i j
  have hz : M *ᵥ Pi.single j 1 = 0 := hk (show Pi.single j 1 ∈ (⊤ : Submodule K (Col K)) from Submodule.mem_top)
  simpa only [mulVec_single_one,col_apply,Matrix.zero_apply,Pi.zero_apply] using congrFun hz i



theorem Detect.outside (h : Detect S A) (hd : finrank K S = 4)
    (hq : q ≠ 0) (ha : ∀ T ∈ S, A T *ᵥ q = 0) :
    ∃ x, ∃ T ∈ S, A T *ᵥ x ∉ (K ∙ q ⊔ K ∙ x : Submodule K (Col K)) := by
  by_contra! hn
  have hl : K ∙ q < (⊤ : Submodule K (Col K)) := lt_top_iff_ne_top.mpr (by
    intro he;have hh := finrank_span_singleton (K := K) hq
    rw [he,finrank_top,Module.finrank_pi,Fintype.card_fin] at hh;omega)
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_lt hl
  obtain ⟨s,hs,hs'⟩ := more_cols q r hq hr
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one q hq
  let P := K ∙ q ⊔ K ∙ r
  let g : S →ₗ[K] P × K := {
    toFun X := (⟨A X.val *ᵥ r,hn r _ X.property⟩, z ⬝ᵥ (A X.val *ᵥ s))
    map_add' := by intros;apply Prod.ext <;> simp only [Submodule.coe_add,map_add,add_mulVec,
      dotProduct_add,Prod.fst_add,Prod.snd_add] <;> rfl
    map_smul' := by intros;apply Prod.ext <;> simp only [Submodule.coe_smul,map_smul,
      smul_mulVec,dotProduct_smul,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply] <;> rfl }
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro T he
    have h1 : A T.val *ᵥ r = 0 := congrArg Subtype.val (congrArg Prod.fst he)
    have h2 : z ⬝ᵥ (A T.val *ᵥ s) = 0 := congrArg Prod.snd he
    have h3 := hn s _ T.property
    have h4 := hn (r+s) _ T.property
    rw [mulVec_add,h1,zero_add] at h4
    obtain ⟨u,hu,v,hv,he1⟩ := Submodule.mem_sup.mp h3
    obtain ⟨u',hu',v',hv',he2⟩ := Submodule.mem_sup.mp h4
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv'
    have hem : (a-b) • s ∈ P := by
      have he' : (a-b) • s = u' - u + b • r := by
        rw [sub_smul]
        rw [smul_add] at he2
        have hh := congrArg (fun x : Col K => x-u-b • s) (he1.trans he2.symm)
        convert hh using 1 <;> abel
      rw [he']
      exact P.add_mem (Submodule.mem_sup_left ((K ∙ q).sub_mem hu' hu))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
    have hab : a = b := by
      by_contra hne
      exact hs (by simpa [smul_smul,sub_ne_zero.mpr hne] using P.smul_mem (a-b)⁻¹ hem)
    subst b
    have har : a • r ∈ K ∙ q := by
      have he : a • r = u - u' := by
        rw [smul_add] at he2
        have hh := add_right_cancel (show u' + a • r + a • s = u + a • s by
          rw [add_assoc,he2,he1])
        rw [eq_sub_iff_add_eq,add_comm,hh]
      rw [he]
      exact (K ∙ q).sub_mem hu hu'
    have ha0 : a = 0 := by
      by_contra hne
      exact hr (by simpa [smul_smul,hne] using (K ∙ q).smul_mem a⁻¹ har)
    rw [ha0,zero_smul,add_zero] at he1
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hu
    rw [← he1,← hc,dotProduct_smul,hz,smul_eq_mul,mul_one] at h2
    rw [← hc,h2,zero_smul] at he1
    exact Subtype.ext (h _ T.property (hs' _ (ha _ T.property) h1 he1.symm))
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [hd,Module.finrank_prod,Module.finrank_self] at he
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ q) (K ∙ r)
  have hr0 : r ≠ 0 := fun e => hr (by rw [e];exact Submodule.zero_mem _)
  rw [finrank_span_singleton hq,finrank_span_singleton hr0] at ht
  unfold P at he
  omega
end R21.W
