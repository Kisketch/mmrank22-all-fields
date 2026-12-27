import R21.EXProbe
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)} {A B : Box K →ₗ[K] Box K} {q : Col K}

def Coupled (S : Submodule K (Box K)) (A B : Box K →ₗ[K] Box K) : Prop :=
  ∀ t, Linked t S (fun T => A T *ᵥ t) (fun T => B T *ᵥ t)

theorem Coupled.preserve [Infinite K] (h : Coupled S A B)
    (hd : finrank K S = 4) (hi : Detect S A)
    (hq : q ≠ 0) (ha : ∀ T ∈ S, A T *ᵥ q = 0) :
    ScalarAt S q (fun T => B T *ᵥ q) := by
  by_contra hn
  obtain ⟨U,hU,hUq⟩ := show ∃ T ∈ S, B T *ᵥ q ∉ K ∙ q from by
    by_contra! he;exact hn he
  obtain ⟨a,hb⟩ : ∃ a, bracket q (B U *ᵥ q) a ≠ 0 := by
    by_contra! he;exact hUq (parallel_link hq he)
  have hp (t : Col K) : ∀ T ∈ S, A T *ᵥ t -
      (bracket q (A U *ᵥ t) a / bracket q (B U *ᵥ q) a) • (B T *ᵥ q) ∈ K ∙ q := by
    obtain ⟨c,hc⟩ := linked_factor hq
      (show Linked q S (fun T => B T *ᵥ q) (fun T => A T *ᵥ t) from by
        intro V hV W hW a b
        rw [mul_comm,mul_comm (bracket q (B W *ᵥ q) b)]
        exact (linear_dep_all h ha t V hV W hW a b).symm) hn
    have he := bracket_shift (hc U hU) a
    rw [he,mul_div_cancel_right₀ _ hb]
    exact hc
  let l : Col K →ₗ[K] K := {
    toFun t := bracket q (A U *ᵥ t) a
    map_add' := by intros;simp only [mulVec_add,bracket,Pi.add_apply];ring
    map_smul' := by intros;simp only [mulVec_smul,bracket,Pi.smul_apply,RingHom.id_apply,smul_eq_mul];ring }
  have hne : ¬ l.ker ≤ K ∙ q := by
    intro hle
    have hz := Submodule.finrank_mono hle
    rw [finrank_span_singleton hq] at hz
    have ht := l.finrank_range_add_finrank_ker
    have hu := Submodule.finrank_le l.range
    rw [Module.finrank_self] at hu
    rw [Module.finrank_pi,Fintype.card_fin] at ht
    omega
  obtain ⟨r,hr,hrq⟩ : ∃ r ∈ l.ker, r ∉ K ∙ q := by by_contra! hle;exact hne (fun _ => hle _)
  have h0 (T) (ht : T ∈ S) : A T *ᵥ r ∈ K ∙ q := by
    have he : bracket q (A U *ᵥ r) a = 0 := hr
    simpa only [he,zero_div,zero_smul,sub_zero] using hp r T ht
  let P := K ∙ q ⊔ K ∙ r
  have hq' : q ∈ P := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hr' : r ∈ P := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  obtain ⟨Z,hZ,hzr⟩ := hi.nonzero hd hq ha r hrq
  have pull (u : Col K) (hu : u ∈ P) (huq : u ∉ K ∙ q)
      (he : ∀ T ∈ S, A T *ᵥ u = A T *ᵥ r) (T) (hT : T ∈ S) : B T *ᵥ u ∈ P := by
    have hu0 : u ≠ 0 := fun e => huq (by rw [e];exact Submodule.zero_mem _)
    have hx : ¬ ScalarAt S u (fun V => A V *ᵥ u) := by
      intro hc
      have hh : A Z *ᵥ u ∈ K ∙ u := hc Z hZ
      rw [he Z hZ] at hh
      obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp hh
      have hcn : c ≠ 0 := by intro hz;rw [hz,zero_smul] at hc';exact hzr hc'.symm
      have hm := (K ∙ q).smul_mem c⁻¹ (h0 Z hZ)
      rw [← hc',inv_smul_smul₀ hcn] at hm
      exact huq hm
    obtain ⟨b,hb'⟩ := linked_factor hu0 (h u) hx
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hb' T hT)
    rw [sub_eq_iff_eq_add.mp hk.symm,he T hT]
    exact P.add_mem (P.smul_mem _ hu) (P.smul_mem _ (Submodule.mem_sup_left (h0 T hT)))
  apply hi.wide hd hq ha r hrq h0
  intro T hT u
  have hB : B T *ᵥ q ∈ P := by
    have h1 := pull r hr' hrq (by intros;rfl) T hT
    have h2 := pull (r+q) (P.add_mem hr' hq') (by
      intro hh;exact hrq (((K ∙ q).add_mem_iff_left (Submodule.mem_span_singleton_self _)).mp hh))
      (by intro X hX;rw [mulVec_add,ha X hX,add_zero]) T hT
    rw [mulVec_add] at h2
    exact (P.add_mem_iff_right h1).mp h2
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hp u T hT)
  rw [sub_eq_iff_eq_add.mp hc.symm]
  exact P.add_mem (P.smul_mem _ hq') (P.smul_mem _ hB)

end R21.W
