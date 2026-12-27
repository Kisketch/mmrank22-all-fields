import R21.EXWide
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)} {A B : Box K →ₗ[K] Box K} {q : Col K}

theorem no_ray {x y : Col K} (hx : x ∉ K ∙ y) {a b : K}
    (he : a • x = b • y) : a = 0 := by
  by_contra hn
  apply hx
  apply Submodule.mem_span_singleton.mpr
  exact ⟨a⁻¹*b,by rw [← smul_smul,← he,inv_smul_smul₀ hn]⟩

theorem Coupled.compare (h : Coupled S A B) (q : Col K) (hq : q ≠ 0)
    (ha : ∀ T ∈ S, A T *ᵥ q = 0) (l : Box K → K)
    (hl : ∀ T ∈ S, B T *ᵥ q = l T • q) (x : Col K) (Z : Box K) (hz : Z ∈ S)
    (ho : A Z *ᵥ x ∉ (K ∙ q ⊔ K ∙ x : Submodule K (Col K))) :
    ∃ c : K, ∀ T ∈ S, B T *ᵥ x = c • (A T *ᵥ x) + l T • x := by
  let P := K ∙ q ⊔ K ∙ x
  have hq' : q ∈ P := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hx' : x ∈ P := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hx : x ∉ K ∙ q := by
    intro hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ho (by rw [mulVec_smul,ha _ hz,smul_zero];exact Submodule.zero_mem _)
  have get (v : Col K) (hv : v ∈ P) (he : A Z *ᵥ v = A Z *ᵥ x) :
      ∃ c : K, ∀ T ∈ S, B T *ᵥ v - c • (A T *ᵥ v) ∈ K ∙ v := by
    have h0 : v ≠ 0 := by
      intro e
      exact ho (by rw [← he,e,mulVec_zero];exact Submodule.zero_mem _)
    apply linked_factor h0 (h v)
    intro hn
    have hh : A Z *ᵥ v ∈ K ∙ v := hn Z hz
    rw [he] at hh
    exact ho ((Submodule.span_singleton_le_iff_mem v P).mpr hv hh)
  obtain ⟨a,h1⟩ := get x hx' rfl
  obtain ⟨b,h2⟩ := get (x+q) (P.add_mem hx' hq') (by rw [mulVec_add,ha Z hz,add_zero])
  have he (T) (ht : T ∈ S) : ∃ u v : K,
      (a-b) • (A T *ᵥ x) = (v-u) • x + (v-l T) • q ∧
      B T *ᵥ x = a • (A T *ᵥ x) + u • x := by
    obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp (h1 T ht)
    obtain ⟨v,hv⟩ := Submodule.mem_span_singleton.mp (h2 T ht)
    rw [mulVec_add,mulVec_add,hl T ht,ha T ht,add_zero,smul_add] at hv
    have heq := sub_eq_iff_eq_add.mp hu.symm
    rw [heq] at hv
    refine ⟨u,v,?_,by rw [heq,add_comm]⟩
    rw [sub_smul,sub_smul,sub_smul]
    have hh := congrArg (fun r : Col K => r - u • x - l T • q) hv.symm
    convert hh using 1 <;> abel
  have hab : a = b := by
    obtain ⟨u,v,he',_⟩ := he Z hz
    have hh : (a-b) • (A Z *ᵥ x) ∈ P := by
      rw [he']
      exact P.add_mem (P.smul_mem _ hx') (P.smul_mem _ hq')
    by_contra hn
    exact ho (by simpa [smul_smul,sub_ne_zero.mpr hn] using P.smul_mem (a-b)⁻¹ hh)
  subst b
  refine ⟨a,?_⟩
  intro T ht
  obtain ⟨u,v,hz',he'⟩ := he T ht
  rw [sub_self,zero_smul] at hz'
  have h0 : (v-u) • x = (-(v-l T)) • q := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hz'.symm
  have hvu := sub_eq_zero.mp (no_ray hx h0)
  rw [hvu,sub_self,zero_smul,zero_add] at hz'
  have hul := sub_eq_zero.mp ((smul_eq_zero.mp hz'.symm).resolve_right hq)
  exact hul ▸ he'

end R21.W
