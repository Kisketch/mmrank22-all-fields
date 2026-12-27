import R21.EXCompare
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)} {A B : Box K →ₗ[K] Box K} {q : Col K}

theorem two_good [Infinite K] (F : K → K) (hf : Poly F) (h0 : F 0 ≠ 0) :
    ∃ k l : K, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ F k ≠ 0 ∧ F l ≠ 0 := by
  obtain ⟨k,hk,hk'⟩ : ∃ k, k ≠ 0 ∧ F k ≠ 0 := by
    by_contra! hn
    exact h0 (zero_except_zero hn hf)
  let G := fun t => F t * (k-t)
  have hg : Poly G := hf.mul ((poly_const k).sub (poly_id K))
  obtain ⟨l,hl,hl'⟩ : ∃ l, l ≠ 0 ∧ G l ≠ 0 := by
    by_contra! hn
    have h := zero_except_zero hn hg
    exact mul_ne_zero h0 hk (by simpa [G] using h)
  exact ⟨k,l,hk,hl,sub_ne_zero.mp (mul_ne_zero_iff.mp hl').2,hk',(mul_ne_zero_iff.mp hl').1⟩

theorem perturb [Infinite K] (Z : Box K) (r q s : Col K) (hr : r ∉ K ∙ q)
    (hn : Z *ᵥ r ∉ (K ∙ q ⊔ K ∙ r : Submodule K (Col K))) :
    ∃ k l : K, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧
      Z *ᵥ (r + k • s) ∉ (K ∙ q ⊔ K ∙ (r + k • s) : Submodule K (Col K)) ∧
      Z *ᵥ (r + l • s) ∉ (K ∙ q ⊔ K ∙ (r + l • s) : Submodule K (Col K)) := by
  obtain ⟨a,ha,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨b,hb,hker'⟩ := Submodule.exists_le_ker_of_notMem hr
  let u := fun k : K => r + k • s
  let F := fun k : K => a (Z *ᵥ u k) * b (u k) - b (Z *ᵥ u k) * a (u k)
  have hf : Poly F := by
    unfold F u
    simp only [mulVec_add,mulVec_smul,map_add,map_smul,smul_eq_mul]
    repeat' first | apply poly_id | apply poly_const | apply Poly.add | apply Poly.sub | apply Poly.mul
  have har : a r = 0 := hker (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hz : F 0 ≠ 0 := by simpa [F,u,har] using mul_ne_zero ha hb
  have he (k) (hk : F k ≠ 0) : Z *ᵥ u k ∉ (K ∙ q ⊔ K ∙ u k : Submodule K (Col K)) := by
    intro h
    obtain ⟨x,hx,y,hy,hh⟩ := Submodule.mem_sup.mp h
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hax : a x = 0 := hker (Submodule.mem_sup_left hx)
    have hbx : b x = 0 := hker' hx
    apply hk
    unfold F
    rw [← hh,map_add a x,map_add b x,map_smul a t,map_smul b t,hax,hbx,zero_add,zero_add,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨k,l,hk,hl,hkl,h1,h2⟩ := two_good F hf hz
  exact ⟨k,l,hk,hl,hkl,he k h1,he l h2⟩

theorem Coupled.transfer [Infinite K] (h : Coupled S A B) (hd : finrank K S = 4) (hi : Detect S A)
    (hq : q ≠ 0) (ha : ∀ T ∈ S, A T *ᵥ q = 0) (m : Box K → K)
    (hm : ∀ T ∈ S, B T *ᵥ q = m T • q) :
    ∃ c : K, ∀ T ∈ S, B T = c • A T + m T • (1 : Box K) := by
  obtain ⟨r,Z,hz,ho⟩ := hi.outside hd hq ha
  have hr : r ∉ K ∙ q := by
    intro hh
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hh
    exact ho (by rw [mulVec_smul,ha _ hz,smul_zero];exact Submodule.zero_mem _)
  obtain ⟨c,hc⟩ := h.compare q hq ha m hm r Z hz ho
  refine ⟨c,?_⟩
  intro T ht
  let D := fun X => B X - (c • A X + m X • (1 : Box K))
  have hq' (X) (hX : X ∈ S) : D X *ᵥ q = 0 := by
    unfold D
    rw [sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,ha _ hX,smul_zero,
      zero_add,hm _ hX,sub_self]
  have hr' (X) (hX : X ∈ S) : D X *ᵥ r = 0 := by
    unfold D
    rw [sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,hc _ hX,sub_self]
  obtain ⟨s,hout,hs⟩ := more_cols q r hq hr
  apply sub_eq_zero.mp
  apply hs _ (hq' T ht) (hr' T ht)
  change D T *ᵥ s = 0
  by_contra hn
  obtain ⟨k,l,hk,hl,hkl,h1,h2⟩ := perturb (A Z) r q s hr ho
  have get (a : K) (han : a ≠ 0)
      (hag : A Z *ᵥ (r + a • s) ∉ (K ∙ q ⊔ K ∙ (r + a • s) : Submodule K (Col K))) :
      ∃ b : K, ∀ X ∈ S, A X *ᵥ (r+a • s) = b • (D X *ᵥ s) := by
    obtain ⟨b,hb⟩ := h.compare q hq ha m hm _ Z hz hag
    have he (X) (hX : X ∈ S) : a • (D X *ᵥ s) = (b-c) • (A X *ᵥ (r+a • s)) := by
      calc
        _ = D X *ᵥ (r+a • s) := by rw [mulVec_add,mulVec_smul,hr' X hX,zero_add]
        _ = _ := by
          unfold D
          rw [sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,hb _ hX,sub_smul]
          abel
    have hne : b-c ≠ 0 := by
      intro heq
      have hh := he T ht
      rw [heq,zero_smul] at hh
      exact hn ((smul_eq_zero.mp hh).resolve_left han)
    exact ⟨(b-c)⁻¹*a,fun X hX => by rw [← smul_smul,he X hX,inv_smul_smul₀ hne]⟩
  obtain ⟨b,hb⟩ := get k hk h1
  obtain ⟨e,he⟩ := get l hl h2
  let W := fun a : K => r+a • s
  let z := e • W k - b • W l
  have hzero (X) (hX : X ∈ S) : A X *ᵥ z = 0 := by
    unfold z W
    rw [mulVec_sub,mulVec_smul,mulVec_smul,hb _ hX,he _ hX,smul_smul,smul_smul,mul_comm,sub_self]
  have hzq : z ∈ K ∙ q := by
    by_contra hn'
    obtain ⟨X,hX,h1'⟩ := hi.nonzero hd hq ha z hn'
    exact h1' (hzero X hX)
  have hdz : D T *ᵥ z = 0 := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hzq
    rw [← ha,mulVec_smul,hq' T ht,smul_zero]
  unfold z W at hdz
  simp only [mulVec_sub,mulVec_smul,mulVec_add,hr' T ht,zero_add,smul_smul,← sub_smul] at hdz
  have hrel := (smul_eq_zero.mp hdz).resolve_right hn
  have heq : (e-b) • r = z := by
    unfold z W
    rw [smul_add,smul_add,smul_smul,smul_smul,sub_eq_zero.mp hrel,sub_smul]
    abel
  have hne : e-b ≠ 0 := by
    intro hh
    have h0 : b = 0 := by
      have hx : b * (k-l) = 0 := by rw [mul_sub];rwa [sub_eq_zero.mp hh] at hrel
      exact (mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr hkl)
    have hb0 := hb Z hz
    rw [h0,zero_smul] at hb0
    exact h1 (by rw [hb0];exact Submodule.zero_mem _)
  rw [← heq] at hzq
  exact hr (by simpa [smul_smul,hne] using (K ∙ q).smul_mem (e-b)⁻¹ hzq)
end R21.W
