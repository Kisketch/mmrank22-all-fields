import R21.D0Indicator

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K J : Type*} [Field K] [Fintype J]

theorem cut_idem (s : Set J) (v : J → K) :
    coordinateProjection K s (coordinateProjection K s v) = coordinateProjection K s v := by
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem cut_off (s : Set J) (v : J → K) :
    coordinateProjection K sᶜ (coordinateProjection K s v) = 0 := by
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem cut_mul (s : Set J) (v w : J → K) :
    coordinateProjection K s (v * w) = coordinateProjection K s v * coordinateProjection K s w := by
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem level_nonconstant (P Q R : Submodule K (J → K)) (s : Set J)
    (hp : finrank K P = 4) (hr : finrank K R = 6) (hs : 4 ≤ s.ncard)
    (hP : P ≤ R) (hQ : Q ≤ R) (hgen : R ⊔ P * Q = ⊤)
    (hstable : ∀ v ∈ P, coordinateProjection K s v ∈ P) :
    ∃ v ∈ P, coordinateProjection K s v = v ∧ v ∉ K ∙ coordinateProjection K s 1 := by
  classical
  by_contra! hn
  let f := coordinateProjection K s
  have ha (v) (hv : v ∈ P) : f v ∈ K ∙ f 1 := hn _ (hstable v hv) (cut_idem s v)
  have hb : finrank K (P.map f) ≤ 1 := by
    have hl : P.map f ≤ K ∙ f 1 := by rintro _ ⟨v,hv,rfl⟩; exact ha v hv
    have hi := Submodule.finrank_mono hl
    have h0 : f 1 ≠ 0 := by
      obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 by omega)
      intro he
      have h := congrFun he i
      simp [f, hi] at h
    rwa [finrank_span_singleton h0] at hi
  have hcover : ⊤ ≤ (R.map f).comap f := by
    rw [← hgen]
    apply sup_le
    · exact fun v hv => ⟨v,hv,rfl⟩
    · apply Submodule.mul_le.mpr
      intro v hv w hw
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (ha v hv)
      change f (v * w) ∈ R.map f
      refine ⟨c • w, R.smul_mem _ (hQ hw), ?_⟩
      rw [map_smul]
      change c • f w = coordinateProjection K s (v * w)
      rw [cut_mul]
      change c • f w = f v * f w
      rw [← hc, smul_mul_assoc]
      congr 1
      ext i
      by_cases hi : i ∈ s <;> simp [f, hi]
  let L := coordinateSection K (⊤ : Submodule K (J → K)) s
  have hl : L ≤ R.map f := by
    intro w hw
    have h : f w ∈ R.map f := hcover (Submodule.mem_top (x := w))
    rwa [show f w = w from coordinateProjection_eq_self (mem_coordinateSection.mp hw).2] at h
  have hdim : finrank K L = s.ncard := by
    have h := finrank_coordinateSection_add_compl (⊤ : Submodule K (J → K)) s
      (fun _ _ => Submodule.mem_top)
    rw [finrank_top, Module.finrank_pi] at h
    have hc := s.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card] at hc
    have h1 := section_bound (K := K) s
    have h2 := section_bound (K := K) sᶜ
    unfold L
    omega
  have hi := Submodule.finrank_mono hl
  have hh := finrank_range_add_le_of_injective (f.domRestrict R) (Submodule.inclusion hP)
    (Submodule.inclusion_injective hP)
  have he : (f.domRestrict R).comp (Submodule.inclusion hP) = f.domRestrict P := rfl
  rw [he, LinearMap.range_domRestrict, LinearMap.range_domRestrict] at hh
  omega

theorem add_two_vectors (A : Submodule K (J → K)) {u v : J → K}
    (hu : u ∉ A) (hv : v ∉ K ∙ u ⊔ A) :
    finrank K (K ∙ v ⊔ (K ∙ u ⊔ A) : Submodule K (J → K)) = 2 + finrank K A := by
  rw [line_sum _ hv, line_sum _ hu]
  omega

theorem two_products (A P Q R : Submodule K (J → K))
    (ha : finrank K A = 2) (hp : finrank K P = 4) (hq : finrank K Q = 5)
    (hr : finrank K R = 6) (hAP : A ≤ P) (hPQ : P ≤ Q)
    (hL : A * Q ≤ R) (hR : P * A ≤ R)
    (u v : J → K) (hu : u ∈ P) (hv : v ∈ P) (hu' : u ∉ A)
    (hv' : v ∉ K ∙ u ⊔ A) (hz : u * v = 0) :
    finrank K (R ⊔ P * Q : Submodule K (J → K)) ≤ 10 := by
  classical
  have he : K ∙ v ⊔ (K ∙ u ⊔ A) = P := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [sup_le_iff, sup_le_iff, Submodule.span_singleton_le_iff_mem,
        Submodule.span_singleton_le_iff_mem]
      exact ⟨hv, hu, hAP⟩
    · rw [add_two_vectors A hu' hv', hp, ha]
  obtain ⟨w, hw, hw'⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne hPQ (fun h => by rw [h, hq] at hp; omega))
  have he' : K ∙ w ⊔ P = Q := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hw) hPQ
    · rw [line_sum _ hw', hp, hq]
  let S := K ∙ (v*w) ⊔ (K ∙ (u*w) ⊔ (K ∙ (v*v) ⊔ (K ∙ (u*u) ⊔ R)))
  have h0 : R ≤ S := le_sup_right.trans (le_sup_right.trans (le_sup_right.trans le_sup_right))
  have h11 : u*u ∈ S := Submodule.mem_sup_right (Submodule.mem_sup_right
    (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))))
  have h22 : v*v ∈ S := Submodule.mem_sup_right (Submodule.mem_sup_right
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
  have h13 : u*w ∈ S := Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h23 : v*w ∈ S := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have splitP (b) (hb : b ∈ P) : ∃ i j : K, ∃ a ∈ A, b = i • v + (j • u + a) := by
    rw [← he] at hb
    obtain ⟨v', hv', t, ht, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨u', hu', a, ha', rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨i, rfl⟩ := Submodule.mem_span_singleton.mp hv'
    obtain ⟨j, rfl⟩ := Submodule.mem_span_singleton.mp hu'
    exact ⟨i,j,a,ha',rfl⟩
  have support (x) (hx : x ∈ P) (hxv : x*v ∈ S) (hxu : x*u ∈ S) (hxw : x*w ∈ S)
      (b) (hb : b ∈ Q) : x*b ∈ S := by
    rw [← he'] at hb
    obtain ⟨w', hw', b', hb', rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hw'
    obtain ⟨i,j,a,ha',rfl⟩ := splitP b' hb'
    simp only [mul_add, mul_smul_comm]
    exact S.add_mem (S.smul_mem _ hxw) (S.add_mem (S.smul_mem _ hxv)
      (S.add_mem (S.smul_mem _ hxu) (h0 (hR (Submodule.mul_mem_mul hx ha')))))
  have hsub : R ⊔ P * Q ≤ S := by
    apply sup_le h0
    apply Submodule.mul_le.mpr
    intro a ha' b hb'
    obtain ⟨i,j,c,hc,rfl⟩ := splitP a ha'
    simp only [add_mul, smul_mul_assoc]
    have zv : v*u ∈ S := by rw [mul_comm, hz]; exact S.zero_mem
    have zu : u*v ∈ S := by rw [hz]; exact S.zero_mem
    exact S.add_mem (S.smul_mem _ (support v hv h22 zv h23 b hb'))
      (S.add_mem (S.smul_mem _ (support u hu zu h11 h13 b hb'))
        (h0 (hL (Submodule.mul_mem_mul hc hb'))))
  have hh := (Submodule.finrank_mono hsub).trans (one_more _ _)
  have h1 := one_more (K ∙ (v*v) ⊔ (K ∙ (u*u) ⊔ R)) (u*w)
  have h2 := one_more (K ∙ (u*u) ⊔ R) (v*v)
  have h3 := one_more R (u*u)
  omega

end Kernel21.D0