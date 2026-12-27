import R21.D0SingleCore

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem two_shared (P Q R X Y : Submodule K (J → K)) (y t : J → K)
    (hJ : Fintype.card J = 11) (hq : finrank K Q = 5) (hr : finrank K R = 6)
     (hY : finrank K Y = 2)
    (hYQ : Y ≤ Q) (hX : X * Q ≤ R)
    (hyQ : y ∈ Q) (htQ : t ∈ Q) (htY : t ∉ Y)
    (hy : ∀ u ∈ Y, y * u ∈ R) (ht : ∀ v ∈ Y, t * v ∈ R)
    (hP : P = K ∙ t ⊔ (K ∙ y ⊔ X)) (hg : R ⊔ P * Q = ⊤)
    (a b : J → K) (ha : a ∈ Q) (hb : b ∈ Q) (h : y * a + t * b ∈ R) :
    ∃ c : K, a - c • t ∈ Y ∧ b + c • y ∈ Y := by
  classical
  let f : (J → K) × (J → K) →ₗ[K] ((J → K) ⧸ R) :=
    R.mkQ.comp ((LinearMap.mulLeft K y).coprod (LinearMap.mulLeft K t))
  let A := Q.prod Q
  let D := Y.prod Y
  let z := (t,-y)
  let B := K ∙ z ⊔ D
  have eq (u v : J → K) : f (u,v) = R.mkQ (y*u + t*v) := rfl
  have hBA : B ≤ A := by
    apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨htQ,Q.neg_mem hyQ⟩
    · exact fun _ h => ⟨hYQ h.1,hYQ h.2⟩
  have h0 : B ≤ f.ker := by
    apply sup_le
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      unfold z
      rw [eq, mul_neg, mul_comm t y, add_neg_cancel, map_zero]
    · rintro ⟨u,v⟩ h
      rw [LinearMap.mem_ker, eq]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (R.add_mem (hy _ h.1) (ht _ h.2))
  have hs : A.map f = ⊤ := by
    have hm : R ≤ (A.map f).comap R.mkQ := by
      intro z hz
      change R.mkQ z ∈ A.map f
      rw [show R.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
      exact Submodule.zero_mem _
    have hl : ⊤ ≤ (A.map f).comap R.mkQ := by
      rw [← hg]
      apply sup_le hm
      apply Submodule.mul_le.mpr
      intro p hp q hq'
      rw [hP] at hp
      obtain ⟨t',ht',w,hw',rfl⟩ := Submodule.mem_sup.mp hp
      obtain ⟨y',hy',x,hx,rfl⟩ := Submodule.mem_sup.mp hw'
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht'
      obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hy'
      change R.mkQ _ ∈ A.map f
      rw [add_mul, add_mul, ← add_assoc, map_add]
      apply Submodule.add_mem
      · refine ⟨(d • q,c • q), ⟨Q.smul_mem _ hq', Q.smul_mem _ hq'⟩, ?_⟩
        rw [eq, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, add_comm]
      · exact hm (hX (Submodule.mul_mem_mul hx hq'))
    apply top_unique
    intro z _
    obtain ⟨v,rfl⟩ := R.mkQ_surjective z
    exact hl (Submodule.mem_top (x := v))
  have hh := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq A,
    Submodule.map_comap_subtype, hs, finrank_top] at hh
  have hm := R.finrank_quotient_add_finrank
  rw [Module.finrank_pi,hJ,hr] at hm
  have hA : finrank K A = 10 := by
    unfold A
    rw [prod_dimension, hq]
  have hB : finrank K B = 5 := by
    unfold B
    have hn : z ∉ D := fun h => htY h.1
    rw [line_sum D hn]
    unfold D
    rw [prod_dimension, hY]
  have heq : B = A ⊓ f.ker :=
    Submodule.eq_of_le_of_finrank_eq (le_inf hBA h0) (by omega)
  have hav : (a,b) ∈ A ⊓ f.ker := by
    refine ⟨⟨ha,hb⟩, ?_⟩
    change f (a,b) = 0
    rw [eq]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  rw [← heq] at hav
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hav
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h1 : c • t + w.1 = a := congrArg Prod.fst he
  have h2 : c • (-y) + w.2 = b := congrArg Prod.snd he
  refine ⟨c,?_,?_⟩
  · rw [← h1,add_sub_cancel_left]
    exact hw.1
  · rw [← h2,smul_neg,add_comm (-(c • y)),add_assoc,neg_add_cancel,add_zero]
    exact hw.2

end Kernel21.D0