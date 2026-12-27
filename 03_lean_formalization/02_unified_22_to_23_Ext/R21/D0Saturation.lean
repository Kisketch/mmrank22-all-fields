import R21.D0SingleD4

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem prod_dimension (P Q : Submodule K (J → K)) :
    finrank K (P.prod Q) = finrank K P + finrank K Q := by
  let e : P.prod Q ≃ₗ[K] P × Q :=
    { toFun := fun w => (⟨w.val.1,w.property.1⟩, ⟨w.val.2,w.property.2⟩)
      invFun := fun v => ⟨(v.1.val,v.2.val),v.1.property,v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

theorem saturated_pair (P Q R X Y W : Submodule K (J → K)) (y t : J → K)
    (hJ : Fintype.card J = 11) (hq : finrank K Q = 5) (hr : finrank K R = 6)
    (hw : finrank K W = 3) (hY : finrank K Y = 2)
    (hWQ : W ≤ Q) (hYQ : Y ≤ Q) (hX : X * Q ≤ R)
    (hy : ∀ u ∈ W, y * u ∈ R) (ht : ∀ v ∈ Y, t * v ∈ R)
    (hP : P = K ∙ t ⊔ (K ∙ y ⊔ X)) (hg : R ⊔ P * Q = ⊤)
    (a b : J → K) (ha : a ∈ Q) (hb : b ∈ Q) (h : y * a + t * b ∈ R) :
    a ∈ W ∧ b ∈ Y := by
  classical
  let f : (J → K) × (J → K) →ₗ[K] ((J → K) ⧸ R) :=
    R.mkQ.comp ((LinearMap.mulLeft K y).coprod (LinearMap.mulLeft K t))
  let A := Q.prod Q
  let B := W.prod Y
  have eq (u v : J → K) : f (u,v) = R.mkQ (y*u + t*v) := rfl
  have hBA : B ≤ A := fun _ h => ⟨hWQ h.1,hYQ h.2⟩
  have h0 : B ≤ f.ker := by
    rintro ⟨u,v⟩ h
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
    rw [prod_dimension, hw, hY]
  have heq : B = A ⊓ f.ker :=
    Submodule.eq_of_le_of_finrank_eq (le_inf hBA h0) (by omega)
  have hav : (a,b) ∈ A ⊓ f.ker := by
    refine ⟨⟨ha,hb⟩, ?_⟩
    change f (a,b) = 0
    rw [eq]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  rw [← heq] at hav
  exact hav

end Kernel21.D0