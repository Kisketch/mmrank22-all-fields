import R21.D333Large
import R21.D333SquareBound
import R21.D333Restrict
import R21.D333Level2
import R21.D333Scalar2
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0

theorem five_abstract {K J : Type*} [Field K] [Fintype J] [Nonempty J]
    (P R X : Submodule K (J → K)) (hP : finrank K P = 5)
    (hR : finrank K R = 6) (hX : finrank K X = 2)
    (hPR : P ≤ R) (hXP : X ≤ P) (hone : (1 : J → K) ∈ X)
    (hgen : R ⊔ P*P = ⊤) (hprod : ∀ f ∈ X, ∀ w ∈ P, f*w ∈ R)
    (hmin : ∀ w ∈ X, w ≠ 0 → 5 ≤ {j | w j ≠ 0}.ncard)
    (A : P →ₗ[K] Vec K) (hker : ∀ u : P, A u = 0 → u.val ∈ X)
    (hdiag : ∀ u v w z : P, u.val*v.val = w.val*z.val → ∀ t : Vec K,
      (t ⬝ᵥ A u)*(t ⬝ᵥ A v) = (t ⬝ᵥ A w)*(t ⬝ᵥ A z)) : False := by
  have hn : ¬ X ≤ K ∙ (1 : J → K) := by
    intro h
    have := Submodule.finrank_mono h
    rw [hX,finrank_span_singleton (one_ne_zero : (1 : J → K) ≠ 0)] at this
    omega
  obtain ⟨f,hf,hf'⟩ := Set.not_subset.mp hn
  have hx : X = Submodule.span K ({(1 : J → K),f} : Set (J → K)) := by
    have hle : Submodule.span K ({(1 : J → K),f} : Set (J → K)) ≤ X :=
      Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hone,Set.singleton_subset_iff.mpr hf⟩)
    have hlt : K ∙ (1 : J → K) < Submodule.span K ({(1 : J → K),f} : Set (J → K)) := by
      apply lt_of_le_of_ne (Submodule.span_mono (by simp))
      exact fun he => hf' (he.symm ▸ (show f ∈ Submodule.span K ({(1 : J → K),f} : Set (J → K))
        from Submodule.subset_span (by simp)))
    have ht := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton (one_ne_zero : (1 : J → K) ≠ 0)] at ht
    exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  let L := P ⊓ P.comap (LinearMap.mulLeft K f)
  have hl : 4 ≤ finrank K L := finrank_inf_comap_mulLeft_ge_four P R f hP hR hPR (hprod f hf)
  let a : L →ₗ[K] P := Submodule.inclusion inf_le_left
  let b : L →ₗ[K] P := {
    toFun := fun w => ⟨f*w.val,w.property.2⟩
    map_add' := fun u v => Subtype.ext (mul_add f u.val v.val)
    map_smul' := fun c u => Subtype.ext (mul_smul_comm c f u.val) }
  have hle : (A.comp a).ker.map L.subtype ≤ X := by
    rintro _ ⟨u,hu,rfl⟩
    exact hker (a u) hu
  have hk := Submodule.finrank_mono hle
  rw [Submodule.finrank_map_subtype_eq,hX] at hk
  have hd := (A.comp a).finrank_range_add_finrank_ker
  have hlow : 2 ≤ finrank K (A.comp a).range := by omega
  obtain ⟨c,hc⟩ := common_scalar (A.comp a) (A.comp b) hlow
    (fun u v => hdiag (b u) (a v) (b v) (a u) (by
      change (f*u.val)*v.val = (f*v.val)*u.val
      exact mul_right_comm f u.val v.val))
  have hc' (w) (hw : w ∈ L) : (f - c • (1 : J → K))*w ∈ X := by
    let u : L := ⟨w,hw⟩
    have hh := hker (b u - c • a u) (by rw [map_sub,map_smul]; exact sub_eq_zero.mpr (hc u))
    rw [sub_mul,smul_mul_assoc,one_mul]
    exact hh
  obtain ⟨_,hconst⟩ := level_linear f L c hl (by rw [← hx]; exact hc')
  let s := {j | f j ≠ c}
  have hcst : ∀ w ∈ L, ∃ k : K, ∀ i ∈ s, w i = k := hconst
  have hr := restrictWord_finrank_add_le K s (show L ≤ R from inf_le_left.trans hPR) hcst
  have h4 := square_restriction P R hPR (hXP hone) hgen s (restrictWord K s)
    (fun _ _ => rfl) (restrictWord_finrank_le_two K s inf_le_left hl hP hcst) (by omega)
  have hfn : f - c • (1 : J → K) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hf' (Submodule.mem_span_singleton.mpr ⟨c,h.symm⟩))
  have h5 := hmin _ (X.sub_mem hf (X.smul_mem c hone)) hfn
  have he : {j | (f - c • (1 : J → K)) j ≠ 0} = s := by
    ext j; simp [s,sub_eq_zero]
  rw [he] at h5
  omega

#print axioms five_abstract
end Kernel21.D0
