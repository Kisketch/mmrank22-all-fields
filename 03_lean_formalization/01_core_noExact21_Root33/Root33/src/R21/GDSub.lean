import R21.GDKernel
set_option autoImplicit false
set_option maxHeartbeats 760000
open Matrix Module
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K]

variable {V W X Y Z : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

theorem large_kernel (F : V →ₗ[K] Y) (G : W →ₗ[K] Y) (P : V →ₗ[K] Z)
    (H : Submodule K Y) (R : W →ₗ[K] K)
    (hF : Function.Injective F) (hFH : F.range ≤ H) (hGH : G.range ≤ H)
    (hd : finrank K H ≤ finrank K V) (hw : 4 ≤ finrank K W)
    (hR : ∀ w, G w = 0 → R w = 0 → w = 0)
    (hP : ∀ v w, F v = G w → P v = 0) : 3 ≤ finrank K P.ker := by
  have he := Submodule.eq_of_le_of_finrank_eq hFH
    (le_antisymm (Submodule.finrank_mono hFH) (by rw [LinearMap.finrank_range_of_inj hF];exact hd))
  have hm : G.range ≤ P.ker.map F := by
    rintro _ ⟨w,rfl⟩
    have hh := hGH (LinearMap.mem_range_self G w)
    rw [← he] at hh
    obtain ⟨v,hv⟩ := hh
    exact ⟨v,hP v w hv,hv⟩
  have hlo : finrank K G.range ≤ finrank K P.ker :=
    (Submodule.finrank_mono hm).trans (Submodule.finrank_map_le F _)
  have hinj : Function.Injective (R.domRestrict G.ker) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (hR _ x.property hx)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hk
  have hh := G.finrank_range_add_finrank_ker
  omega

theorem bound_maps (η : V) (u : Module.Dual K V) (hu : u η = 1) (h3 : finrank K V = 3)
    (S : Submodule K W) (hs : finrank K S ≤ 3)
    (L : Submodule K (V →ₗ[K] W))
    (hL : ∀ f ∈ L, f η = 0 ∧ ∀ t, f t ∈ S) : finrank K L ≤ 6 := by
  let G : L × S →ₗ[K] (V →ₗ[K] S) := {
    toFun v := ((v.1.val.codRestrict S ((hL _ v.1.property).2)) + u.smulRight v.2)
    map_add' := by intros;apply LinearMap.ext;intro t;apply Subtype.ext;simp [smul_add,add_add_add_comm]
    map_smul' := by intros;apply LinearMap.ext;intro t;apply Subtype.ext;simp [smul_add,smul_smul,mul_comm] }
  have hi : Function.Injective G := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨f,v⟩ hz
    have he (t) : f.val t + u t • v.val = 0 := congrArg Subtype.val (DFunLike.congr_fun hz t)
    have hv : v = 0 := by
      apply Subtype.ext
      simpa [(hL _ f.property).1,hu] using he η
    subst v
    have hf : f = 0 := by
      apply Subtype.ext
      exact LinearMap.ext fun t => by simpa using he t
    exact Prod.ext hf rfl
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,Module.finrank_linearMap,h3] at hh
  omega

end R21.GD
