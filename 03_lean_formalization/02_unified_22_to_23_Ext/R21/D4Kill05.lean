import R21.D4Action05
import R21.D4Span05
import R21.D4Square05
import R21.D4Res05
import R21.D4Generic05b
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0
variable {K J : Type*} [Field K] [Infinite K] [Fintype J]

theorem two_shift_contradiction (D R X Y : Submodule K (J → K))
    (hd : finrank K D = 4) (hr : finrank K R = 6)
    (hx : finrank K X = 2) (hy : finrank K Y = 2)
    (hi : finrank K ↥(X ⊓ Y) = 1)
    (hu : (1 : J → K) ∈ X) (hv : (1 : J → K) ∈ Y) (hone : (1 : J → K) ∈ D)
    (hs : D ⊔ (X ⊔ Y) = R)
    (hm : ∀ d ∈ D, ∀ v ∈ X ⊔ Y, d*v ∈ R)
    (htop : R ⊔ D * D = ⊤)
    (hmin : ∀ w ∈ X, ∀ z ∈ Y, w ≠ 0 → z ≠ 0 → (∀ c : K, c • z ≠ w) →
      6 ≤ {i | w i ≠ 0 ∨ z i ≠ 0}.ncard)
    (A : D →ₗ[K] Vec K) (hker : ∀ w : D, A w = 0 → w.val ∈ X)
    (hdiag : ∀ u v w z : D, u.val*v.val - w.val*z.val ∈ R → ∀ t : Vec K,
        (t ⬝ᵥ A u)*(t ⬝ᵥ A v) = (t ⬝ᵥ A w)*(t ⬝ᵥ A z)) : False := by
  let V := X ⊔ Y
  have hV : finrank K V = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq X Y
    unfold V; omega
  have hle : D ≤ R := le_sup_left.trans hs.le
  have hk : A.ker.map D.subtype ≤ X := by
    rintro _ ⟨w,hw,rfl⟩
    exact hker w hw
  have hb := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq,hx] at hb
  have har : 2 ≤ finrank K A.range := by
    have h := A.finrank_range_add_finrank_ker
    omega
  have hact := d4_action_scalar D V R hs hm A har
    (fun w hw => Submodule.mem_sup_left (hker w hw)) hdiag
  have h1 : ¬ X ≤ Y := by
    intro h
    rw [inf_eq_left.mpr h,hx] at hi
    omega
  have h2 : ¬ Y ≤ X := by
    intro h
    rw [inf_eq_right.mpr h,hy] at hi
    omega
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp h1
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp h2
  obtain ⟨c,hc⟩ := hact a (Submodule.mem_sup_left ha)
  obtain ⟨d,hd'⟩ := hact b (Submodule.mem_sup_right hb)
  let u := a - c • (1 : J → K)
  let v := b - d • (1 : J → K)
  have hum : u ∈ X := X.sub_mem ha (X.smul_mem c hu)
  have hvm : v ∈ Y := Y.sub_mem hb (Y.smul_mem d hv)
  have hnu : u ∉ Y := fun h => ha' (by simpa [u] using Y.add_mem h (Y.smul_mem c hv))
  have hnv : v ∉ X := fun h => hb' (by simpa [v] using X.add_mem h (X.smul_mem d hu))
  have h6 := hmin u hum v hvm (fun h => hnu (h.symm ▸ Y.zero_mem))
    (fun h => hnv (h.symm ▸ X.zero_mem)) (fun t h => hnu (h ▸ Y.smul_mem t hvm))
  let S := {i | u i ≠ 0 ∨ v i ≠ 0}
  have hlim := pencil_restrict_finrank_le_two u v D V hd hV (Submodule.mem_sup_left hu)
    hc hd' (pencil_union_support u v)
  have hR := rank_map_codim D R hle (pencilWord05 K S)
  have hle4 : finrank K (R.map (pencilWord05 K S)) ≤ 4 := by
    change finrank K (D.map (pencilWord05 K S)) ≤ 2 at hlim
    omega
  have h5 := square_restriction_le_five D R hle hone htop S (pencilWord05 K S)
    (fun _ _ => rfl) hlim hle4
  change 6 ≤ S.ncard at h6
  omega

#print axioms two_shift_contradiction
end Kernel21.D0
