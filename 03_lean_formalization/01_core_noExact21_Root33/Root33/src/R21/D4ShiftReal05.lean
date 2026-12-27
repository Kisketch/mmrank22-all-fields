import R21.D4Action05
import R21.D4Small05c
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem vanish_prod_read05 (a b : Vec K) (ha : a ≠ 0)
    (h : ∀ t, (t ⬝ᵥ a)*(t ⬝ᵥ b) = 0) : b = 0 := by
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one a ha
  have hb : u ⬝ᵥ b = 0 := by simpa only [hu,one_mul] using h u
  by_contra hn
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one b hn
  have hv' : v ⬝ᵥ a = 0 := by simpa only [hv,mul_one] using h v
  have hbad : (1 : K) = 0 := by simpa only [add_dotProduct,hu,hv,hb,hv',add_zero,zero_add,one_mul] using h (u+v)
  exact one_ne_zero hbad

theorem mixed_shift05 (P Q D R X Y V : Submodule K (J → K))
    (hR : R = X ⊔ Q) (hV : V = X ⊔ Y)
    (hVP : V ≤ P) (hDP : D ≤ P) (hDQ : D ≤ Q)
    (hx : ∀ x ∈ X, ∀ q ∈ Q, x*q ∈ R)
    (A C : (J → K) →ₗ[K] Vec K) (hAC : ∀ d ∈ D, A d = C d)
    (hA : ∀ v ∈ V, A v = 0) (hC : ∀ q ∈ Q, C q = 0 → q ∈ Y)
    (hr : 2 ≤ finrank K (C.domRestrict D).range)
    (hdiag : ∀ d ∈ P, ∀ q ∈ Q, ∀ d' ∈ P, ∀ q' ∈ Q,
      d*q - d'*q' ∈ R → ∀ t : Vec K,
      (t ⬝ᵥ A d)*(t ⬝ᵥ C q) = (t ⬝ᵥ A d')*(t ⬝ᵥ C q'))
    (x : J → K) (hxm : x ∈ X) :
    ∃ c : K, ∀ q ∈ Q, (x-c • (1 : J → K))*q ∈ V := by
  have hyv : Y ≤ V := le_sup_right.trans hV.ge
  have hxv : X ≤ V := le_sup_left.trans hV.ge
  obtain ⟨σ,hσ⟩ := d4Split05_exists_section Q X R (by rw [hR,sup_comm])
  let U : D →ₗ[K] R := ((LinearMap.mulLeft K x).domRestrict D).codRestrict R
    (fun d => hx x hxm _ (hDQ d.property))
  let L := σ.comp U
  have hz (d : D) : x*d.val - (L d).val ∈ X := hσ (U d)
  have hcross (d f : D) : f.val * (L d).val - d.val * (L f).val ∈ R := by
    have h1 := hx _ (hz d) _ (hDQ f.property)
    have h2 := hx _ (hz f) _ (hDQ d.property)
    rw [sub_mul,mul_comm (L d).val] at h1
    rw [sub_mul,mul_comm (L f).val,mul_right_comm x] at h2
    simpa only [sub_sub_sub_cancel_left] using R.sub_mem h2 h1
  obtain ⟨c,hc'⟩ := common_scalar (C.domRestrict D) ((C.domRestrict Q).comp L) hr (by
    intro d f t
    have h0 := hdiag _ (hDP f.property) _ (L d).property _ (hDP d.property)
      _ (L f).property (hcross d f) t
    rw [hAC _ f.property,hAC _ d.property,mul_comm,mul_comm (t ⬝ᵥ C d.val)] at h0
    exact h0)
  have hc (d) (hd : d ∈ D) : (x - c • (1 : J → K))*d ∈ V := by
    let w : D := ⟨d,hd⟩
    have h0 : (L w).val - c • d ∈ Y := hC _ (Q.sub_mem (L w).property (Q.smul_mem c (hDQ hd)))
      (by rw [map_sub,map_smul]; exact sub_eq_zero.mpr (hc' w))
    have h1 : x*d - (L w).val ∈ X := hz w
    rw [sub_mul,smul_mul_assoc,one_mul]
    simpa only [sub_add_sub_cancel] using V.add_mem (hxv h1) (hyv h0)
  have hne : (C.domRestrict D).range ≠ ⊥ := by
    intro h;rw [h,finrank_bot] at hr;omega
  obtain ⟨_,⟨d,rfl⟩,hd⟩ := (C.domRestrict D).range.ne_bot_iff.mp hne
  have hda : A d.val ≠ 0 := by rw [hAC _ d.property]; exact hd
  let u := x - c • (1 : J → K)
  refine ⟨c,?_⟩
  intro q hq
  have hQR : Q ≤ R := le_sup_right.trans hR.ge
  have huq : u*q ∈ R := by
    unfold u
    rw [sub_mul,smul_mul_assoc,one_mul]
    exact R.sub_mem (hx x hxm q hq) (R.smul_mem c (hQR hq))
  rw [hR] at huq
  obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp huq
  have hud : u*d.val ∈ V := hc _ d.property
  have heq : (u*d.val)*q - d.val*w ∈ R := by
    rw [mul_comm u d.val, mul_assoc, ← he,mul_add,add_sub_cancel_right,mul_comm]
    exact hx z hz d.val (hDQ d.property)
  have hw0 : C w = 0 := by
    apply vanish_prod_read05 _ _ hda
    intro t
    have ht := hdiag _ (hVP hud) _ hq _ (hDP d.property) _ hw heq t
    rw [hA _ hud,dotProduct_zero,zero_mul] at ht
    exact ht.symm
  change u*q ∈ V
  rw [← he]
  exact V.add_mem (hxv hz) (hyv (hC w hw hw0))

#print axioms mixed_shift05
end Kernel21.D0
