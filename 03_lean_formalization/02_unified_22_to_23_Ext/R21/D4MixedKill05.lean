import R21.D4ShiftReal05
import R21.D4Level05
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem mixed_contradiction05 (P Q D R X Y : Submodule K (J → K))
    (hD : finrank K D = 4) (hQ : finrank K Q = 5) (hR : finrank K R = 6)
    (hX : finrank K X = 2) (hY : finrank K Y = 2) (hV : finrank K ↥(X ⊔ Y) = 3)
    (hx1 : (1 : J → K) ∈ X) (hy1 : (1 : J → K) ∈ Y)
    (hP : P = D ⊔ X) (hPQ : P ⊔ Q = R) (hdq : D ≤ Q) (hyp : Y ≤ P) (hyq : Y ≤ Q)
    (hx : ∀ x ∈ X, ∀ q ∈ Q, x*q ∈ R) (hy : ∀ y ∈ Y, ∀ p ∈ P, p*y ∈ R)
    (htop : R ⊔ P*Q = ⊤)
    (A C : (J → K) →ₗ[K] Vec K) (hAC : ∀ d ∈ D, A d = C d)
    (hA : ∀ w ∈ X, A w = 0) (hC : ∀ q ∈ Q, C q = 0 ↔ q ∈ Y)
    (hdiag : ∀ d ∈ P, ∀ q ∈ Q, ∀ d' ∈ P, ∀ q' ∈ Q,
      d*q - d'*q' ∈ R → ∀ t : Vec K,
      (t ⬝ᵥ A d)*(t ⬝ᵥ C q) = (t ⬝ᵥ A d')*(t ⬝ᵥ C q'))
    (h4 : ∀ w ∈ X, w ≠ 0 → 4 ≤ {i | w i ≠ 0}.ncard)
    (h6 : ∀ w ∈ X, ∀ z ∈ Y, w ≠ 0 → z ≠ 0 → (∀ c : K, c • z ≠ w) →
      6 ≤ {i | w i ≠ 0 ∨ z i ≠ 0}.ncard)
    (hYD : Y ≤ D) : False := by
  let V := X ⊔ Y
  have hdp : D ≤ P := le_sup_left.trans hP.ge
  have hxp : X ≤ P := le_sup_right.trans hP.ge
  have hxs : R = X ⊔ Q := by
    rw [← hPQ,hP,sup_comm D X,sup_assoc,sup_eq_right.mpr hdq]
  have hVP : V ≤ P := sup_le hxp hyp
  have hAv : ∀ w ∈ V, A w = 0 := by
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add,hA a ha,hAC _ (hYD hb),(hC b (hyq hb)).mpr hb,add_zero]
  have hkr : (C.domRestrict D).ker.map D.subtype ≤ Y := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hC _ (hdq u.property)).mp hu
  have hkle := Submodule.finrank_mono hkr
  rw [Submodule.finrank_map_subtype_eq D,hY] at hkle
  have hr : 2 ≤ finrank K (C.domRestrict D).range := by
    have := (C.domRestrict D).finrank_range_add_finrank_ker
    omega
  have hn : ¬ X ≤ Y := by
    intro h
    rw [sup_eq_right.mpr h,hY] at hV
    omega
  obtain ⟨x,hx',hny⟩ := Set.not_subset.mp hn
  obtain ⟨c,hc⟩ := mixed_shift05 P Q D R X Y V hxs rfl hVP hdp hdq hx A C hAC hAv
    (fun q hq => (hC q hq).mp) hr hdiag x hx'
  let u := x - c • (1 : J → K)
  have hum : u ∈ X := X.sub_mem hx' (X.smul_mem c hx1)
  have hu : u ∉ Y := fun h => hny (by simpa [u] using Y.add_mem h (Y.smul_mem c hy1))
  have hun : u ≠ 0 := fun h => hu (h.symm ▸ Y.zero_mem)
  have htot : R ⊔ D * Q = ⊤ := by
    apply top_unique
    rw [← htop]
    refine sup_le le_sup_left (Submodule.mul_le.mpr ?_)
    intro w hw q hq
    rw [hP] at hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    rw [add_mul]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mul_mem_mul ha hq))
      (Submodule.mem_sup_left (hx b hb q hq))
  obtain ⟨hl,he⟩ := level_restrict_finrank_le_two u Q V Y hQ hV hY le_sup_right
    (Submodule.mem_sup_right hy1) hc
  let s := {i | u i ≠ 0}
  obtain ⟨hh,hh'⟩ := small_support_restriction X Y Q R D hX hQ hR hY hx1 (hyq hy1)
    hxs hdq htot u (pencilWord05 K s) (fun _ _ => rfl) hl
  have h4' := h4 u hum hun
  have hn1 : ¬ finrank K (Q.map (pencilWord05 K {i | u i ≠ 0})) ≤ 1 :=
    fun h => (by have := hh' h; omega)
  obtain ⟨z,hz,hzn,hzero⟩ := he (by omega)
  have hbig := h6 u hum z hz hun hzn (fun a ha => hu (ha ▸ Y.smul_mem a hz))
  have hsub : {i | u i ≠ 0 ∨ z i ≠ 0} ⊆ {i | u i ≠ 0} := by
    rintro i (h|h)
    · exact h
    exact Classical.byContradiction (fun hn => h (hzero i hn))
  exact (by have := hbig.trans (Set.ncard_le_ncard hsub); omega)

#print axioms mixed_contradiction05
end Kernel21.D0
