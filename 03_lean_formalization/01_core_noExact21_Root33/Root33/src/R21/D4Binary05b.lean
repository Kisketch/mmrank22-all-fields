import R21.D4TailBase05

set_option autoImplicit false

open Module
open scoped Classical

namespace Kernel21.D0

variable {K J : Type*} [Field K] [Fintype J]

private theorem binarySpanOfNonconstant
    (X : Submodule K (J → K)) (hX : finrank K X = 2)
    (hone : (1 : J → K) ∈ X) {x : J → K} (hx : x ∈ X)
    (hn : x ∉ K ∙ (1 : J → K)) :
    X = Submodule.span K ({(1 : J → K), x} : Set (J → K)) := by
  classical
  have hnonempty : Nonempty J := by
    by_contra h
    have hx0 : x = 0 := funext fun i => (h ⟨i⟩).elim
    exact hn (hx0.symm ▸ (K ∙ (1 : J → K)).zero_mem)
  letI : Nonempty J := hnonempty
  have hle : Submodule.span K ({(1 : J → K), x} : Set (J → K)) ≤ X :=
    Submodule.span_le.mpr (Set.insert_subset_iff.mpr
      ⟨hone, Set.singleton_subset_iff.mpr hx⟩)
  have hlt : K ∙ (1 : J → K) < Submodule.span K ({(1 : J → K), x} : Set (J → K)) := by
    apply lt_of_le_of_ne (Submodule.span_mono (by simp))
    exact fun he => hn (he.symm ▸ (show x ∈ Submodule.span K
      ({(1 : J → K), x} : Set (J → K)) from Submodule.subset_span (by simp)))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton (one_ne_zero : (1 : J → K) ≠ 0)] at hr
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem binary_of_square05
    (X : Submodule K (J → K)) (hX : finrank K X = 2)
    (hone : (1 : J → K) ∈ X) (x : J → K) (hx : x ∈ X)
    (hn : x ∉ K ∙ (1 : J → K)) (hs : x * x ∈ X) :
    ∃ e ∈ X, e ∉ K ∙ (1 : J → K) ∧ (∀ i, e i = 0 ∨ e i = 1) ∧
      X = Submodule.span K ({(1 : J → K), e} : Set (J → K)) := by
  classical
  have hp : ∃ i j, x i ≠ x j := by
    by_contra h
    push_neg at h
    apply hn
    by_cases hj : Nonempty J
    · obtain ⟨i⟩ := hj
      apply Submodule.mem_span_singleton.mpr
      refine ⟨x i, funext fun j => ?_⟩
      simpa using h i j
    · have hx0 : x = 0 := funext fun i => (hj ⟨i⟩).elim
      rw [hx0]
      exact (K ∙ (1 : J → K)).zero_mem
  obtain ⟨i, j, hij⟩ := hp
  have hspan := binarySpanOfNonconstant X hX hone hx hn
  rw [hspan] at hs
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hs
  have hquad (k : J) : x k * x k = a + b * x k := by
    have hk := congrFun hab k
    first
    | simpa using hk
    | simpa using hk.symm
  have hd : x j - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  have hb : b = x i + x j := by
    have hz : (x j - x i) * (x i + x j - b) = 0 := by
      linear_combination hquad j - hquad i
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)).symm
  have hroot (k : J) : x k = x i ∨ x k = x j := by
    have hqi := hquad i
    have hqk := hquad k
    rw [hb] at hqi hqk
    have hz : (x k - x i) * (x k - x j) = 0 := by
      linear_combination hqk - hqi
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  let e : J → K := (x j - x i)⁻¹ • (x - x i • (1 : J → K))
  have he : e ∈ X := X.smul_mem _ (X.sub_mem hx (X.smul_mem _ hone))
  have heval (k : J) : e k = (x j - x i)⁻¹ * (x k - x i) := by
    simp [e]
  have hei : e i = 0 := by rw [heval, sub_self, mul_zero]
  have hej : e j = 1 := by rw [heval, inv_mul_cancel₀ hd]
  have hen : e ∉ K ∙ (1 : J → K) := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hci : c = 0 := by simpa [hei] using congrFun hc i
    have hcj : c = 1 := by simpa [hej] using congrFun hc j
    exact zero_ne_one (hci.symm.trans hcj)
  refine ⟨e, he, hen, ?_, binarySpanOfNonconstant X hX hone he hen⟩
  intro k
  rcases hroot k with h | h
  · exact Or.inl (by rw [heval, h, sub_self, mul_zero])
  · exact Or.inr (by rw [heval, h, inv_mul_cancel₀ hd])

private theorem binaryValues {e : J → K}
    (hn : e ∉ K ∙ (1 : J → K)) (hb : ∀ i, e i = 0 ∨ e i = 1) :
    (∃ i, e i = 0) ∧ (∃ j, e j = 1) := by
  constructor
  · by_contra h
    apply hn
    exact Submodule.mem_span_singleton.mpr ⟨1, by
      funext i
      change (1 : K) * 1 = e i
      rw [one_mul, (hb i).resolve_left (fun hi => h ⟨i, hi⟩)]⟩
  · by_contra h
    apply hn
    exact Submodule.mem_span_singleton.mpr ⟨0, by
      funext i
      change (0 : K) * 1 = e i
      rw [zero_mul, (hb i).resolve_right (fun hi => h ⟨i, hi⟩)]⟩

private theorem orientBinary
    (X : Submodule K (J → K)) (hX : finrank K X = 2)
    (hone : (1 : J → K) ∈ X) {e : J → K} (he : e ∈ X)
    (hn : e ∉ K ∙ (1 : J → K)) (hb : ∀ i, e i = 0 ∨ e i = 1) (t : J) :
    ∃ g ∈ X, g ∉ K ∙ (1 : J → K) ∧ (∀ i, g i = 0 ∨ g i = 1) ∧
      X = Submodule.span K ({(1 : J → K), g} : Set (J → K)) ∧
      ∀ i, (g i = 0 ↔ e i = e t) ∧ (g i = 1 ↔ e i ≠ e t) := by
  classical
  rcases hb t with hz | ho
  · refine ⟨e, he, hn, hb, binarySpanOfNonconstant X hX hone he hn, fun i => ?_⟩
    rw [hz]
    rcases hb i with hi | hi <;> simp [hi]
  · let g : J → K := 1 - e
    have hg : g ∈ X := X.sub_mem hone he
    have hgn : g ∉ K ∙ (1 : J → K) := by
      intro hm
      apply hn
      have h := (K ∙ (1 : J → K)).sub_mem (show (1 : J → K) ∈ K ∙ (1 : J → K) from Submodule.subset_span (by simp)) hm
      simpa [g] using h
    have hgb (i : J) : g i = 0 ∨ g i = 1 := by
      rcases hb i with hi | hi <;> simp [g, hi]
    refine ⟨g, hg, hgn, hgb, binarySpanOfNonconstant X hX hone hg hgn, fun i => ?_⟩
    rw [ho]
    rcases hb i with hi | hi <;> simp [g, hi]

theorem binary_joint05
    (X Y : Submodule K (J → K)) (hX : finrank K X = 2) (hY : finrank K Y = 2)
    (hXY : finrank K ↥(X ⊔ Y) = 3)
    (hx1 : (1 : J → K) ∈ X) (hy1 : (1 : J → K) ∈ Y)
    (hxmul : ∀ u ∈ X, ∀ v ∈ X, u * v ∈ X)
    (hymul : ∀ u ∈ Y, ∀ v ∈ Y, u * v ∈ Y) :
    ∃ e ∈ X, ∃ f ∈ Y,
      e ∉ K ∙ (1 : J → K) ∧ f ∉ K ∙ (1 : J → K) ∧
      (∀ i, e i = 0 ∨ e i = 1) ∧ (∀ i, f i = 0 ∨ f i = 1) ∧
      X = Submodule.span K ({(1 : J → K), e} : Set (J → K)) ∧
      Y = Submodule.span K ({(1 : J → K), f} : Set (J → K)) ∧
      (∃ i, e i = 0 ∧ f i = 0) ∧ (∃ i, e i = 0 ∧ f i = 1) ∧
      (∃ i, e i = 1 ∧ f i = 0) := by
  classical
  have hnonempty : Nonempty J := by
    by_contra h
    have hle : X ≤ ⊥ := by
      intro w _
      change w = 0
      exact funext fun i => (h ⟨i⟩).elim
    have hlow := Submodule.finrank_mono hle
    rw [hX, finrank_bot] at hlow
    omega
  letI : Nonempty J := hnonempty
  have outside (S : Submodule K (J → K)) (hS : finrank K S = 2) :
      ∃ w ∈ S, w ∉ K ∙ (1 : J → K) := by
    apply Set.not_subset.mp
    intro h
    have hr := Submodule.finrank_mono (show S ≤ K ∙ (1 : J → K) from h)
    rw [hS, finrank_span_singleton (one_ne_zero : (1 : J → K) ≠ 0)] at hr
    omega
  obtain ⟨x, hx, hxn⟩ := outside X hX
  obtain ⟨y, hy, hyn⟩ := outside Y hY
  obtain ⟨e, he, hen, heb, _⟩ := binary_of_square05 X hX hx1 x hx hxn (hxmul x hx x hx)
  obtain ⟨f, hf, hfn, hfb, hfs⟩ := binary_of_square05 Y hY hy1 y hy hyn (hymul y hy y hy)
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := binaryValues hen heb
  have hsplit : ∃ a b, e a = e b ∧ f a ≠ f b := by
    by_contra h
    push_neg at h
    have hfexpr : f = f i • (1 : J → K) + (f j - f i) • e := by
      funext k
      change f k = f i * 1 + (f j - f i) * e k
      rcases heb k with hk | hk
      · rw [hk, h k i (hk.trans hi.symm)]
        ring
      · rw [hk, h k j (hk.trans hj.symm)]
        ring
    have hfX : f ∈ X := by
      rw [hfexpr]
      exact X.add_mem (X.smul_mem _ hx1) (X.smul_mem _ he)
    have hYX : Y ≤ X := by
      rw [hfs]
      exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨hx1, Set.singleton_subset_iff.mpr hfX⟩)
    rw [sup_eq_left.mpr hYX, hX] at hXY
    omega
  obtain ⟨a, b, hab, hfab⟩ := hsplit
  have hother : ∃ c, e c ≠ e a := by
    rcases heb a with ha | ha
    · exact ⟨j, by rw [hj, ha]; exact one_ne_zero⟩
    · exact ⟨i, by rw [hi, ha]; exact zero_ne_one⟩
  obtain ⟨c, hc⟩ := hother
  obtain ⟨g, hg, hgn, hgb, hgs, hgo⟩ := orientBinary X hX hx1 he hen heb a
  obtain ⟨q, hq, hqn, hqb, hqs, hqo⟩ := orientBinary Y hY hy1 hf hfn hfb c
  refine ⟨g, hg, q, hq, hgn, hqn, hgb, hqb, hgs, hqs, ?_, ?_, ?_⟩
  · by_cases ha : f a = f c
    · exact ⟨a, (hgo a).1.mpr rfl, (hqo a).1.mpr ha⟩
    · have hb : f b = f c := by
        rcases hfb a with ha0 | ha1 <;> rcases hfb b with hb0 | hb1 <;>
          rcases hfb c with hc0 | hc1 <;> simp_all
      exact ⟨b, (hgo b).1.mpr hab.symm, (hqo b).1.mpr hb⟩
  · by_cases ha : f a = f c
    · exact ⟨b, (hgo b).1.mpr hab.symm, (hqo b).2.mpr (fun hb => hfab (ha.trans hb.symm))⟩
    · exact ⟨a, (hgo a).1.mpr rfl, (hqo a).2.mpr ha⟩
  · exact ⟨c, (hgo c).2.mpr hc, (hqo c).1.mpr rfl⟩

#print axioms binary_of_square05
#print axioms binary_joint05

end Kernel21.D0
