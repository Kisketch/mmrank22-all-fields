import R21.D0Saturation

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

structure SingleChart (K J : Type*) [Field K] [Fintype J] where
  X : Submodule K (J → K)
  Y : Submodule K (J → K)
  P : Submodule K (J → K)
  Q : Submodule K (J → K)
  R : Submodule K (J → K)
  card : Fintype.card J = 11
  rX : finrank K X = 2
  rY : finrank K Y = 2
  rP : finrank K P = 4
  rQ : finrank K Q = 5
  rR : finrank K R = 6
  hX : (1 : J → K) ∈ X
  hY : (1 : J → K) ∈ Y
  hXY : X ≠ Y
  hXP : X ≤ P
  hYQ : Y ≤ Q
  sum : P ⊔ Q = R
  left : X * Q ≤ R
  right : P * Y ≤ R
  total : P * Q = ⊤
  short : ∀ z ∈ X, z ≠ 0 → 3 ≤ {i | z i ≠ 0}.ncard
  overlap : ∀ z ∈ X, z ≠ 0 → ∀ w ∈ Y, w ≠ 0 → (∀ i, w i ≠ 0 → z i ≠ 0) →
    3 + finrank K (Q.map (LinearMap.mulLeft K z)) ≤ {i | z i ≠ 0}.ncard

theorem expand_one {L : Submodule K (J → K)} {x z : J → K} (h : z ∈ K ∙ x ⊔ L) :
    ∃ k : K, ∃ u ∈ L, z = k • x + u := by
  obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨k,u,hu,rfl⟩

theorem axis_decompose {L : Submodule K (J → K)} (h1 : (1 : J → K) ∈ L)
    (hr : finrank K L = 2) {x : J → K} (hx : x ∈ L) (hn : x ∉ K ∙ (1 : J → K))
    {z : J → K} (hz : z ∈ L) : ∃ a b : K, z = a • x + b • (1 : J → K) := by
  have h0 : (1 : J → K) ≠ 0 := by
    intro h
    have he : x = 0 := by calc
      x = x * 1 := (mul_one _).symm
      _ = 0 := by rw [h,mul_zero]
    exact hn (he.symm ▸ Submodule.zero_mem _)
  have he : K ∙ x ⊔ K ∙ (1 : J → K) = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
      exact ⟨hx,h1⟩
    · rw [line_sum _ hn, finrank_span_singleton h0, hr]
  rw [← he] at hz
  obtain ⟨a,u,hu,rfl⟩ := expand_one hz
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨a,b,rfl⟩

namespace SingleChart
variable (C : SingleChart K J)

theorem pR : C.P ≤ C.R := le_sup_left.trans C.sum.le
theorem qR : C.Q ≤ C.R := le_sup_right.trans C.sum.le

theorem inter : finrank K (C.P ⊓ C.Q : Submodule K (J → K)) = 3 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq C.P C.Q
  rw [C.sum, C.rP, C.rQ, C.rR] at h
  omega

theorem axes : ∃ x ∈ C.X, x ∉ C.Y ∧ ∃ y ∈ C.Y, y ∉ C.X := by
  have hn : ¬C.X ≤ C.Y := fun h => C.hXY (Submodule.eq_of_le_of_finrank_eq h (C.rX.trans C.rY.symm))
  have hm : ¬C.Y ≤ C.X := fun h => C.hXY (Submodule.eq_of_le_of_finrank_eq h (C.rY.trans C.rX.symm)).symm
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  exact ⟨x,hx,hx',IsConcreteLE.not_le_iff_exists.mp hm⟩

theorem two_rows (hYP : C.Y ≤ C.P) (y t : J → K) (hy : y ∈ C.Y) (hy' : y ∉ C.X)
    (ht : t ∈ C.P) (ht' : t ∉ K ∙ y ⊔ C.X)
    (a b : J → K) (ha : a ∈ C.Q) (hb : b ∈ C.Q) (h : y*a + t*b ∈ C.R) :
    a ∈ C.P ∧ b ∈ C.Y := by
  have hP : C.P = K ∙ t ⊔ (K ∙ y ⊔ C.X) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [sup_le_iff, sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
      exact ⟨ht,hYP hy,C.hXP⟩
    · rw [line_sum _ ht', line_sum _ hy', C.rP, C.rX]
  have hr := saturated_pair C.P C.Q C.R C.X C.Y (C.P ⊓ C.Q) y t C.card C.rQ C.rR C.inter C.rY
    inf_le_right C.hYQ C.left
    (fun u hu => by rw [mul_comm]; exact C.right (Submodule.mul_mem_mul hu.1 hy))
    (fun v hv => C.right (Submodule.mul_mem_mul ht hv)) hP
    (by rw [C.total, sup_top_eq]) a b ha hb h
  exact ⟨hr.1.1,hr.2⟩

end SingleChart
end Kernel21.D0