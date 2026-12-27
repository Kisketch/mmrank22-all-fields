import R21.D0Chart

set_option autoImplicit false
open Matrix

namespace Kernel21.D0

variable {J K : Type*} [Fintype J] [Field K]

theorem six_span05 (P Q X Y R : Submodule K (J → K)) (x y h t n : J → K)
    (hXP : X ≤ P) (_hYQ : Y ≤ Q)
    (left : X * Q ≤ R) (right : P * Y ≤ R) (total : P * Q = ⊤)
    (hyP : y ∈ P) (hhP : h ∈ P) (htP : t ∈ P)
    (hxQ : x ∈ Q) (hhQ : h ∈ Q) (hnQ : n ∈ Q)
    (hp : ∀ u ∈ P, ∃ a b c : K, ∃ z ∈ X, u = z + a • y + b • h + c • t)
    (hq : ∀ v ∈ Q, ∃ a b c : K, ∃ z ∈ Y, v = z + a • x + b • h + c • n)
    (hyY : y ∈ Y) (hxX : x ∈ X) :
    R ⊔ Submodule.span K (Set.range (![y*n,h*h,h*n,x*t,h*t,t*n] : Fin 6 → J → K)) = ⊤ := by
  let generators : Fin 6 → J → K := ![y*n,h*h,h*n,x*t,h*t,t*n]
  let S := R ⊔ Submodule.span K (Set.range generators)
  change S = ⊤
  have fromR : R ≤ S := le_sup_left
  have fromGenerator (i : Fin 6) : generators i ∈ S :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i))
  have leftProduct {u v : J → K} (hu : u ∈ X) (hv : v ∈ Q) : u * v ∈ S :=
    fromR (left (Submodule.mul_mem_mul hu hv))
  have rightProduct {u v : J → K} (hu : u ∈ P) (hv : v ∈ Y) : u * v ∈ S :=
    fromR (right (Submodule.mul_mem_mul hu hv))
  have row (u : J → K) (hu : u ∈ P)
      (ux : u * x ∈ S) (uh : u * h ∈ S) (un : u * n ∈ S)
      (v : J → K) (hv : v ∈ Q) : u * v ∈ S := by
    obtain ⟨a, b, c, z, hz, rfl⟩ := hq v hv
    simp only [mul_add, mul_smul_comm]
    exact S.add_mem
      (S.add_mem (S.add_mem (rightProduct hu hz) (S.smul_mem a ux)) (S.smul_mem b uh))
      (S.smul_mem c un)
  have rowY (v : J → K) (hv : v ∈ Q) : y * v ∈ S := by
    apply row y hyP _ _ _ v hv
    · rw [mul_comm]
      exact rightProduct (hXP hxX) hyY
    · rw [mul_comm]
      exact rightProduct hhP hyY
    · exact fromGenerator 0
  have rowH (v : J → K) (hv : v ∈ Q) : h * v ∈ S := by
    apply row h hhP _ _ _ v hv
    · rw [mul_comm]
      exact leftProduct hxX hhQ
    · exact fromGenerator 1
    · exact fromGenerator 2
  have rowT (v : J → K) (hv : v ∈ Q) : t * v ∈ S := by
    apply row t htP _ _ _ v hv
    · rw [mul_comm]
      exact fromGenerator 3
    · rw [mul_comm]
      exact fromGenerator 4
    · exact fromGenerator 5
  apply top_unique
  rw [← total]
  apply Submodule.mul_le.mpr
  intro u hu v hv
  obtain ⟨a, b, c, z, hz, rfl⟩ := hp u hu
  simp only [add_mul, smul_mul_assoc]
  exact S.add_mem
    (S.add_mem (S.add_mem (leftProduct hz hv) (S.smul_mem a (rowY v hv)))
      (S.smul_mem b (rowH v hv)))
    (S.smul_mem c (rowT v hv))

#print axioms Kernel21.D0.six_span05

end Kernel21.D0
