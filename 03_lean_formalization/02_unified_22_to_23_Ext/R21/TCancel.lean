import R21.TPole
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank R21.Joint R21.Route MvPolynomial
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] [Infinite K]

def tangent (A B X Y : Form K) (u t : PoleVector K) : K :=
  A t * X u - B t * Y u - B u * Y t

theorem cancel_one (A B X Y : Form K) (p u : PoleVector K) (hp : A p ≠ 0) (hu : A u = 0)
    (hb : OnPlane A (poly B)) (M : MvPolynomial (Fin 3) K) :
    ∃ D N : MvPolynomial (Fin 3) K, OnPlane A D ∧
    ∀ t : PoleVector K, ∀ z : K, z * (A t * X t - B t * Y t) = eval t M →
      eval t D * (z * tangent A B X Y u t) = eval t N := by
  let δ := poly A * C (X u) - poly B * C (Y u) - C (B u) * poly Y
  by_cases hY : OnPlane A (poly Y)
  · refine ⟨poly A * poly X - poly B * poly Y,M * δ,?_,?_⟩
    · obtain ⟨t,ht,hne⟩ := plane_product hb hY
      refine ⟨t,ht,?_⟩
      simp only [map_mul,poly_eval] at hne
      simpa [ht] using hne
    intro t z hz
    simp only [δ,tangent,map_mul,map_sub,eval_C,poly_eval,← hz]
    ring
  obtain ⟨k,hk⟩ := proportional A Y p hp hY
  by_cases hX : OnPlane A (poly (X - k • B))
  · refine ⟨poly (X - k • B),M * C (X u - k * B u),hX,?_⟩
    intro t z hz
    simp only [tangent,map_mul,eval_C,poly_eval,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,← hz,hk,hu]
    ring
  have hx : X u - k * B u = 0 := by
    by_contra hn
    exact hX ⟨u,hu,by simpa using hn⟩
  refine ⟨1,0,⟨0,map_zero _,by simp⟩,?_⟩
  intro t z _
  simp only [tangent,map_one,map_zero,hk,hu,sub_eq_zero.mp hx]
  ring

theorem no_pole {I : Type*} [Fintype I] (A B : Form K) (X Y : I → Form K)
    (p u : PoleVector K) (hp : A p ≠ 0) (hu : A u = 0)
    (hb : OnPlane A (poly B)) (M R : I → MvPolynomial (Fin 3) K)
    (H : MvPolynomial (Fin 3) K) (hh : OnPlane A H)
    (P : PoleVector K → Prop) (hd : R21.Joint.Dense P)
    (he : ∀ t, P t → ∃ z : I → K,
      (∀ i, z i * (A t * X i t - B t * Y i t) = eval t (M i)) ∧
      A t * (∑ i, z i * tangent A B (X i) (Y i) u t * eval t (R i)) = eval t H) :
    False := by
  choose D N hD hN using fun i => cancel_one A B (X i) (Y i) p u hp hu hb (M i)
  let L := ∏ i, D i
  let U := ∑ i, (∏ j ∈ Finset.univ.erase i, D j) * N i * R i
  have hz : poly A * U - L * H = 0 := by
    apply dense_poly hd
    intro t ht
    obtain ⟨z,hw,hw'⟩ := he t ht
    rw [map_sub,map_mul,map_mul,poly_eval,← hw',sub_eq_zero,mul_left_comm (eval t L),Finset.mul_sum]
    congr 1
    unfold U
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hL : L = (∏ j ∈ Finset.univ.erase i, D j) * D i :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [map_mul,map_mul,hL,map_mul,← hN i t (z i) (hw i)]
    ring
  obtain ⟨t,ht,hne⟩ := plane_product (plane_prod A Finset.univ D hD) hh
  have heq := congrArg (eval t) hz
  rw [map_sub,map_mul,poly_eval,ht,zero_mul,zero_sub,map_zero,neg_eq_zero] at heq
  exact hne heq

#print axioms cancel_one
#print axioms no_pole
end R21.Pole

