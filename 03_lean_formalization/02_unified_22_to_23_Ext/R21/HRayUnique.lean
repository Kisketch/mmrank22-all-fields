import R21.HRayDetect
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]


def RayLive (F : Plane A) (j : Fin 21) :=
  j ∉ e.support ∧ F.Z (A.observed j) = 0 ∧ F.X (A.observed j) = 0 ∧
    F.Y (A.observed j) ≠ 0 ∧ A.cleared j ≠ 0

theorem ray_repr (j : Fin 21) (hj : F.RayLive j) :
    A.observed j = F.Y (A.observed j) • A.observed F.k ∧
    (d.V j - F.Y (A.observed j) • d.V F.k) *ᵥ A.x = 0 := by
  have h := expand_basis F.B (A.observed j)
  change _ = F.X (A.observed j) • F.B 0 + F.Y (A.observed j) • F.B 1 +
    F.Z (A.observed j) • F.B 2 at h
  rw [hj.2.1,hj.2.2.1,zero_smul,zero_smul,zero_add,add_zero,F.h1] at h
  exact ⟨h,by rw [sub_mulVec,smul_mulVec,sub_eq_zero];exact h⟩

theorem one_ray (hd : R21.Joint.Dense (F.At p)) (hrep : F.Repeated p)
    (j k : Fin 21) (hj : F.RayLive j) (hk : F.RayLive k) : j = k := by
  obtain ⟨l,L,z,_,hZ,hX,hY,_,_,hz,hzi,hzl,hL,hD⟩ := hrep
  let q := F.Y (A.observed j)
  let r := F.Y (A.observed k)
  obtain ⟨he,hm⟩ := F.ray_repr j hj
  obtain ⟨he',hm'⟩ := F.ray_repr k hk
  have h1 := add_open hD (matrix_avoid _ _ A.hx hm)
  have h2 := add_open h1 (matrix_avoid _ _ A.hx hm')
  have h3 := add_open h2 (pair_avoid (d.V j *ᵥ z) (d.V F.k *ᵥ z))
  have h4 := add_open h3 (pair_avoid (d.V k *ᵥ z) (d.V F.k *ᵥ z))
  obtain ⟨t,ht,⟨⟨⟨⟨hh,hmatch⟩,ha⟩,ha'⟩,hs⟩,hs'⟩ := h4 _ (mul_ne_zero hj.2.2.2.2 hk.2.2.2.2)
  have hg := hh.1.2.1
  have htZ := hh.1.2.2.1
  obtain ⟨H,E,_,_,_,htl,hn⟩ := hh.2.2
  have hv := expand_basis F.B (A.observed l)
  change _ = F.X (A.observed l) • F.B 0 + F.Y (A.observed l) • F.B 1 +
    F.Z (A.observed l) • F.B 2 at hv
  rw [hY,hZ,zero_smul,zero_smul,add_zero,add_zero,F.h0] at hv
  obtain ⟨b,hb⟩ := common_line A H hg l hn z hzi hzl _ hv htl
  have hb0 : b ≠ 0 := fun h => hz (by rw [hb,h,zero_smul])
  have heq : A.side t - L t • c.last = A.across t := by
    rw [across,hL t (hg.2.2.1 i A.hi)]
  rw [heq] at hmatch
  unfold OpenAt at ht
  rw [map_mul,clear_offset _ _ _ hg,clear_offset _ _ _ hg] at ht
  have hj0 : c.last ⬝ᵥ (d.U j *ᵥ t) = 0 :=
    DFunLike.congr_fun (F.silent hd j hj.2.1 hj.2.2.1 hj.2.2.2.1) t
  have hk0 : c.last ⬝ᵥ (d.U k *ᵥ t) = 0 :=
    DFunLike.congr_fun (F.silent hd k hk.2.1 hk.2.2.1 hk.2.2.2.1) t
  obtain ⟨u0,⟨m,u1⟩,u2,_⟩ := F.ray_detect H hg htZ E z b hb0 hb hmatch j q hj.2.2.2.1 he hj0
    (right_ne_zero_of_mul (left_ne_zero_of_mul ht)) ha hs
  obtain ⟨v0,⟨n,v1⟩,v2,hf,hk'⟩ := F.ray_detect H hg htZ E z b hb0 hb hmatch k r hk.2.2.2.1 he' hk0
    (right_ne_zero_of_mul (right_ne_zero_of_mul ht)) ha' hs'
  obtain ⟨B,b0,b1,b2⟩ := axis_basis hg H
  refine H.no_dup j k (q/r) (div_ne_zero hj.2.2.2.1 hk.2.2.2.1) ?_ hf hk'
  apply F.anchor_ratio B j k hj.1 hk.1 q m r n hj.2.2.2.1 hk.2.2.2.1
  · rw [b0];exact u0
  · rw [b1];exact u1
  · rw [b2];exact u2
  · rw [b0];exact v0
  · rw [b1];exact v1
  rw [b2];exact v2

#print axioms one_ray
end Plane
end Axes
end R21.Solo
