import R21.TToPole
import R21.PlaneFields
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

structure Family (d : Alg21 K) where
  p : ProfileCol K
  s : ProfileCol K
  x : ProfileCol K
  T : ProfileCol K
  l : ProfileCol K
  σ : ProfileCol K
  Y : Mat K
  r : Fin 21
  hp : p ≠ 0
  hxt : LinearIndependent K ![x,T]
  hl : l ≠ 0
  hY : Y.rank = 2
  hkill : l ᵥ* Y = 0
  hsy : s ⬝ᵥ (Y *ᵥ p) ≠ 0
  hcol : ∀ i, s ⬝ᵥ (d.U i *ᵥ p) ≠ 0 → ∃ u, d.V i = vecMulVec p u
  hout : ∀ i, σ ⬝ᵥ (d.V i *ᵥ T) ≠ 0 → ∃ u, d.W i = vecMulVec T u
  hσp : σ ⬝ᵥ p ≠ 0
  hσ : σ ⬝ᵥ (d.V r *ᵥ T) ≠ 0
  hu : ∃ m : ProfileCol K, m ≠ 0 ∧ d.U r = vecMulVec m σ
  hv : d.V r *ᵥ x ≠ 0
  dense : R21.Joint.Dense (fun ξ => PoleAt d ξ p x T l Y r)

theorem family_of_moving {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (h : PlaneCase a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (i j k : Fin 21) (hk : ∀ b : PhysicalAtom d, k ∈ b.support)
    (hm : MovingPlane d c e p i j k) : Nonempty (Family d) := by
  obtain ⟨t,G,l,hid,hli,_,hi2,_,_,_,hD⟩ := hm
  obtain ⟨θ,_,hpθ,hθ,_⟩ := hD 1 one_ne_zero
  have hn := (hr.2.1 θ hpθ).1
  obtain ⟨b⟩ := ((h.1.1.1 θ hpθ).1.1 d hd).2
  have hrθ := ((h.1.1.1 θ hpθ).2 _ (cycle_mem hd)).1
  have hc : k ∈ c.support := by rw [hθ.1];simp
  have he : k ∈ e.support := common e b c (hk b) hc
  obtain ⟨q,hq,hout⟩ := rotate_open hn b c e k hc hrθ
  have hi : i ∈ c.support := by rw [hθ.1];simp
  obtain ⟨x,hx,hw⟩ := next_row c i hi
  let R := fun r ξ => r ∈ e.support ∧ PoleAt d ξ c.first x e.first l (d.U i) r
  have hR : R21.Joint.Dense (fun ξ => ∃ r, R r ξ) := by
    intro Q hQ
    obtain ⟨ξ,hξ,hp,hs,ha⟩ := hD (Q*q) (mul_ne_zero hQ hq)
    unfold OpenAt at hξ
    rw [map_mul] at hξ
    obtain ⟨hn',hg⟩ := hr.2.1 ξ hp
    obtain ⟨r,hr',_,_,hP⟩ := to_pole hn' (hg d hd).1.1.1 c e i j k t hk hs l hid.1 ha x θ hw
      (hout ξ (right_ne_zero_of_mul hξ))
    exact ⟨ξ,left_ne_zero_of_mul hξ,r,hr',hP⟩
  obtain ⟨r,hR'⟩ := dense_finite (P := R) hR
  obtain ⟨_,_,hr',_,hv,_⟩ := hR' 1 one_ne_zero
  have hi' : LinearIndependent K ![x,e.first] := by
    rw [linearIndependent_fin2]
    refine ⟨e.first_ne_zero,?_⟩
    intro z hz
    change z • e.first = x at hz
    have h0 : d.V i * d.W i ≠ 0 := c.product_ne_zero hi
    apply h0
    rw [hw,← hz,mul_vecMulVec,mulVec_smul,
      anchor_kills c e hc he hi hθ.2.2.1,smul_zero,zero_vecMulVec]
  have hu (A : PhysicalAtom d.rotate) (v : Fin 21) :
      A.last ⬝ᵥ (d.U v *ᵥ A.first) ≠ 0 ↔ v ∈ A.support := by
    change _ ↔ trace (d.U v * vecMulVec A.first A.last) ≠ 0
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  have hu' (v : Fin 21) : e.last ⬝ᵥ (d.V v *ᵥ e.first) ≠ 0 ↔ v ∈ e.support := by
    change _ ↔ trace (d.V v * vecMulVec e.first e.last) ≠ 0
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  refine ⟨⟨c.first,c.last,x,e.first,l,e.last,d.U i,r,c.first_ne_zero,hi',hid.1,hi2,hli,
    (hu c i).mpr hi,?_,?_,(c.inter_nonempty_iff e).mp (adjacent c e),(hu' r).mpr hr',next_row (d := d.rotate) e r hr',hv,?_⟩⟩
  · intro v hv'
    obtain ⟨n,hn'⟩ := c.U_mem ((hu c v).mp hv')
    exact ⟨n,hn'.symm⟩
  · intro v hv'
    obtain ⟨n,hn'⟩ := e.U_mem ((hu' v).mp hv')
    exact ⟨n,hn'.symm⟩
  intro Q hQ
  obtain ⟨ξ,hξ,_,hP⟩ := hR' Q hQ
  exact ⟨ξ,hξ,hP⟩

#print axioms family_of_moving
end R21.Pole
