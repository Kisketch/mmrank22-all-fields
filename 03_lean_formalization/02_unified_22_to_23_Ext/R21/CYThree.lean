import R21.CYCross

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.CY
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j k t : Fin 21}
namespace Data
variable (o : Data d c ξ η)

theorem agree {θ : ProfileCol K} (v : Data d c ξ θ)
    (hk : k ∈ c.support) (he : k ∈ e.support) (ht : t ∈ e.support) (htk : t ≠ k)
    (ho : o.a ⬝ᵥ (d.U t *ᵥ c.first) = 0) (hv : v.a ⬝ᵥ (d.U t *ᵥ c.first) = 0) :
    Along v.x o.x ∧ Along v.a o.a := by
  obtain ⟨hi,hj⟩ := o.cross_rows hk he ht htk ho
  obtain ⟨q,hq⟩ := two_q_annihilators_detect_line o.a _ _ v.a o.an ho (o.common_a hk he)
    hi hv (v.common_a hk he)
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line o.x _ _ v.x o.xn
    (by rw [dotProduct_comm];exact (o.alone ht ho).1)
    (by rw [dotProduct_comm];exact (o.alone he (o.common_a hk he)).1)
    hj (by rw [dotProduct_comm];exact (v.alone ht hv).1)
    (by rw [dotProduct_comm];exact (v.alone he (v.common_a hk he)).1)
  exact ⟨⟨r,fun h => v.xn (by rw [hr,h,zero_smul]),hr⟩,
    ⟨q,fun h => v.an (by rw [hq,h,zero_smul]),hq⟩⟩

theorem single [IsAlgClosed K] (hk : k ∈ c.support) (he : k ∈ e.support)
    (hs : c.last ⬝ᵥ o.y = 0) : ∃ i, o.Solo i := by
  obtain ⟨i,hi,hv⟩ := sees d c _ o.xn
  refine ⟨i,hi,hv,?_⟩
  intro j hj hji
  by_contra h
  exact (o.double hk he hi hj hji.symm hv h).1 hs

end Data

def ThreeAt (d : Alg21 K) (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ t : Fin 21) (X Y A η : ProfileCol K) : Prop :=
  ∃ o : Data d c ξ η, Along o.x X ∧ Along o.y Y ∧ Along o.a A ∧ o.a ⬝ᵥ (d.U t *ᵥ c.first) = 0 ∧
    t ∈ e.support

variable {p : MvPolynomial (Fin 3) K} {Y : ProfileCol K}
theorem three [IsAlgClosed K] (hk : k ∈ c.support) (he : k ∈ e.support)
    (h : R21.Joint.Dense (fun η => OpenAt p η ∧ ∃ o : Data d c ξ η, Along o.y Y))
    (hsy : c.last ⬝ᵥ Y ≠ 0) :
    ∃ t ∈ e.support, t ≠ k ∧ ∃ X A : ProfileCol K, X ≠ 0 ∧ A ≠ 0 ∧
      R21.Joint.Dense (fun η => OpenAt p η ∧ ThreeAt d c e ξ t X Y A η) := by
  let F := fun t η => OpenAt p η ∧ t ∈ e.support ∧ t ≠ k ∧
    ∃ o : Data d c ξ η, Along o.y Y ∧ o.a ⬝ᵥ (d.U t *ᵥ c.first) = 0
  have hd : R21.Joint.Dense (fun η => ∃ t, F t η) := by
    intro q hq
    obtain ⟨η,hη,hp,o,ho⟩ := h q hq
    have hs : c.last ⬝ᵥ o.y ≠ 0 := by
      obtain ⟨s,hs,hy⟩ := ho
      rw [hy,dotProduct_smul,smul_eq_mul]
      exact mul_ne_zero hs hsy
    obtain ⟨t,ht,htk,hat⟩ := o.live_at hk he hs
    exact ⟨η,hη,t,hp,ht,htk,o,ho,hat⟩
  obtain ⟨t,hf⟩ := dense_finite (P := F) hd
  obtain ⟨θ,_,_,ht,htk,o,_,ho⟩ := hf 1 one_ne_zero
  refine ⟨t,ht,htk,o.x,o.a,o.xn,o.an,?_⟩
  intro q hq
  obtain ⟨η,hη,hp,_,_,v,hy,hv⟩ := hf q hq
  obtain ⟨h1,h2⟩ := o.agree v hk he ht htk ho hv
  exact ⟨η,hη,hp,v,h1,hy,h2,hv,ht⟩

theorem low [IsAlgClosed K] (hk : k ∈ c.support) (he : k ∈ e.support)
    (h : R21.Joint.Dense (fun η => OpenAt p η ∧ ∃ o : Data d c ξ η, Along o.y Y))
    (hsy : c.last ⬝ᵥ Y = 0) :
    ∃ i ∈ c.support, ∃ X : ProfileCol K, X ≠ 0 ∧ d.W i = vecMulVec X c.last ∧
      R21.Joint.Dense (fun η => OpenAt p η ∧
        ∃ o : Data d c ξ η, Along o.x X ∧ Along o.y Y ∧ o.Solo i) := by
  let F := fun i η => OpenAt p η ∧ ∃ o : Data d c ξ η, Along o.y Y ∧ o.Solo i
  have hd : R21.Joint.Dense (fun η => ∃ i, F i η) := by
    intro q hq
    obtain ⟨η,hη,hp,o,ho⟩ := h q hq
    have hs : c.last ⬝ᵥ o.y = 0 := by
      obtain ⟨s,_,hy⟩ := ho
      rw [hy,dotProduct_smul,hsy,smul_zero]
    obtain ⟨i,hi⟩ := o.single hk he hs
    exact ⟨η,hη,i,hp,o,ho,hi⟩
  obtain ⟨i,hf⟩ := dense_finite (P := F) hd
  obtain ⟨_,_,_,_,_,hi,_⟩ := hf 1 one_ne_zero
  obtain ⟨X,hX,hw⟩ := next_row c i hi
  refine ⟨i,hi,X,hX,hw,?_⟩
  intro q hq
  obtain ⟨η,hη,hp,o,hy,ho⟩ := hf q hq
  exact ⟨η,hη,hp,o,o.solo_x ho X hw,hy,ho⟩

end R21.CY

