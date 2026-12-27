import R21.GDApply

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j : Fin 21}
namespace Column
variable (H : Column d c ξ i j η)

theorem select (b l : ProfileCol K)
    (hi : l ⬝ᵥ ((d.rescale H.u).U i *ᵥ η) = 0)
    (hj : l ⬝ᵥ ((d.rescale H.u).U j *ᵥ η) = 0)
    (hind : LinearIndependent K ![b,l]) :
    ∃ k ∈ c.support, d.V k *ᵥ H.x ≠ 0 ∧ l ⬝ᵥ (d.U k *ᵥ η) = 0 ∧
      b ⬝ᵥ (d.U k *ᵥ η) ≠ 0 := by
  by_cases h : b ⬝ᵥ (d.U i *ᵥ η) = 0
  · refine ⟨j,H.hj,H.hxj,(H.from_normal l j).mp hj,?_⟩
    intro h'
    rw [linearIndependent_fin2] at hind
    obtain ⟨q,hq⟩ := two_q_annihilators_detect_line l _ _ b hind.1 hi hj H.hind
      ((H.from_normal b i).mpr h) ((H.from_normal b j).mpr h')
    exact hind.2 q hq.symm
  exact ⟨i,H.hi,H.hxi,(H.from_normal l i).mp hi,h⟩

theorem axis_coeff (D : ProfileCol K) (hd : η ⬝ᵥ D = 0) (hp : D ⬝ᵥ c.first = 0) :
    ∃ q : K, D = q • H.f := by
  have hi : LinearIndependent K ![η,c.first] := by
    rw [linearIndependent_fin2]
    refine ⟨c.first_ne_zero,?_⟩
    intro q hq
    change q • c.first = η at hq
    have hh : (q • c.first) ⬝ᵥ H.h = 0 := (congrArg (fun v => v ⬝ᵥ H.h) hq).trans H.hp.1
    rw [smul_dotProduct,smul_eq_mul,dotProduct_comm c.first] at hh
    exact H.hn (by rw [← hq,(mul_eq_zero.mp hh).resolve_right H.hh,zero_smul])
  have hf : H.f ≠ 0 := (linearIndependent_fin2.mp H.hp.2.2.1).1
  exact two_q_annihilators_detect_line H.f η c.first D hf
    (by rw [dotProduct_comm];exact H.hp.2.1) H.hfp hi (by rwa [dotProduct_comm]) hp

theorem kill_coeff (D P b l : ProfileCol K) {k : Fin 21}
    (hk : k ∈ c.support) (hx : d.V k *ᵥ H.x ≠ 0)
    (hb : b ⬝ᵥ (d.U k *ᵥ η) ≠ 0)
    (hd : (D ⬝ᵥ (d.V k *ᵥ H.x)) * (b ⬝ᵥ (d.U k *ᵥ η)) = 0)
    (hh : (b ⬝ᵥ (d.U k *ᵥ η)) * (H.f ⬝ᵥ (d.V k *ᵥ (H.J.val *ᵥ l)) +
      P ⬝ᵥ (d.V k *ᵥ H.x)) = 0) :
    D ⬝ᵥ c.first = 0 ∧ P ⬝ᵥ c.first = 0 := by
  obtain ⟨r,hr⟩ := c.U_mem hk
  change vecMulVec c.first r = d.V k at hr
  rw [← hr,vecMulVec_mulVec,op_smul_eq_smul] at hx
  have hz : r ⬝ᵥ H.x ≠ 0 := fun h => hx (by rw [h,zero_smul])
  rw [← hr,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul] at hd
  rw [← hr,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
    dotProduct_smul,H.hfp,smul_zero,zero_add,dotProduct_smul,smul_eq_mul] at hh
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hb)).resolve_left hz,
    (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hb)).resolve_left hz⟩

def Reduced (H : Column d c ξ i j η) (b l : ProfileCol K) : Prop :=
  ∃ D R Q : ProfileCol K, η ⬝ᵥ D = 0 ∧ η ⬝ᵥ R = 0 ∧ η ⬝ᵥ Q = 0 ∧
    LinearIndependent K ![D,R] ∧ D ⬝ᵥ c.first = 0 ∧ R ⬝ᵥ c.first ≠ 0 ∧
    ∀ k, let M := b ⬝ᵥ (d.U k *ᵥ η)
         let L := l ⬝ᵥ (d.U k *ᵥ η)
         let v := d.V k *ᵥ H.x
         M * (D ⬝ᵥ v) = L * (R ⬝ᵥ v) ∧
         M * (H.h ⬝ᵥ (d.V k *ᵥ (H.J.val *ᵥ l))) =
           L * (H.h ⬝ᵥ (d.V k *ᵥ (H.J.val *ᵥ b))) ∧
         M * (H.f ⬝ᵥ (d.V k *ᵥ (H.J.val *ᵥ l))) =
           L * (H.f ⬝ᵥ (d.V k *ᵥ (H.J.val *ᵥ b)) + Q ⬝ᵥ v)

theorem reduce [IsAlgClosed K] (hd : MatrixDirectionGeneric d.U η)
    (hξ : 2 ≤ (d.U ξ).rank) (b l : ProfileCol K)
    (hb : b ⬝ᵥ H.y = 0) (hl : l ⬝ᵥ H.y = 0) (hind : LinearIndependent K ![b,l])
    (hi : l ⬝ᵥ ((d.rescale H.u).U i *ᵥ η) = 0)
    (hj : l ⬝ᵥ ((d.rescale H.u).U j *ᵥ η) = 0) : H.Reduced b l := by
  obtain ⟨D,R,P,Q,hD,hR,hP,hQ,hi',h1,h2⟩ := H.equations hd hξ b l hb hl hind
  obtain ⟨k,hk,hx,hlk,hbk⟩ := H.select b l hi hj hind
  obtain ⟨hdp,hpp⟩ := H.kill_coeff D P b l hk hx hbk
    (by rw [h1,hlk,mul_zero]) (by rw [h2,hlk,zero_mul])
  have hn : D ≠ 0 := hi'.ne_zero 0
  have hrp : R ⬝ᵥ c.first ≠ 0 := by
    intro hr
    obtain ⟨q,hq⟩ := two_q_annihilators_detect_line η D R c.first H.hn hD hR hi'
      (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
    have hh := H.hh
    rw [hq,dotProduct_smul,dotProduct_comm,H.hp.1,smul_zero] at hh
    exact hh rfl
  obtain ⟨r,hr⟩ := H.axis_coeff D hD hdp
  obtain ⟨s,hs⟩ := H.axis_coeff P hP hpp
  have hr0 : r ≠ 0 := fun h => hn (by rw [hr,h,zero_smul])
  have he : P = (s/r) • D := by rw [hs,hr,smul_smul,div_mul_cancel₀ _ hr0]
  refine ⟨D,R,Q - (s/r) • R,hD,hR,by rw [dotProduct_sub,dotProduct_smul,hQ,hR,smul_zero,sub_zero],
    hi',hdp,hrp,?_⟩
  intro m
  dsimp only
  refine ⟨by rw [mul_comm,h1,mul_comm],?_,?_⟩
  · have h3 := H.raw_pair.2.2.2 m b
    have h4 := H.raw_pair.2.2.2 m l
    rw [dotProduct_comm H.y,hb,zero_mul,add_zero] at h3
    rw [dotProduct_comm H.y,hl,zero_mul,add_zero] at h4
    rw [h3,h4];ring
  have hm := h2 m
  rw [he,smul_dotProduct,smul_eq_mul] at hm
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination hm - (s/r) * h1 m

end Column
end R21.GD

