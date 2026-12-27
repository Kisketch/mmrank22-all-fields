import R21.HLink
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i} {H : Data d c e ξ i η}
namespace Relations
variable (E : Relations A H)

theorem rp_ne (hg : A.Good η) : E.R ⬝ᵥ c.first ≠ 0 := by
  intro hz
  have hz' : E.R ⬝ᵥ (d.V i *ᵥ H.inputAxis) = 0 := by
    obtain ⟨n,hn⟩ := c.U_mem A.hi
    change vecMulVec c.first n = d.V i at hn
    rw [← hn,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hz,smul_zero]
  have hh := E.first i
  rw [hz',zero_mul] at hh
  have hD := H.fixed_axis_pair E.D ((mul_eq_zero.mp hh).resolve_right (hg.2.2.1 i A.hi))
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line η E.D E.R c.first H.hn E.hD E.hR E.hi
    (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
  have he : H.h ⬝ᵥ η = 0 := (dotProduct_comm _ _).trans H.hp.1
  exact H.hh (by rw [hr,dotProduct_smul,he,smul_zero])

theorem independent_ray (hg : A.Good η) {k : Fin 21}
    (hk : d.V k *ᵥ A.x ≠ 0) (hz : E.R ⬝ᵥ (d.V k *ᵥ H.inputAxis) = 0) :
    LinearIndependent K ![c.first,d.V k *ᵥ A.x] := by
  obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
  rw [hx,mulVec_smul,dotProduct_smul,smul_eq_mul] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left hq
  rw [linearIndependent_fin2]
  refine ⟨hk,?_⟩
  intro z he
  change z • (d.V k *ᵥ A.x) = c.first at he
  exact E.rp_ne hg (by rw [← he,dotProduct_smul,h0,smul_zero])

theorem reduced_slope (hg : A.Good η) :
    E.D ⬝ᵥ c.first = (E.R ⬝ᵥ c.first) *
      ((A.side η ⬝ᵥ (d.U i *ᵥ η)) / (c.last ⬝ᵥ (d.U i *ᵥ η))) := by
  obtain ⟨n,hn⟩ := c.U_mem A.hi
  change vecMulVec c.first n = d.V i at hn
  have hn0 : d.V i *ᵥ H.inputAxis ≠ 0 := H.hxi
  have hh := E.first i
  rw [← hn,vecMulVec_mulVec,op_smul_eq_smul] at hn0 hh
  have hu : n ⬝ᵥ H.inputAxis ≠ 0 := fun h => hn0 (by rw [h,zero_smul])
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc (n ⬝ᵥ H.inputAxis)] at hh
  rw [← mul_div_assoc,eq_div_iff (hg.2.2.1 i A.hi)]
  exact mul_left_cancel₀ hu hh

#print axioms rp_ne
#print axioms independent_ray
#print axioms reduced_slope
end Relations
end Axes
end R21.Solo
