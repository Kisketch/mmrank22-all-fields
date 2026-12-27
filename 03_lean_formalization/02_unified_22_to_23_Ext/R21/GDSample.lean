import R21.GDMotion

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

structure Sample (C : Chart A) (η : ProfileCol K) where
  o : Column d c ξ i j η
  ho : o.Linked e A.t A.l
  D : ProfileCol K
  R : ProfileCol K
  H : ProfileCol K
  F : ProfileCol K
  hD : η ⬝ᵥ D = 0
  hR : η ⬝ᵥ R = 0
  hDp : D ⬝ᵥ c.first = 0
  hRp : R ⬝ᵥ c.first ≠ 0
  hi : LinearIndependent K ![D,R]
  eq : ∀ m, C.M m η * (D ⬝ᵥ C.V m) = C.E m η * (R ⬝ᵥ C.V m)
  eh : ∀ m, C.M m η * (o.h ⬝ᵥ C.T m) =
    C.E m η * (o.h ⬝ᵥ (d.V m *ᵥ C.W η) + H ⬝ᵥ C.V m)
  ef : ∀ m, C.M m η * (o.f ⬝ᵥ C.T m) =
    C.E m η * (o.f ⬝ᵥ (d.V m *ᵥ C.W η) + F ⬝ᵥ C.V m)

theorem sample [IsAlgClosed K] (h : LinkedAt d c e ξ i j A.t A.l η) : Nonempty (C.Sample η) := by
  obtain ⟨hd,o,ho⟩ := h
  obtain ⟨_,hb,hi⟩ := A.regular o
  obtain ⟨u,q,v,hu,hq,hx,hJl,hJb⟩ := C.motion o ho
  have hold := ho
  obtain ⟨_,_,_,_,_,_,hly,hli,hlj,_⟩ := ho
  obtain ⟨D,R,Q,hD,hR,_,hind,hdp,hrp,he⟩ := o.reduce hd A.hξ _ _ hb hly hi hli hlj
  refine ⟨⟨o,hold,D,R,q⁻¹ • (v • o.h),q⁻¹ • (v • o.f + u • Q),
    hD,hR,hdp,hrp,hind,?_,?_,?_⟩⟩
  · intro m
    have hh := (he m).1
    rw [hx,mulVec_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
    change (A.B η ⬝ᵥ (d.U m *ᵥ η)) * (D ⬝ᵥ (d.V m *ᵥ C.x)) =
      (A.l ⬝ᵥ (d.U m *ᵥ η)) * (R ⬝ᵥ (d.V m *ᵥ C.x))
    apply mul_left_cancel₀ hu
    linear_combination hh
  · intro m
    have hh := (he m).2.1
    rw [hJl,hJb,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,dotProduct_add,
      dotProduct_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
    change (A.B η ⬝ᵥ (d.U m *ᵥ η)) * (o.h ⬝ᵥ (d.V m *ᵥ e.first)) =
      (A.l ⬝ᵥ (d.U m *ᵥ η)) * (o.h ⬝ᵥ (d.V m *ᵥ C.W η) + (q⁻¹ • (v • o.h)) ⬝ᵥ (d.V m *ᵥ C.x))
    rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ hq
    rw [mul_left_comm q _ (_ + _),mul_add,← mul_assoc q q⁻¹,mul_inv_cancel₀ hq,one_mul]
    linear_combination hh
  intro m
  have hh := (he m).2.2
  simp only [hJl,hJb,hx,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul] at hh
  change (A.B η ⬝ᵥ (d.U m *ᵥ η)) * (o.f ⬝ᵥ (d.V m *ᵥ e.first)) =
    (A.l ⬝ᵥ (d.U m *ᵥ η)) * (o.f ⬝ᵥ (d.V m *ᵥ C.W η) +
      (q⁻¹ • (v • o.f + u • Q)) ⬝ᵥ (d.V m *ᵥ C.x))
  simp only [smul_dotProduct,add_dotProduct,smul_eq_mul]
  apply mul_left_cancel₀ hq
  rw [mul_left_comm q _ (_ + _),mul_add,← mul_assoc q q⁻¹,mul_inv_cancel₀ hq,one_mul]
  linear_combination hh

theorem dense [IsAlgClosed K] : R21.Joint.Dense (fun η => Nonempty (C.Sample η)) := by
  intro p hp
  obtain ⟨η,hη,h⟩ := A.hlink p hp
  exact ⟨η,hη,C.sample h⟩

end Chart
end Coords
end R21.GD

