import R21.HMixed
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

namespace Plane
variable (F : Plane A)

variable {H : Data d c e ξ i η} (E : Relations A H)

theorem mixed_balance (x y d u a b r q m n : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : x * a = d*y*(b+u*(x*q+y*m)) + x*(u*(x*0+y*n))) (h2 : r + u*m = 0) :
    y⁻¹ * a - (d/x) * (b-y*r) = u * (d*q+n) := by
  have h : x*a - (d*y)*(b-y*r) = (x*y)*(u*(d*q+n)) := by
    linear_combination h1 + d*y*y*h2
  field_simp
  <;> linear_combination h

noncomputable def residual (F : Plane A) (H : Data d c e ξ i η) (δ : K) (j : Fin 21) :=
  (F.Y (A.observed j))⁻¹ • (d.V j *ᵥ A.transColumn H) -
    (δ / F.X (A.observed j)) •
      (d.V j *ᵥ H.secondAxis - F.Y (A.observed j) • (d.V F.k *ᵥ H.secondAxis))

theorem residual_read (hg : A.Good η) (ht : F.Z η ≠ 0) (hR : E.R ⬝ᵥ F.B 1 = 0)
    (u : K) (hu : H.inputAxis = u • A.x)
    (j : Fin 21) (hm : F.InMix j) (hj : A.primary j η ≠ 0) :
    H.h ⬝ᵥ F.residual H (E.delta F.B) j = 0 ∧
    H.f ⬝ᵥ F.residual H (E.delta F.B) j =
      u * (E.delta F.B * (E.Q ⬝ᵥ c.first) +
        (A.slope η • E.Q - E.P) ⬝ᵥ (d.V F.k *ᵥ A.x)) := by
  obtain ⟨h1,h2⟩ := scaled_other hg H E j hj _ _ (F.mixed_slope E hg ht hR j hm)
  have hs : H.Silent E.Q F.k := by
    rcases F.hk with he|he
    · rw [he];exact E.hsr
    · rw [he];exact E.hst
  let x := F.X (A.observed j)
  let y := F.Y (A.observed j)
  have hx : x ≠ 0 := hm.2.1
  have hy : y ≠ 0 := hm.2.2.1
  constructor
  · simp only [residual,dotProduct_sub,dotProduct_smul,smul_eq_mul,hs.1,mul_zero,sub_zero]
    rw [inv_mul_eq_div,div_mul_eq_mul_div,sub_eq_zero,div_eq_div_iff hm.2.2.1 hm.2.1]
    linear_combination h1
  let M := A.slope η • E.Q - E.P
  have hM : M ⬝ᵥ c.first = 0 := by
    unfold M
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,E.other_slope hg,mul_comm,sub_self]
  have hk := hs.2
  rw [hu,mulVec_smul,dotProduct_smul,smul_eq_mul] at hk
  have he : d.V j *ᵥ H.inputAxis = u • (x • c.first + y • (d.V F.k *ᵥ A.x)) := by
    rw [hu,mulVec_smul,F.mixed_expand j hm]
  change x * _ = E.delta F.B * y * (_ + _) + x * (M ⬝ᵥ _) at h2
  rw [he] at h2
  simp only [dotProduct_smul,dotProduct_add,smul_eq_mul,hM] at h2
  simp only [residual,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact mixed_balance x y (E.delta F.B) u _ _ _ _ _ _ hx hy h2 hk

theorem mixed_diff (hg : A.Good η) (ht : F.Z η ≠ 0) (hR : E.R ⬝ᵥ F.B 1 = 0)
    (j k : Fin 21) (hm : F.InMix j) (hn : F.InMix k)
    (hj : A.primary j η ≠ 0) (hk : A.primary k η ≠ 0) :
    F.residual H (E.delta F.B) j - F.residual H (E.delta F.B) k ∈ Submodule.span K {η} := by
  obtain ⟨u,_,hu⟩ := H.x_fixed A.x A.hx A.hW
  obtain ⟨h1,h2⟩ := F.residual_read E hg ht hR u hu j hm hj
  obtain ⟨h3,h4⟩ := F.residual_read E hg ht hR u hu k hn hk
  apply Submodule.mem_span_singleton.mpr
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line η H.h H.f
    (F.residual H (E.delta F.B) j - F.residual H (E.delta F.B) k)
    H.hn H.hp.1 H.hp.2.1 H.hp.2.2.1 (by rw [dotProduct_comm,dotProduct_sub,h1,h3,sub_self])
      (by rw [dotProduct_comm,dotProduct_sub,h2,h4,sub_self])
  exact ⟨r,hr.symm⟩

#print axioms mixed_balance
#print axioms residual_read
#print axioms mixed_diff
end Plane
end Axes
end R21.Solo
