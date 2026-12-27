import R21.GDRight

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j k m : Fin 21}
namespace Column
variable (o : Column d c ξ i j η)

theorem det_equal (a b u z w f h : K) (hf : f ≠ 0) (hh : h ≠ 0)
    (h1 : a * u + z * f = 0) (h2 : b * (h*u) + w * (h*f) = 0) :
    a*w = b*z := by
  apply mul_right_cancel₀ hf
  apply mul_right_cancel₀ hh
  linear_combination a * h2 - b*h * h1

theorem coeff_prop (q : K) (hq : q ≠ 0) (he : d.V m = q • d.V k)
    (hf : o.f ⬝ᵥ (d.V k *ᵥ o.x) ≠ 0) (w : ProfileCol K) :
    (o.a ⬝ᵥ (d.U k *ᵥ η)) * (w ⬝ᵥ (d.U m *ᵥ η)) =
    (o.a ⬝ᵥ (d.U m *ᵥ η)) * (w ⬝ᵥ (d.U k *ᵥ η)) := by
  let r := (o.y ⬝ᵥ w)/(o.y ⬝ᵥ o.a)
  let z : PlaneV o.y := ⟨w - r • o.a, by
    change o.y ⬝ᵥ (w - r • o.a) = 0
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ o.hya).symm⟩
  have h1 := o.raw_read z k
  have h2 := o.raw_read z m
  rw [he,smul_mulVec,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_add] at h2
  have hh := det_equal _ _ _ _ _ _ _ hf hq h1 h2
  simp only [z,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hh
  linear_combination hh

theorem distinct (q : K) (hq : q ≠ 0) (he : d.V m = q • d.V k)
    (hf : o.f ⬝ᵥ (d.V k *ᵥ o.x) ≠ 0) : m = k := by
  have hn : o.a ⬝ᵥ (d.U k *ᵥ η) ≠ 0 := by
    intro h0
    exact hf (by rw [x,o.dense_in _ _ h0 h0,dotProduct_zero])
  let r := (o.a ⬝ᵥ (d.U m *ᵥ η))/(o.a ⬝ᵥ (d.U k *ᵥ η))
  have hu : d.U m *ᵥ η = r • (d.U k *ᵥ η) := by
    funext a
    have hh := o.coeff_prop q hq he hf (Pi.single a 1)
    rw [single_dotProduct,single_dotProduct,one_mul,one_mul] at hh
    rw [Pi.smul_apply,smul_eq_mul]
    apply mul_left_cancel₀ hn
    unfold r
    rw [← mul_assoc,mul_div_cancel₀ _ hn]
    exact hh
  let Q := (d.rescale o.u).toCoefficients.physicalContraction η
  let s := (↑((o.u m)⁻¹) : K)*q*r/(↑((o.u k)⁻¹) : K)
  have heq : Q m = s • Q k := by
    apply LinearMap.ext
    intro X
    simp only [Q,LinearMap.smul_apply,Coefficients.physicalContraction_apply,rescale,
      Coefficients.rescale,Units.smul_def,smul_mulVec,he,hu,mulVec_smul,smul_smul]
    congr 1
    unfold s
    rw [div_mul_cancel₀ _ (Units.ne_zero _)]
    ring
  by_contra hne
  let g : Fin 2 → Fin 21 := ![m,k]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (hne hab) | exact False.elim (hne hab.symm)
  have hi : LinearIndependent K ![Q m,Q k] := by
    rw [← show Q ∘ g = ![Q m,Q k] by funext a;fin_cases a <;> rfl]
    exact o.hli.comp g hg
  exact (linearIndependent_fin2.mp hi).2 s heq.symm

end Column
end R21.GD

