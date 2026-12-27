import R21.HUnrelated
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

namespace Variation
variable {F : Plane A} (V : Variation F p)

theorem independent_diff {U W B : ProfileCol K} (h : V.Equation U W B) (hb : B ≠ 0) :
    LinearIndependent K ![W,B] := by
  rw [linearIndependent_fin2]
  refine ⟨hb,?_⟩
  intro r hr
  change r • B = W at hr
  apply hb
  apply V.proper_zero U W B h _ (proper_pair U B)
  intro t _
  have hU : U ∈ Submodule.span K {U,B} := Submodule.subset_span (by simp)
  have hB : B ∈ Submodule.span K {U,B} := Submodule.subset_span (by simp)
  rw [← hr]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hU)
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hB))) (Submodule.smul_mem _ _ hB)

theorem parameter_two (P Q : ProfileCol K) (a b : K)
    (h : LinearIndependent K ![a • P - b • Q,P-Q]) :
    a ≠ b ∧ LinearIndependent K ![Q,P-Q] := by
  obtain ⟨hne,hn⟩ := linearIndependent_fin2.mp h
  have h0 (r : K) (hr : r • (P-Q) = a • P - b • Q) : False := hn r hr
  constructor
  · intro he
    exact h0 a (by rw [he,smul_sub])
  rw [linearIndependent_fin2]
  refine ⟨hne,?_⟩
  intro r hr
  change r • (P-Q) = Q at hr
  apply h0 (a+(a-b)*r)
  rw [add_smul,← smul_smul,hr]
  module

theorem interpolate (P Q R : ProfileCol K) (a b c q : K)
    (h : LinearIndependent K ![a • P - b • Q,P-Q])
    (hC : R - Q = q • (P-Q))
    (hA : c • R - b • Q = q • (a • P - b • Q)) :
    (c = a ∧ R = P) ∨ (c = b ∧ R = Q) := by
  obtain ⟨hne,hi⟩ := parameter_two P Q a b h
  have hR := sub_eq_iff_eq_add.mp hC
  have hh : (c-b-q*(a-b)) • Q + (q*(c-a)) • (P-Q) = 0 := by
    rw [hR] at hA
    calc
      _ = (c • (q • (P-Q) + Q) - b • Q) - q • (a • P - b • Q) := by module
      _ = 0 := sub_eq_zero.mpr hA
  obtain ⟨hu,hv⟩ := LinearIndependent.pair_iff.mp hi _ _ hh
  rcases mul_eq_zero.mp hv with hq|he
  · rw [hq,zero_mul,sub_zero] at hu
    exact Or.inr ⟨sub_eq_zero.mp hu,by rw [hR,hq,zero_smul,zero_add]⟩
  have hc := sub_eq_zero.mp he
  have hq : q = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [one_mul]
    rw [hc] at hu
    exact (sub_eq_zero.mp hu).symm
  exact Or.inl ⟨hc,by rw [hR,hq,one_smul,sub_add_cancel]⟩

noncomputable def invParam (F : Plane A) (j : Fin 21) : K :=
  F.X (A.observed j) / F.Y (A.observed j)

theorem signed_eq (j : Fin 21) (hj : F.InMix j) :
    F.signed F.z j = invParam F j • F.correction j + d.V F.k *ᵥ F.z := by
  rw [invParam,correction,smul_smul,div_eq_mul_inv,mul_right_comm,
    mul_inv_cancel₀ hj.2.1,one_mul,smul_sub,smul_smul,inv_mul_cancel₀ hj.2.2.1,
    one_smul,sub_add_cancel]
  rfl

#print axioms independent_diff
#print axioms parameter_two
#print axioms interpolate
#print axioms signed_eq
end Variation
end Plane
end Axes
end R21.Solo
