import R21.D0Either
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem finite_pencil (u b : J → K) (Q : Submodule K (J → K)) (hb : b ∉ Q) :
    Set.Finite {c : K | ∃ w ∈ Q, (u - c • (1 : J → K)) * w = b} := by
  classical
  obtain ⟨φ,hφ,hk⟩ := Submodule.exists_le_ker_of_notMem hb
  let L : Module.End K (J → K) := LinearMap.mulLeft K u
  let f : Module.End K (J → K) := L - (φ.comp L).smulRight ((φ b)⁻¹ • b)
  apply (Module.End.finite_hasEigenvalue f).subset
  rintro c ⟨w,hw,he⟩
  have hw0 : w ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact hb (he ▸ Q.zero_mem)
  have h0 := LinearMap.mem_ker.mp (hk hw)
  rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_iff_eq_add] at he
  have h1 : f w = c • w := by
    change u*w - φ (u*w) • ((φ b)⁻¹ • b) = _
    rw [he,map_add,map_smul,h0,smul_zero,add_zero,smul_smul,mul_inv_cancel₀ hφ,one_smul,
      add_sub_cancel_left]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (show f.HasEigenvector c w from ⟨Module.End.mem_eigenspace_iff.mpr h1,hw0⟩)

theorem finite_affine (u b : J → K) (Q : Submodule K (J → K)) (hb : b ∉ Q) :
    Set.Finite {c : K | (u - c • (1 : J → K)) * b ∈ Q} := by
  apply Set.Subsingleton.finite
  intro c hc d hd
  by_contra hn
  have hs := Q.sub_mem hd hc
  rw [← sub_mul,sub_sub_sub_cancel_left,← sub_smul,smul_mul_assoc,one_mul] at hs
  exact hb ((Q.smul_mem_iff (sub_ne_zero.mpr hn)).mp hs)

theorem finite_avoid (A : Submodule K (J → K)) (u : J → K)
    (hu : u ∈ A) (hh : u*u ∉ A) :
    Set.Finite {c : K | ∃ w ∈ A, (u - c • (1 : J → K)) * w = u} := by
  apply (finite_pencil u (u*u) A hh).subset
  rintro c ⟨w,hw,h⟩
  refine ⟨u + c • w,A.add_mem hu (A.smul_mem _ hw),?_⟩
  rw [mul_add,mul_smul_comm,h,sub_mul,smul_mul_assoc,one_mul,sub_add_cancel]

end Kernel21.D0
#print axioms Kernel21.D0.finite_pencil
#print axioms Kernel21.D0.finite_avoid
