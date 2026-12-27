import R21.HAtBase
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

noncomputable def pairForm (u v z : ProfileCol K) : Form K :=
  (v ⬝ᵥ z) • dotProductBilin K K u - (u ⬝ᵥ z) • dotProductBilin K K v

theorem pair_eval (u v z t : ProfileCol K) :
    pairForm u v z t = (v ⬝ᵥ z)*(u ⬝ᵥ t) - (u ⬝ᵥ z)*(v ⬝ᵥ t) := by
  rw [pairForm,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  rfl

theorem quotient_reg (j : Fin 21) (hj : j ∈ c.support) :
    let g := fun t => (A.side t ⬝ᵥ (d.U j *ᵥ t)) / A.primary j t
    Germ V.P c.first g (g c.first) := by
  intro g
  have hn := primary_p (A := A) j hj
  have hq : GD.Regular (fun t => A.side t ⬝ᵥ (d.U j *ᵥ t)) :=
    ⟨A.along j,fun t => A.along_eval t j⟩
  apply (Germ.lin (A.primary j)).solve (Germ.reg hq) hn
  intro t ht
  exact mul_div_cancel₀ _ ((V.valid t ht).2.1.2.2.1 j hj)

include V in
theorem correction_dir (j k : Fin 21) (hj : F.InMix j) (hk : F.InMix k) :
    F.correction j - F.correction k ∈ Submodule.span K {c.first} := by
  let B := F.correction j - F.correction k
  let U := F.signed (F.mainColumn V.r) j - F.signed (F.mainColumn V.r) k
  let W := F.signed F.z j - F.signed F.z k
  by_contra hB
  have hi : LinearIndependent K ![B,c.first] := by
    rw [linearIndependent_fin2]
    exact ⟨c.first_ne_zero,fun q he => hB (Submodule.mem_span_singleton.mpr ⟨q,he⟩)⟩
  obtain ⟨v,u,hv,hv',hu,hu'⟩ := two_independent_dual_rows _ _ hi
  have hD : pairForm u v B c.first ≠ 0 := by
    rw [pair_eval,hv,hv',hu,hu',one_mul,zero_mul,sub_zero]
    exact one_ne_zero
  have hμ : Germ V.P c.first (sideSlope A) (sideSlope A c.first) := V.quotient_reg _ A.hj
  have hlam : Germ V.P c.first A.slope (A.slope c.first) := V.quotient_reg _ A.hi
  have hEq (t) (ht : V.P t) : pairForm u v B t * V.δ t =
      sideSlope A t * pairForm u v U t - A.slope t * pairForm u v W t := by
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (V.diff t ht j k hj hk)
    have he : q • t = sideSlope A t • U - A.slope t • W - V.δ t • B := by
      rw [hq]
      unfold U W B motion
      module
    have h1 := congrArg (fun a => u ⬝ᵥ a) he
    have h2 := congrArg (fun a => v ⬝ᵥ a) he
    simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul] at h1 h2
    rw [pair_eval,pair_eval,pair_eval]
    linear_combination (u ⬝ᵥ t) * h2 - (v ⬝ᵥ t) * h1
  have hd := (Germ.lin (pairForm u v B)).solve
    ((hμ.mul (Germ.lin (pairForm u v U))).sub (hlam.mul (Germ.lin (pairForm u v W)))) hD V.δ hEq
  have hm : sideSlope A c.first = 0 := by unfold sideSlope;rw [V.at_base hd,zero_div]
  have hl : A.slope c.first = 0 := by unfold R21.Solo.Axes.slope;rw [V.at_base hd,zero_div]
  rw [hm,hl,zero_mul,zero_mul,sub_zero,zero_div] at hd
  exact V.not_double_zero hd

#print axioms quotient_reg
#print axioms correction_dir
end Variation
end Plane
end Axes
end R21.Solo
