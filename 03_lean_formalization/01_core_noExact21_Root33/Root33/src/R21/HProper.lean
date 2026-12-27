import R21.HCorrection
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

def Equation (V : Variation F p) (U W B : ProfileCol K) : Prop :=
  ∀ t, V.P t → sideSlope A t • U - A.slope t • W - V.δ t • B ∈ Submodule.span K {t}

theorem equations (j k : Fin 21) (hj : F.InMix j) (hk : F.InMix k) :
    V.Equation (F.signed (F.mainColumn V.r) j - F.signed (F.mainColumn V.r) k)
      (F.signed F.z j - F.signed F.z k) (F.correction j - F.correction k) := by
  intro t ht
  have h := V.diff t ht j k hj hk
  have he : F.motion V.r (V.δ t) t j - F.motion V.r (V.δ t) t k =
      sideSlope A t • (F.signed (F.mainColumn V.r) j - F.signed (F.mainColumn V.r) k) -
      A.slope t • (F.signed F.z j - F.signed F.z k) -
      V.δ t • (F.correction j - F.correction k) := by
    unfold motion
    module
  rwa [he] at h

noncomputable def restrictTo (Q : ProfileCol K → Prop) (hd : R21.Joint.Dense Q) (hP : ∀ t, Q t → V.P t) :
    Variation F p :=
  ⟨Q,V.δ,V.r,V.hr,hd,fun t ht => V.valid t (hP t ht),fun t ht => V.nz t (hP t ht),
    fun t ht => V.good t (hP t ht),fun t ht => V.factor t (hP t ht),
    fun t ht => V.slope t (hP t ht),fun t ht => V.diff t (hP t ht)⟩

theorem exact_zero (U W B : ProfileCol K) (h : V.Equation U W B)
    (he : ∀ t, V.P t → sideSlope A t • U - A.slope t • W - V.δ t • B = 0) :
    B = 0 := by
  by_contra hn
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one B hn
  have hf := V.quotient_reg _ A.hj
  have hg := V.quotient_reg _ A.hi
  have hD : Germ V.P c.first V.δ
      (sideSlope A c.first * (v ⬝ᵥ U) - A.slope c.first * (v ⬝ᵥ W)) := by
    apply ((hf.mul (Germ.const (v ⬝ᵥ U))).sub (hg.mul (Germ.const (v ⬝ᵥ W)))).congr
    intro t ht
    have hh := congrArg (fun z => v ⬝ᵥ z) (he t ht)
    rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,hv,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,dotProduct_zero,sub_eq_zero] at hh
    exact hh
  have hm : sideSlope A c.first = 0 := by unfold sideSlope;rw [V.at_base hD,zero_div]
  have hl : A.slope c.first = 0 := by unfold R21.Solo.Axes.slope;rw [V.at_base hD,zero_div]
  rw [hm,hl,zero_mul,zero_mul,sub_zero] at hD
  exact V.not_double_zero hD

theorem proper_zero (U W B : ProfileCol K) (h : V.Equation U W B)
    (M : Submodule K (ProfileCol K)) (hm : M ≠ ⊤)
    (hin : ∀ t, V.P t → sideSlope A t • U - A.slope t • W - V.δ t • B ∈ M) : B = 0 := by
  have hd := add_open V.dense (perp_open M hm)
  let V' := V.restrictTo _ hd (fun _ ht => ht.1)
  apply V'.exact_zero U W B (fun t ht => h t ht.1)
  intro t ht
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (h t ht.1)
  by_cases hz : r = 0
  · rw [hz,zero_smul] at hr
    exact hr.symm
  have hs := hin t ht.1
  rw [← hr] at hs
  apply (ht.2 _).elim
  simpa only [inv_smul_smul₀ hz] using M.smul_mem r⁻¹ hs

#print axioms equations
#print axioms exact_zero
#print axioms proper_zero
end Variation
end Plane
end Axes
end R21.Solo
