import R21.HChoose
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
def TwoEquations (K : Type*) [Field K] : Prop :=
  ∀ {d : Alg21 K} {η : ProfileCol K}, η ≠ 0 → W72Generic d η →
    ∀ core : d.NormalizedHyperplaneCore, core.F = coordinateHyperplane η →
    profile d η = (2,4,1) →
    ∀ (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K), y ⬝ᵥ a ≠ 0 →
    PairEq d η J a y h f ζ → AxisForm d η J a y →
    LinearIndependent K (d.toCoefficients.physicalContraction η) →
    MatrixDirectionGeneric d.U η → ∀ ξ, 2 ≤ (d.U ξ).rank →
    d.U ξ *ᵥ η ∈ Submodule.span K {y} →
    ∀ u v, y ⬝ᵥ u = 0 → y ⬝ᵥ v = 0 → LinearIndependent K ![u,v] →
      GD.Eqs d η (J.val *ᵥ a) J f u v

namespace Axes
variable (A : Axes d c e ξ i) (H : Data d c e ξ i η)

theorem equations (hth : TwoEquations K) (hg : A.Good η) :
    GD.Eqs d η H.inputAxis H.J H.f c.last (A.side η) := by
  obtain ⟨h1,h2,hi,_⟩ := A.side_pair H hg
  have hr : 2 ≤ ((d.rescale H.u).U ξ).rank := by
    change 2 ≤ ((↑((H.u ξ)⁻¹) : K) • d.U ξ).rank
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (Units.ne_zero (H.u ξ)⁻¹)),A.rank]
  have hy : (d.rescale H.u).U ξ *ᵥ η ∈ Submodule.span K {H.y} := by
    change ((↑((H.u ξ)⁻¹) : K) • d.U ξ) *ᵥ η ∈ _
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ H.hY
  exact H.translate_eqs _ (hth H.hn ((w72_generic_rescale d H.u η).mpr H.hg) H.core H.hf H.ht
    H.J H.a H.y H.h H.f H.z.val H.ha H.hp H.hax H.hli
    (W.direction_scale d η hg.2.1 H.u) ξ hr hy c.last _ h1 h2 hi)

structure Relations (A : Axes d c e ξ i) (H : Data d c e ξ i η) where
  D : ProfileCol K
  R : ProfileCol K
  P : ProfileCol K
  Q : ProfileCol K
  hD : η ⬝ᵥ D = 0
  hR : η ⬝ᵥ R = 0
  hP : η ⬝ᵥ P = 0
  hQ : η ⬝ᵥ Q = 0
  hi : LinearIndependent K ![D,R]
  first : ∀ j, (D ⬝ᵥ (d.V j *ᵥ H.inputAxis)) * (c.last ⬝ᵥ (d.U j *ᵥ η)) =
    (R ⬝ᵥ (d.V j *ᵥ H.inputAxis)) * (A.side η ⬝ᵥ (d.U j *ᵥ η))
  other : ∀ j, (c.last ⬝ᵥ (d.U j *ᵥ η)) *
      (H.f ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ A.side η)) + P ⬝ᵥ (d.V j *ᵥ H.inputAxis)) =
    (A.side η ⬝ᵥ (d.U j *ᵥ η)) *
      (H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) + Q ⬝ᵥ (d.V j *ᵥ H.inputAxis))
  hrr : R ⬝ᵥ (d.V A.r *ᵥ H.inputAxis) = 0
  hrt : R ⬝ᵥ (d.V A.t *ᵥ H.inputAxis) = 0
  hsr : H.Silent Q A.r
  hst : H.Silent Q A.t

theorem relations (hth : TwoEquations K) (hg : A.Good η) :
    Nonempty (Relations A H) := by
  obtain ⟨D,R,P,Q,hD,hR,hP,hQ,hi,h1,h2⟩ := A.equations H hth hg
  obtain ⟨_,_,_,hr,ht⟩ := A.side_pair H hg
  obtain ⟨hr0,hr1,hr2⟩ := H.spoke _ D R P Q h1 h2 A.r (Data.high_read A.hk A.he A.hr A.hrk) hr
  obtain ⟨ht0,ht1,ht2⟩ := H.spoke _ D R P Q h1 h2 A.t (Data.high_read A.hk A.he A.ht A.htk) ht
  exact ⟨⟨D,R,P,Q,hD,hR,hP,hQ,hi,h1,h2,hr0,ht0,⟨hr2,hr1⟩,⟨ht2,ht1⟩⟩⟩

#print axioms equations
#print axioms relations
end Axes
end R21.Solo
