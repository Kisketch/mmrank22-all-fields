import R21.HMixedDiff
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

noncomputable def signed (F : Plane A) (z : ProfileCol K) (j : Fin 21) :=
  (F.Y (A.observed j))⁻¹ • (d.V j *ᵥ z)
noncomputable def correction (F : Plane A) (j : Fin 21) :=
  (F.X (A.observed j))⁻¹ • (d.V j *ᵥ F.z - F.Y (A.observed j) • (d.V F.k *ᵥ F.z))
noncomputable def sideSlope (A : Axes d c e ξ i) (t : ProfileCol K) :=
  (A.side t ⬝ᵥ (d.U A.j *ᵥ t)) / A.primary A.j t
noncomputable def mainColumn (F : Plane A) (r : K) := F.z - r • e.first
noncomputable def motion (F : Plane A) (r δ : K) (t : ProfileCol K) (j : Fin 21) :=
  sideSlope A t • F.signed (F.mainColumn r) j - A.slope t • F.signed F.z j - δ • F.correction j

theorem motion_formula (H : Data d c e ξ i η) (hg : A.Good η) (a b r δ : K)
    (hr : d.V A.k *ᵥ F.z = r • (d.V A.k *ᵥ e.first))
    (hs : H.secondAxis = a • F.z + b • A.x) (j : Fin 21) (hm : F.InMix j) :
    F.residual H δ j = a • F.motion r δ η j - (δ*b) • c.first := by
  let X := F.X (A.observed j)
  let Y := F.Y (A.observed j)
  have h0 : d.V j *ᵥ H.secondAxis - Y • (d.V F.k *ᵥ H.secondAxis) =
      a • (d.V j *ᵥ F.z - Y • (d.V F.k *ᵥ F.z)) + X • (b • c.first) := by
    rw [hs,mulVec_add,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul,
      F.mixed_expand j hm]
    unfold X Y
    module
  have hi : (δ/X) • (X • (b • c.first)) = (δ*b) • c.first := by
    rw [smul_smul,div_mul_cancel₀ _ (show X ≠ 0 from hm.2.1),smul_smul]
  change Y⁻¹ • (d.V j *ᵥ A.transColumn H) - (δ/X) •
    (d.V j *ᵥ H.secondAxis - Y • (d.V F.k *ᵥ H.secondAxis)) = _
  rw [h0,smul_add,hi,F.trans_formula H hg a b r hr hs,mulVec_smul,mulVec_sub,
    mulVec_smul,mulVec_smul]
  unfold motion correction signed mainColumn sideSlope X Y
  simp only [div_eq_mul_inv]
  module

theorem motion_diff (hg : A.Good η) (ht : F.Z η ≠ 0) (hR : E.R ⬝ᵥ F.B 1 = 0)
    (a b r : K) (ha : a ≠ 0) (hr : d.V A.k *ᵥ F.z = r • (d.V A.k *ᵥ e.first))
    (hs : H.secondAxis = a • F.z + b • A.x)
    (j k : Fin 21) (hm : F.InMix j) (hn : F.InMix k)
    (hj : A.primary j η ≠ 0) (hk : A.primary k η ≠ 0) :
    F.motion r (E.delta F.B) η j - F.motion r (E.delta F.B) η k ∈ Submodule.span K {η} := by
  have hh := F.mixed_diff E hg ht hR j k hm hn hj hk
  rw [F.motion_formula H hg a b r _ hr hs j hm,F.motion_formula H hg a b r _ hr hs k hn,
    sub_sub_sub_cancel_right,← smul_sub] at hh
  simpa only [inv_smul_smul₀ ha] using (Submodule.span K {η}).smul_mem a⁻¹ hh

#print axioms motion_formula
#print axioms motion_diff
end Plane
end Axes
end R21.Solo
