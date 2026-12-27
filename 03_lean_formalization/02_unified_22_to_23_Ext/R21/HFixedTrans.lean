import R21.HCommonLine
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

def RepeatAt (F : Plane A) (p : MvPolynomial (Fin 3) K) (j : Fin 21) (t : ProfileCol K) : Prop :=
  F.At p t ∧ A.primary j t ≠ 0 ∧
    ∃ (H : Data d c e ξ i t) (E : Relations A H),
      E.R ⬝ᵥ F.B 1 = 0 ∧ (∃ r s : K, r ≠ 0 ∧ s ≠ 0 ∧ H.secondAxis = r • F.z + s • A.x) ∧
      E.delta F.B ≠ 0 ∧ d.V j *ᵥ A.transColumn H = 0 ∧ H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) ≠ 0

theorem aligned_label {a : Alg21 K} (ho : OffAnchor a p) (hd : d ∈ orbit a)
    (hD : R21.Joint.Dense (F.At p)) (j : Fin 21) (hji : j ≠ i)
    (hX : F.X (A.observed j) ≠ 0) (hY : F.Y (A.observed j) = 0) (hZ : F.Z (A.observed j) = 0)
    (hA : A.primary j ≠ 0) : R21.Joint.Dense (F.RepeatAt p j) := by
  let v := F.X (A.observed j)
  have hv : A.observed j = v • c.first := by
    have he := expand_basis F.B (A.observed j)
    change _ = v • F.B 0 + F.Y (A.observed j) • F.B 1 + F.Z (A.observed j) • F.B 2 at he
    rwa [hY,hZ,zero_smul,zero_smul,add_zero,add_zero,F.h0] at he
  obtain ⟨θ,_,hp,_,_,H,_⟩ := hD 1 one_ne_zero
  have hj : j ∉ c.support := fun h => primary_p (A := A) j h (F.off_p hD j hji hX)
  have hr := ((ho.1.1.1.1.1 θ hp).2 _ (cycle_mem hd)).1
  have hi := outside_read H.hn H.b c e i A.hi hr j hj
  obtain ⟨r,hr0,hri⟩ := input_visible A
  let M := d.V j - (v/r) • d.V i
  have hx : M *ᵥ A.x = 0 := by
    unfold M
    rw [sub_mulVec,smul_mulVec,hri,smul_smul,div_mul_cancel₀ _ hr0,
      show d.V j *ᵥ A.x = _ from hv,sub_self]
  have hs := add_open (dense_avoid hD _ hA) (matrix_avoid M A.x A.hx hx)
  have hT := add_test hs ((d.V j *ᵥ θ) ⨯₃ c.first)
  intro q hq
  obtain ⟨t,ht,⟨⟨hF,hjt⟩,hm⟩,hc⟩ := hT q hq
  have hkeep := hF
  obtain ⟨_,hg,_,T,E,hR,hS,hδ,_⟩ := hF
  have h0 := shared_trans A T hg E j v hX hv hjt _ hm
  have hq' : T.f ⬝ᵥ (d.V j *ᵥ θ) ≠ 0 := by
    intro hz
    obtain ⟨s,he⟩ := cross_along _ _ T.f (T.hp.2.2.1.ne_zero 1) hz T.hfp
    apply hc (crossProduct_ne_zero_iff_linearIndependent.mpr hi)
    rw [he,dotProduct_comm,dotProduct_smul,T.hp.2.1,smul_zero]
  exact ⟨t,ht,hkeep,hjt,T,E,hR,hS,hδ,h0,repeat_nonzero A T hg j v hv h0 θ hq'⟩

theorem fixed_trans {j : Fin 21} (hD : R21.Joint.Dense (F.RepeatAt p j))
    (v : K) (he : A.observed j = v • c.first) :
    ∃ z : ProfileCol K, z ≠ 0 ∧ d.V i *ᵥ z = 0 ∧ d.V j *ᵥ z = 0 ∧
      ∀ t, F.RepeatAt p j t → ∀ H : Data d c e ξ i t, d.V j *ᵥ A.transColumn H = 0 →
        ∃ r : K, r ≠ 0 ∧ A.transColumn H = r • z := by
  obtain ⟨t,_,⟨_,hg,_⟩,_,H,_,_,_,_,hz,hn⟩ := hD 1 one_ne_zero
  refine ⟨A.transColumn H,trans_ne H hg,A.across_kills H hg,hz,?_⟩
  intro u hu T ht
  obtain ⟨r,hr⟩ := common_line A H hg j hn _ (A.across_kills T hu.1.2.1) ht v he hz
  change A.transColumn T = r • A.transColumn H at hr
  exact ⟨r,fun h0 => trans_ne T hu.1.2.1 (by rw [hr,h0,zero_smul]),hr⟩

#print axioms aligned_label
#print axioms fixed_trans
end Plane
end Axes
end R21.Solo
