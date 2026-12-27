import R21.TDoubleZero
import R21.WStages

set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

theorem gap_frame [IsAlgClosed K] (d : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (hp : p ≠ 0) (h : ∀ η, OpenAt p η → Gap350 d η) :
    ∃ (η : ProfileCol K) (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore),
      let e := d.rescale u
      OpenAt p η ∧ c.F = coordinateHyperplane η ∧ W.Five e η ∧
      W.NoRankTwo e η ∧ W.UniqueWord e η ∧
      ((∃ f : W.Frame e η, finrank K f.S₁ = finrank K f.S + 1 ∧
        finrank K f.S₂ = finrank K f.S + 2) ∨ Nonempty (W.Exceptional e η)) := by
  obtain ⟨η,u,c,hn,hf,hg,hdir⟩ := W.chooseColumn d p hp
  let e := d.rescale u
  obtain ⟨ht,hno⟩ := h η hn
  have he : profile e η = (3,5,0) := (profile_preserved d η u).trans ht
  have hne : ¬ Two e := by
    intro h2
    have hh := h2.rescale (fun i => (u i)⁻¹)
    unfold e at hh
    rw [rescale_inverse] at hh
    exact hno hh
  have h1 := c.one_mem
  rw [hf] at h1
  have h5 : W.Five e η :=
    ⟨hg,h1,congrArg Prod.fst he,congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) he⟩
  have hn2 : W.NoRankTwo e η := by
    intro w hw h2
    apply hne
    apply rank_two_forces_pair e c w
    · rw [hf];exact hw
    · rw [hf];exact h2
  have hu : W.UniqueWord e η := by
    intro w hw v hv hpw hpv
    by_contra hn'
    apply hne
    apply point_pair e c w v
    · rw [hf];exact hw
    · rw [hf];exact hv
    · rw [hf];exact hpw
    · rw [hf];exact hpv
    exact hn'
  have hl (w) (hw : w ∈ W.D e η) (hpw : IsPointWord (W.M e η) w) :
      3 ≤ {j | w j ≠ 0}.ncard := by
    obtain ⟨_,_,_,_,_,_,hs,_⟩ := physical_point_word e rfl c w
      (by rw [hf];exact hw) (by rw [hf];exact hpw)
    exact hs
  refine ⟨η,u,c,hn,hf,h5,hn2,hu,?_⟩
  rcases h5.first hdir hn2 hu hl with frm|exc
  · obtain ⟨f⟩ := frm
    exact Or.inl ⟨f,f.gain,f.next_gain⟩
  exact Or.inr exc

#print axioms gap_frame
end R21.Route


