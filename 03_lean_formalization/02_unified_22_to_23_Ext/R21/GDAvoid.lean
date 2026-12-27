import R21.GDSample

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

theorem separate_two (X Y : ProfileCol K) :
    ∃ g : ProfileCol K, g ≠ 0 ∧ g ⬝ᵥ X = 0 ∧ g ⬝ᵥ Y = 0 := by
  have choose (v : ProfileCol K) (hv : v ≠ 0) :
      ∃ g f : ProfileCol K, v ⬝ᵥ g = 0 ∧ v ⬝ᵥ f = 0 ∧ LinearIndependent K ![g,f] := by
    have hr := finrank_coordinateHyperplane_add_one v hv
    rw [Fintype.card_fin] at hr
    have h2 : finrank K (coordinateHyperplane v) = 2 := Nat.add_right_cancel hr
    obtain ⟨g,hg,f,hf,hgf⟩ := independent_in_plane _ h2.ge
    exact ⟨g,f,hg,hf,hgf⟩
  by_cases hx : X = 0
  · subst X
    by_cases hy : Y = 0
    · subst Y
      exact ⟨1,one_ne_zero,dotProduct_zero _,dotProduct_zero _⟩
    obtain ⟨g,f,hg,_,hi⟩ := choose Y hy
    exact ⟨g,hi.ne_zero 0,dotProduct_zero _,by rwa [dotProduct_comm]⟩
  obtain ⟨g,f,hg,hf,hi⟩ := choose X hx
  by_cases h : g ⬝ᵥ Y = 0
  · exact ⟨g,hi.ne_zero 0,by rwa [dotProduct_comm],h⟩
  refine ⟨(f ⬝ᵥ Y) • g + (-(g ⬝ᵥ Y)) • f,?_,?_,?_⟩
  · intro he;exact h (neg_eq_zero.mp (LinearIndependent.pair_iff.mp hi _ _ he).2)
  · rw [dotProduct_comm,dotProduct_add,dotProduct_smul,dotProduct_smul,hg,hf,smul_zero,smul_zero,add_zero]
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  ring

theorem miss_two {P : ProfileCol K → Prop} (hd : R21.Joint.Dense P) (X Y : ProfileCol K) :
    R21.Joint.Dense (fun η => P η ∧ ∀ a b z : K, a • X - b • Y = z • η → a • X = b • Y) := by
  obtain ⟨g,hg,hx,hy⟩ := separate_two X Y
  have hL : readForm (1 : Mat K) g ≠ 0 := by
    intro he
    apply hg
    funext m
    have hm : g ⬝ᵥ ((1 : Mat K) *ᵥ Pi.single m 1) = 0 := DFunLike.congr_fun he _
    rwa [one_mulVec,dotProduct_single_one] at hm
  intro q hq
  obtain ⟨η,hη,hP,hn⟩ := dense_avoid hd _ hL q hq
  change g ⬝ᵥ ((1 : Mat K) *ᵥ η) ≠ 0 at hn
  rw [one_mulVec] at hn
  refine ⟨η,hη,hP,?_⟩
  intro a b z hz
  have hh := congrArg (fun v => g ⬝ᵥ v) hz
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,hx,hy,smul_zero,smul_zero,
    sub_zero,smul_eq_mul] at hh
  exact sub_eq_zero.mp (hz.trans (by rw [(mul_eq_zero.mp hh.symm).resolve_right hn,zero_smul]))

end R21.GD

