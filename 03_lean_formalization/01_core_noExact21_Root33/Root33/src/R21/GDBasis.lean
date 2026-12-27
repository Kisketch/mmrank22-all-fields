import R21.GDUnique

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

structure Axes (C : Chart A) where
  α : ProfileCol K
  β : ProfileCol K
  δ : ProfileCol K
  hα : α ⬝ᵥ c.first = 1
  hβ : β ⬝ᵥ c.first = 0
  hδ : δ ⬝ᵥ c.first = 0
  hαr : α ⬝ᵥ C.V A.r = 0
  hβr : β ⬝ᵥ C.V A.r = 1
  hδr : δ ⬝ᵥ C.V A.r = 0
  hn : δ ≠ 0
  hp : LinearIndependent K ![c.first,C.V A.r]

theorem basis [IsAlgClosed K] : Nonempty C.Axes := by
  obtain ⟨α,β,hα,hαr,hβ,hβr⟩ := two_independent_dual_rows _ _ C.right_pair
  obtain ⟨δ,hn,hδ,hδr⟩ := separate_two c.first (C.V A.r)
  exact ⟨⟨α,β,δ,hα,hβ,hδ,hαr,hβr,hδr,hn,C.right_pair⟩⟩

namespace Axes
variable {C : Chart A} (b : Axes C)

theorem decomp (v : ProfileCol K) (h : b.δ ⬝ᵥ v = 0) :
    v = (b.α ⬝ᵥ v) • c.first + (b.β ⬝ᵥ v) • C.V A.r := by
  have hm : v ∈ twoAxisRowSpace b.δ := h
  rw [← two_independent_q_annihilators_span _ _ _ b.hn b.hδ b.hδr b.hp,
    show Set.range (![c.first,C.V A.r] : Fin 2 → ProfileCol K) = {c.first,C.V A.r}
      by ext z;simp [eq_comm,or_comm]] at hm
  obtain ⟨x,y,he⟩ := Submodule.mem_span_pair.mp hm
  rw [← he]
  simp only [dotProduct_add,dotProduct_smul,b.hα,b.hβ,b.hαr,b.hβr,
    smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]

theorem values (D v : ProfileCol K) (hD : η ⬝ᵥ D = 0) :
    (b.δ ⬝ᵥ η) * (D ⬝ᵥ v) =
      ((b.δ ⬝ᵥ η) * (b.α ⬝ᵥ v) - (b.δ ⬝ᵥ v) * (b.α ⬝ᵥ η)) * (D ⬝ᵥ c.first) +
      ((b.δ ⬝ᵥ η) * (b.β ⬝ᵥ v) - (b.δ ⬝ᵥ v) * (b.β ⬝ᵥ η)) * (D ⬝ᵥ C.V A.r) := by
  let w := (b.δ ⬝ᵥ η) • v - (b.δ ⬝ᵥ v) • η
  have hw : b.δ ⬝ᵥ w = 0 := by
    unfold w
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have he := congrArg (fun u => D ⬝ᵥ u) (b.decomp w hw)
  rw [dotProduct_comm] at hD
  simpa only [w,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,hD,mul_zero,sub_zero] using he

noncomputable abbrev a (m : Fin 21) := b.α ⬝ᵥ C.V m
noncomputable abbrev u (m : Fin 21) := b.β ⬝ᵥ C.V m
noncomputable abbrev z (m : Fin 21) := b.δ ⬝ᵥ C.V m

def Good (b : Axes C) (η : ProfileCol K) : Prop :=
  Nonempty (C.Sample η) ∧ b.δ ⬝ᵥ η ≠ 0 ∧ ∀ m, C.E m ≠ 0 → C.E m η ≠ 0

theorem good [IsAlgClosed K] : R21.Joint.Dense b.Good := by
  have hL : readForm (1 : Mat K) b.δ ≠ 0 := by
    intro he
    apply b.hn
    funext m
    have hm : b.δ ⬝ᵥ ((1 : Mat K) *ᵥ Pi.single m 1) = 0 := DFunLike.congr_fun he _
    rwa [one_mulVec,dotProduct_single_one] at hm
  intro p hp
  obtain ⟨t,ht,⟨h,hn⟩,he⟩ := avoid_all (dense_avoid C.dense _ hL) C.E p hp
  change b.δ ⬝ᵥ ((1 : Mat K) *ᵥ t) ≠ 0 at hn
  rw [one_mulVec] at hn
  exact ⟨t,ht,h,hn,he⟩

noncomputable def point (h : b.Good η) : C.Sample η := Classical.choice h.1
noncomputable def slope (b : Axes C) (η : ProfileCol K) : K :=
  if h : b.Good η then ((b.point h).R ⬝ᵥ c.first) / ((b.point h).D ⬝ᵥ C.V A.r) else 0

theorem evaluate (h : b.Good η) :
    let s := b.point h
    s.D ⬝ᵥ C.V A.r ≠ 0 ∧ s.R ⬝ᵥ C.V A.r = 0 ∧ b.slope η ≠ 0 ∧
    b.slope η * (s.D ⬝ᵥ C.V A.r) = s.R ⬝ᵥ c.first := by
  let s := b.point h
  have hh := s.eq A.r
  rw [C.right_m,zero_mul] at hh
  have h0 := (mul_eq_zero.mp hh.symm).resolve_left (h.2.2 _ C.right_e)
  have hn : s.D ⬝ᵥ C.V A.r ≠ 0 := by
    intro he
    obtain ⟨v,hv⟩ := two_q_annihilators_detect_line b.δ _ _ s.D b.hn b.hδ b.hδr b.hp s.hDp he
    have he' := s.hD
    rw [hv,dotProduct_smul,smul_eq_mul,dotProduct_comm] at he'
    exact s.hi.ne_zero 0 (show s.D = 0 from by rw [hv,(mul_eq_zero.mp he').resolve_right h.2.1,zero_smul])
  rw [slope,dif_pos h]
  exact ⟨hn,h0,div_ne_zero s.hRp hn,div_mul_cancel₀ _ hn⟩

end Axes
end Chart
end Coords
end R21.GD

