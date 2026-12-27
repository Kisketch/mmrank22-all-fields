import R21.WSelect
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {i : Fin 21}

structure Frame (d : Full K) (η : Col K) where
  five : Five d η
  pureU : PureOn d η
  A : Submodule K (Word K)
  J : Set (Fin 21)
  small : J ⊆ G d η
  supp : ∀ b ∈ A, ∀ j, b j ≠ 0 → j ∈ J
  exactA : ∀ w, w ∈ M d η * A ↔ w ∈ code d η ∧ ∀ j ∉ J, w j = 0
  card : J.ncard ≤ 3 * finrank K (M d η * A) + 2
  cost : finrank K (M d η * A) = finrank K A + 2
  base : 2 ≤ finrank K A
  x : Word K
  y : Word K
  z : Word K
  t : Word K
  hx : x ∈ M d η
  hy : y ∈ M d η
  hz : z ∈ M d η
  expand : ∀ m ∈ M d η, ∃ a b c : K, a • x + b • y + c • z = m
  unit : ∀ j ∈ J, x j ≠ 0
  step : ∀ j ∈ J, y j = t j * x j
  step₂ : ∀ j ∈ J, z j = t j ^ 2 * x j

theorem Five.bound (h : Five d η) (hp : PureOn d η) : (G d η).ncard ≤ 17 := by
  refine pure_count d _ ?_
  intro j hj
  obtain ⟨r,hr⟩ := hp j hj
  rw [← hr]
  exact Matrix.rank_vecMulVec_le _ _

theorem Five.off [IsAlgClosed K] (h : Five d η) (hp : PureOn d η)
    (s : Slice (M d η) (D d η) i) (hs : ¬ s.conic)
    (hl : ∀ w ∈ D d η, IsPointWord (M d η) w → 3 ≤ {j | w j ≠ 0}.ncard) :
    Nonempty (Frame d η) := by
  let A := cut (D d η) i
  let J : Set (Fin 21) := {j | Active A j}
  obtain ⟨w,hw,hw',_,hall⟩ := s.split_word (h.long hp s) hs
  let I : Set (Fin 21) := {j | w j ≠ 0}
  have hJ : J ⊆ G d η := by
    rintro j ⟨b,hb,hbj⟩
    exact ⟨b,hb.1,hbj⟩
  have haux : I ∪ J ⊆ G d η := Set.union_subset (fun j hj => (hall j).mp hj |>.1) hJ
  have hd : Disjoint I J := Set.disjoint_left.mpr (fun j hj => ((hall j).mp hj).2)
  have hn := (Set.ncard_le_ncard haux).trans (h.bound hp)
  rw [Set.ncard_union_eq hd] at hn
  have hw3 : 3 ≤ I.ncard := hl w hw hw'
  have h4 : finrank K (M d η * A) = 4 := s.four
  have h2 : finrank K A = 2 := s.two
  refine ⟨⟨h,hp,A,J,hJ,fun b hb j hj => ⟨b,hb,hj⟩,?_,by rw [h4];omega,by rw [h4,h2],h2.ge,
    s.x,s.y,s.z,s.param,s.hx,s.hy,s.hz,s.rep h.dimM,s.nz h.dimM h.one,
    fun j hj => (s.values j hj).2.1,fun j hj => (s.values j hj).2.2⟩⟩
  intro v
  constructor
  · intro hv
    have hle : M d η * A ≤ code d η := by
      unfold A
      rw [s.slice_eq]
      exact inf_le_left
    refine ⟨hle hv,?_⟩
    intro j hj
    refine Submodule.mul_induction_on hv ?_ ?_
    · intro m _ b hb
      have hz : b j = 0 := by by_contra he;exact hj ⟨b,hb,he⟩
      rw [Pi.mul_apply,hz,mul_zero]
    · intro a b ha hb
      rw [Pi.add_apply,ha,hb,zero_add]
  · rintro ⟨hv,hz⟩
    unfold A
    rw [s.slice_eq]
    exact ⟨hv,hz i (by rintro ⟨b,hb,hn⟩;exact hn hb.2)⟩

end R21.W
