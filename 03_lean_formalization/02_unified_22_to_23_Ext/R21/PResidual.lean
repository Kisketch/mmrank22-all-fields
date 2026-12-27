import R21.PMembers
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

def orbit (d : Alg21 K) : List (Alg21 K) :=
  [d,d.rotate,d.rotate.rotate,d.reflect,d.reflect.rotate,d.reflect.rotate.rotate]

theorem cycle_mem {a d : Alg21 K} (h : d ∈ orbit a) : d.rotate ∈ orbit a := by
  simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals repeat' first | exact Or.inl rfl | apply Or.inr | rfl

def ThreeFour (d : Alg21 K) : Prop :=
  ∃ p s q t, Test d p s ∧ Test d q t ∧ (∀ k : K, q ≠ k • p) ∧
    Disjoint (labels d p s) (labels d q t) ∧ (labels d p s).ncard = 3 ∧
    (labels d q t).ncard = 4

def Thin241 (d : Alg21 K) (η : ProfileCol K) : Prop :=
  profile d η = (2,4,1) ∧ ¬ Nonempty (PhysicalAtom d) ∧
    ∃ (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore),
       c.F = coordinateHyperplane η ∧ finrank K (pencil (d.rescale u) η) = 1

def Joint241 (a : Alg21 K) (η : ProfileCol K) : Prop :=
  (∀ d ∈ orbit a, profile d η = (2,4,1) ∧ Nonempty (PhysicalAtom d)) ∧
  ∃ (b : PhysicalAtom a) (c : PhysicalAtom a.rotate) (e : PhysicalAtom a.rotate.rotate)
    (i : Fin 21), b.support ∩ c.support = {i} ∧ c.support ∩ e.support = {i} ∧
      e.support ∩ b.support = {i}

def Residual (a : Alg21 K) (η : ProfileCol K) : Prop :=
  (∃ d ∈ orbit a, profile d η = (3,5,0) ∧ ¬ Two d) ∨
  (∃ d ∈ orbit a, Thin241 d η) ∨
  (∃ d ∈ orbit a, ThreeFour d) ∨ Joint241 a η

def AtColumn (d : Alg21 K) (η : ProfileCol K) : Prop :=
  W72Generic d η ∧ Eight (profile d η) ∧
  ∃ (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore),
    c.F = coordinateHyperplane η ∧
    SquareDifferentialLength21.SquareFullOnEachSupport (d.rescale u) c

theorem residual_of_column [IsAlgClosed K] (a : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hs : ∀ d ∈ orbit a, AtColumn d η) : Residual a η := by
  unfold Residual
  by_cases hw : ∃ d ∈ orbit a, profile d η = (3,5,0) ∧ ¬ Two d
  · exact Or.inl hw
  right
  by_cases ht : ∃ d ∈ orbit a, Thin241 d η
  · exact Or.inl ht
  right
  have hc (d : Alg21 K) (hd : d ∈ orbit a) :
      Two d ∨ profile d η = (2,4,1) ∧ Nonempty (PhysicalAtom d) := by
    obtain ⟨hg,he,u,c,hf,_⟩ := hs d hd
    rcases cases_of_eight d η he u c hf with h|h|h
    · exact Or.inl h
    · exact Or.inl (Classical.byContradiction fun hno => hw ⟨d,hd,h,hno⟩)
    · right
      refine ⟨h,?_⟩
      by_contra hx
      have hl := (anchor_or_line d η hn hg u c hf h).resolve_left hx
      exact ht ⟨d,hd,h,hx,u,c,hf,hl⟩
  have hat (d : Alg21 K) (hd : d ∈ orbit a) : Nonempty (PhysicalAtom d) :=
    (hc d hd).elim Two.atom And.right
  by_cases hp : ∃ d ∈ orbit a, Two d
  · obtain ⟨d,hd,h⟩ := hp
    exact Or.inl ⟨d,hd,h.three_four (hat _ (cycle_mem hd)) (hat _ (cycle_mem (cycle_mem hd)))⟩
  right
  have h0 : a ∈ orbit a := List.mem_cons_self
  obtain ⟨b⟩ := hat a h0
  obtain ⟨c⟩ := hat _ (cycle_mem h0)
  obtain ⟨e⟩ := hat _ (cycle_mem (cycle_mem h0))
  exact ⟨fun d hd => (hc d hd).resolve_left (fun h => hp ⟨d,hd,h⟩),b,c,e,triple_singleton b c e⟩

theorem generic_many (L : List (Alg21 K)) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ ∀ d ∈ L,
      ∀ η, MvPolynomial.eval η q ≠ 0 → W72Generic d η := by
  induction L with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons a L ih =>
    obtain ⟨p,hp,ha⟩ := w72_generic_open a
    obtain ⟨q,hq,hL⟩ := ih
    refine ⟨p*q,mul_ne_zero hp hq,?_⟩
    intro d hd η h
    rw [map_mul] at h
    rcases List.mem_cons.mp hd with rfl|h'
    · exact ha η (left_ne_zero_of_mul h)
    · exact hL d h' η (right_ne_zero_of_mul h)

theorem residual_open [IsAlgClosed K] (a : Alg21 K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, MvPolynomial.eval η p ≠ 0 →
      η ≠ 0 ∧ (∀ d ∈ orbit a, AtColumn d η) ∧ Residual a η := by
  obtain ⟨p,hp,hu⟩ := simultaneous (reduced_of_row seven_rows) (orbit a)
  obtain ⟨q,hq,hg⟩ := generic_many (orbit a)
  refine ⟨p*q,mul_ne_zero hp hq,?_⟩
  intro η h
  rw [map_mul] at h
  obtain ⟨_,_,hs⟩ := hu a List.mem_cons_self
  have hn := (hs η (left_ne_zero_of_mul h)).1
  have hall (d : Alg21 K) (hd : d ∈ orbit a) : AtColumn d η := by
    obtain ⟨t,ht,hh⟩ := hu d hd
    obtain ⟨_,he,hc⟩ := hh η (left_ne_zero_of_mul h)
    exact ⟨hg d hd η (right_ne_zero_of_mul h),he.symm ▸ ht,hc⟩
  exact ⟨hn,hall,residual_of_column a η hn hall⟩

theorem residual_any {U V W : Terms K} (h : Exact21 U V W)
    (q : MvPolynomial (Fin 3) (AlgebraicClosure K)) (hq : q ≠ 0) :
    let a := h.asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ η : ProfileCol (AlgebraicClosure K), η ≠ 0 ∧ MvPolynomial.eval η q ≠ 0 ∧
      (∀ d ∈ orbit a, AtColumn d η) ∧ Residual a η := by
  intro a
  obtain ⟨p,hp,hp'⟩ := residual_open a
  have hex : ∃ η, MvPolynomial.eval η (p*q) ≠ 0 := by
    by_contra! h0
    exact mul_ne_zero hp hq (MvPolynomial.funext (by simpa using h0))
  obtain ⟨η,hη⟩ := hex
  rw [map_mul] at hη
  obtain ⟨hn,ha,hr⟩ := hp' η (left_ne_zero_of_mul hη)
  exact ⟨η,hn,right_ne_zero_of_mul hη,ha,hr⟩

#print axioms residual_of_column
#print axioms residual_open
#print axioms residual_any
end R21.Pure
