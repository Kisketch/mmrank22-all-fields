import R21.D0Level
set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

def OnSide (x : J → K) (s : Set J) : Prop :=
  (∀ i, x i ≠ 0 → i ∈ s) ∧ (∀ i ∈ s, x i ≠ 0) ∧ ∀ i ∈ s, ∀ j ∈ s, x i = x j

theorem side_of_stable (A Q R : Submodule K (J → K)) (x : J → K)
    (h1 : (1 : J → K) ∈ A) (hn : x ∉ K ∙ (1 : J → K)) (hx : x ∈ A)
    (hA : finrank K A = 2) (hq : ¬Q ≤ R) (hm : ∀ v ∈ Q, x*v ∈ R)
    (s : Set J) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (he : coordinateProjection K s 1 ∈ A)
    (hst : ∀ u ∈ R, coordinateProjection K s u ∈ R) : OnSide x s ∨ OnSide x sᶜ := by
  classical
  obtain ⟨a,b,hab,ha,hb⟩ := local_value h1 hn hx hA s hs ht he
  by_cases h0 : a = 0
  · right
    have hb0 : b ≠ 0 := fun h => hab (h0.trans h.symm)
    exact ⟨fun i h hi => h ((ha _ hi).trans h0),
      fun i hi => (hb i hi).symm ▸ hb0, fun i hi j hj => (hb _ hi).trans (hb _ hj).symm⟩
  by_cases h0' : b = 0
  · left
    refine ⟨?_,fun i hi => (ha i hi).symm ▸ h0,fun i hi j hj => (ha _ hi).trans (ha _ hj).symm⟩
    intro i h
    by_contra hi
    exact h ((hb i hi).trans h0')
  exfalso
  apply hq
  intro v hv
  have h : a⁻¹ • coordinateProjection K s (x*v) +
      b⁻¹ • coordinateProjection K sᶜ (x*v) = v := by
    ext i
    by_cases hi : i ∈ s
    · simp [hi,ha i hi,← mul_assoc,h0]
    · simp [hi,hb i hi,← mul_assoc,h0']
  rw [← h]
  exact R.add_mem (R.smul_mem _ (hst _ (hm v hv)))
    (R.smul_mem _ (coordinateProjection_compl_stable R s hst _ (hm v hv)))

namespace DoubleChart
variable (C : DoubleChart K J)

theorem opposite (s : Set J) (hs : ∀ v ∈ C.R, coordinateProjection K s v ∈ C.R)
    (hr : finrank K C.R = 4) (hx : OnSide C.x s) (hy : OnSide C.y sᶜ) : False := by
  classical
  have h1 := finrank_coordinateSection_add_compl C.R s hs
  rw [hr] at h1
  have h2 := s.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,C.card] at h2
  obtain ⟨h3,h4⟩ := C.costX s hx.1
  obtain ⟨h5,h6⟩ := C.costY sᶜ hy.1
  omega

theorem unstable (eq : C.X = C.Y) (s : Set J) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (he : coordinateProjection K s 1 ∈ C.X) (hr : finrank K C.R = 4) :
    ¬ ∀ v ∈ C.R, coordinateProjection K s v ∈ C.R := by
  classical
  intro hst
  have hX := side_of_stable C.X C.Q C.R C.x C.unitX C.nx C.xX C.rX C.qOut C.xQ s hs ht he hst
  have hY := side_of_stable C.Y C.P C.R C.y C.unitY C.ny C.yY C.rY C.pOut C.yP s hs ht (eq ▸ he) hst
  have hst' := coordinateProjection_compl_stable C.R s hst
  rcases hX with ha|ha <;> rcases hY with hb|hb
  · exact C.split_B s hr hst ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 ht
  · exact C.opposite s hst hr ha hb
  · exact C.opposite sᶜ hst' hr ha (by rwa [compl_compl])
  · exact C.split_B sᶜ hr hst' ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 (by rwa [compl_compl])

theorem Wstable (eq : C.X = C.Y) (hw : finrank K C.W = 3) (s : Set J)
    (hs : s.Nonempty) (ht : sᶜ.Nonempty) (he : coordinateProjection K s 1 ∈ C.X) :
    ∀ v ∈ C.W, coordinateProjection K s v ∈ C.W := by
  classical
  let f := coordinateProjection K s
  have hle : C.W ⊔ C.W.map f ≤ C.R := by
    apply sup_le C.W_le
    rintro _ ⟨v,hv,rfl⟩
    rw [show f v = v * f 1 from coordinateProjection_eq_mul s v,mul_comm]
    exact C.XC (Submodule.mul_mem_mul he ⟨hv.2,C.W_le hv⟩)
  intro v hv
  by_contra hn
  have hlt : C.W < C.W ⊔ C.W.map f := lt_of_le_of_ne le_sup_left
    (fun h => hn (h.ge (Submodule.mem_sup_right ⟨v,hv,rfl⟩)))
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  have hu := Submodule.finrank_mono hle
  have hr := C.rR
  have h4 : finrank K C.R = 4 := by omega
  have hh := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  apply C.unstable eq s hs ht he h4
  rw [← hh]
  intro z hz
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  change f (a + f b) ∈ _
  rw [map_add,show f (f b) = f b from cut_idem s b]
  exact Submodule.mem_sup_right ⟨a+b,C.W.add_mem ha hb,map_add _ _ _⟩

end DoubleChart
end Kernel21.D0