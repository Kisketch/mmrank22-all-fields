import R21.WOn
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

theorem Five.frame [IsAlgClosed K] (h : Five d η) (hp : PureOn d η)
    (i : Fin 21) (s : Slice (M d η) (D d η) i)
    (hl : ∀ w ∈ D d η, IsPointWord (M d η) w → 3 ≤ {j | w j ≠ 0}.ncard) :
    Nonempty (Frame d η) := by
  by_cases hc : s.conic
  · exact h.on hp s hc
  · exact h.off hp s hc hl

structure Exceptional (d : Full K) (η : Col K) where
  five : Five d η
  target : Fin 21
  slice : Slice (M d η) (D d η) target
  point : Word K
  hp : point ∈ D d η
  word : IsPointWord (M d η) point
  nz : point target ≠ 0
  bad : ¬ PureOn d η

theorem Five.first [IsAlgClosed K] (h : Five d η)
    (hg : MatrixDirectionGeneric d.U η)
    (hn : NoRankTwo d η) (hu : UniqueWord d η)
    (hl : ∀ w ∈ D d η, IsPointWord (M d η) w → 3 ≤ {j | w j ≠ 0}.ncard) :
    Nonempty (Frame d η) ∨ Nonempty (Exceptional d η) := by
  obtain ⟨i,⟨s⟩,hc⟩ := h.select hn hu
  by_cases hp : PureOn d η
  · exact Or.inl (h.frame hp i s hl)
  rcases hc with hr|⟨w,hw,hp',hi⟩
  · exact False.elim (hp (fun j hj => h.pure hg hr j hj))
  · exact Or.inr ⟨⟨h,i,s,w,hw,hp',hi,hp⟩⟩

end R21.W
