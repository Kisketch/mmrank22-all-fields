import R21.WTrack
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

theorem push_grow (t x : Word K) (T : Submodule K (Word K)) :
    grow t (Part T x) = Part (grow t T) x := by
  unfold grow Part
  rw [Submodule.map_sup,← Submodule.map_comp,← Submodule.map_comp]
  congr 2
  apply LinearMap.ext
  intro v
  change (v*x)*t = (v*t)*x
  ring

namespace Frame
variable (f : Frame d η)

theorem grows (T : Submodule K (Word K)) (ht : f.OnJ T) :
    M d η * T = Part (grow f.t (grow f.t T)) f.x := by
  rw [← f.grow_twice T ht,push_grow,push_grow]

theorem stable (T : Submodule K (Word K)) (ht : f.OnJ T) (he : grow f.t T ≤ T) :
    M d η * T = T := by
  have hl := le_mul_of_one_mem _ T f.five.one
  apply (Submodule.eq_of_le_of_finrank_eq hl _).symm
  rw [f.grows T ht,grow_close he,f.dimPart T ht]

theorem strict : f.S < M d η * f.S := by
  refine lt_of_le_not_ge (le_mul_of_one_mem _ _ f.five.one) ?_
  intro hl
  have hs : f.S ≤ code d η := fun w hw => ((f.exactA w).mp hw).1
  have hle : f.S ≤ D d η := (mul_le_iff_le_conductor _ _ _).mp
    (hl.trans (hs.trans (mul_conductor_le _ _)))
  have hcost : finrank K f.S = finrank K f.A + 2 := f.cost
  have hu := (Submodule.finrank_mono hle).trans f.five.dimD.le
  have hb := f.base
  omega

theorem gain : finrank K f.S₁ = finrank K f.S + 1 := by
  have he : grow f.t (grow f.t f.P) = f.S := f.grow_twice _ f.onA
  have hd : finrank K f.P = finrank K f.A := f.dimPart _ f.onA
  have hc : finrank K f.S = finrank K f.A + 2 := f.cost
  have h1 : f.P < grow f.t f.P := by
    refine lt_of_le_not_ge stay ?_
    intro hl
    rw [grow_close hl] at he
    rw [← he] at hc
    omega
  have h2 : grow f.t f.P < grow f.t (grow f.t f.P) := by
    refine lt_of_le_not_ge stay ?_
    intro hl
    have hs := f.strict
    have hstab : f.S₁ ≤ f.S := by
      unfold S₁
      rw [← he]
      have h0 := le_antisymm hl stay
      rw [h0]
      exact hl
    exact hs.not_ge (f.stable _ f.onS hstab).le
  have hh := Submodule.finrank_lt_finrank_of_lt h2
  rw [he,hc] at hh
  have h3 := slow_grow (t := f.t) (B := f.P) (by rw [hd];omega)
  have h4 := slow_grow h3
  rw [he] at h4
  have h5 : f.S < f.S₁ :=
    lt_of_le_not_ge stay (fun hl => f.strict.not_ge (f.stable _ f.onS hl).le)
  exact le_antisymm h4 (Submodule.finrank_lt_finrank_of_lt h5)

theorem next_gain [IsAlgClosed K] : finrank K f.S₂ = finrank K f.S + 2 := by
  have hu : finrank K f.S₂ ≤ finrank K f.S₁ + 1 := slow_grow f.gain.le
  have hgt : f.S₁ < f.S₂ := by
    refine lt_of_le_not_ge stay ?_
    intro he
    have heq := f.stable _ f.onS₁ he
    have hle : M d η * f.S ≤ f.S₁ :=
      (Submodule.mul_le.mpr (fun _ hm _ hw => heq.le (Submodule.mul_mem_mul hm (stay hw))))
    have hdim := Submodule.finrank_lt_finrank_of_lt f.strict
    have hm : M d η * f.S = f.S₁ := Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (by rw [f.gain];exact hdim))
    have hs : f.S₁ ≤ nextCode d η := by
      rw [← hm]
      exact Submodule.mul_le.mpr (fun _ ha w hw => Submodule.mul_mem_mul ha ((f.exactA w).mp hw).1)
    have hc : f.S₁ ≤ closed d η := (mul_le_iff_le_conductor _ _ _).mp (heq.le.trans hs)
    have hb : f.S₁ ≤ f.S := fun w hw => (f.exactA w).mpr
      ⟨(f.five.closure f.pureU).le (hc hw),f.onS₁ _ hw⟩
    exact f.strict.not_ge (hm.le.trans hb)
  have hl := Submodule.finrank_lt_finrank_of_lt hgt
  have hg := f.gain
  omega

end Frame
end R21.W
