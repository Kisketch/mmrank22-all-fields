import R21.WVisible
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

noncomputable def a := Classical.choose (read_exists f.five.good.1 f.hx)
noncomputable def b := Classical.choose (read_exists f.five.good.1 f.hy)
noncomputable def c := Classical.choose (read_exists f.five.good.1 f.hz)
noncomputable def m (d : Full K) (η : Col K) : Col K →ₗ[K] Word K :=
  d.toCoefficients.alpha.comp (vecMulVecBilin K K η)
theorem ma : m d η f.a = f.x := Classical.choose_spec (read_exists f.five.good.1 f.hx)
theorem mb : m d η f.b = f.y := Classical.choose_spec (read_exists f.five.good.1 f.hy)
theorem mc : m d η f.c = f.z := Classical.choose_spec (read_exists f.five.good.1 f.hz)
theorem abc : LinearIndependent K ![f.a,f.b,f.c] := by
  have he : Submodule.span K (Set.range ![f.x,f.y,f.z]) = M d η := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact f.hx
      · exact f.hy
      · exact f.hz
    · intro w hw
      obtain ⟨a,b,c,rfl⟩ := f.expand w hw
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))
  apply LinearIndependent.of_comp (m d η)
  have hx : (m d η) ∘ ![f.a,f.b,f.c] = ![f.x,f.y,f.z] := by
    funext i
    fin_cases i
    · exact f.ma
    · exact f.mb
    · exact f.mc
  rw [hx]
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change 3 = finrank K (Submodule.span K (Set.range ![f.x,f.y,f.z]))
  rw [he,f.five.dimM]

theorem ab : LinearIndependent K ![f.a,f.b] := by
  have h := f.abc.comp (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc_injective 2)
  have he : ![f.a,f.b,f.c] ∘ (Fin.castSucc : Fin 2 → Fin 3) = ![f.a,f.b] := by
    funext i;fin_cases i <;> rfl
  rwa [he] at h

theorem no_band [IsAlgClosed K] (u : Col K)
    (ha : vecMulVec u f.a ∈ L d η) (hb : vecMulVec u f.b ∈ L d η) : u = 0 := by
  by_contra hn
  have ht := f.five.no_pure_plane u hn (Submodule.span K (Set.range ![f.a,f.b])) (by
    intro v hv
    have hl : Submodule.span K (Set.range ![f.a,f.b]) ≤
        (L d η).comap (vecMulVecBilin K K u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ha
      · exact hb
    exact hl hv)
  rw [finrank_span_eq_card f.ab,Fintype.card_fin] at ht
  omega

theorem read_a (u : Col K) (C : Box K) :
    trace (vecMulVec u f.a * C) = f.row (d.toCoefficients.gamma C) ⬝ᵥ u := by
  rw [f.trace_read,show d.toCoefficients.alpha (vecMulVec η f.a) = f.x from f.ma]
  rfl

theorem read_b (u : Col K) (C : Box K) (hc : d.toCoefficients.gamma C ∈ f.S) :
    trace (vecMulVec u f.b * C) = f.row (d.toCoefficients.gamma C * f.t) ⬝ᵥ u := by
  rw [f.trace_read,show d.toCoefficients.alpha (vecMulVec η f.b) = f.y from f.mb,
    mul_comm _ f.y,(f.coords _ f.onS _ hc).1,mul_right_comm]
  rfl

theorem read_c (u : Col K) (C : Box K) (hc : d.toCoefficients.gamma C ∈ f.S) :
    trace (vecMulVec u f.c * C) = f.row (d.toCoefficients.gamma C * f.t * f.t) ⬝ᵥ u := by
  rw [f.trace_read,show d.toCoefficients.alpha (vecMulVec η f.c) = f.z from f.mc,
    mul_comm _ f.z,(f.coords _ f.onS _ hc).2,
    show d.toCoefficients.gamma C * f.x * f.t * f.t =
      d.toCoefficients.gamma C * f.t * f.t * f.x by ring]
  rfl
end Frame
end R21.W
