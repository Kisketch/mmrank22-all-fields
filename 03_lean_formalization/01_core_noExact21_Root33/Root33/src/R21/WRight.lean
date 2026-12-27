import R21.WPurePlane
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)
noncomputable def linearRow : Word K →ₗ[K] Col K where
  toFun v := f.v₀ ᵥ* readV d v
  map_add' := by intros;rw [map_add,vecMul_add]
  map_smul' := by intros;rw [map_smul,vecMul_smul];rfl

theorem simple_read (s u : Col K) (v : Word K) :
    decode d η v (vecMulVec s u) =
      readV d (v * d.toCoefficients.alpha (vecMulVec η u)) *ᵥ s := by
  simp only [decode,readV,Fintype.linearCombination_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro j _
  have hi : d.toCoefficients.alpha (vecMulVec η u) j = u ⬝ᵥ (d.U j *ᵥ η) :=
    d.toCoefficients.alpha_hyperplaneInput_apply η u j
  rw [Coefficients.physicalContraction_apply,vecMulVec_mulVec,op_smul_eq_smul,
    mulVec_smul,Pi.mul_apply,smul_mulVec,hi,smul_smul]

theorem trace_read (s u : Col K) (C : Box K) :
    trace (vecMulVec s u * C) =
      f.linearRow (d.toCoefficients.gamma C * d.toCoefficients.alpha (vecMulVec η u)) ⬝ᵥ s := by
  have hh : decode d η (d.toCoefficients.gamma C) (vecMulVec s u) = trace (vecMulVec s u * C) • η := by
    funext a
    have h := congrArg (fun X : Box K => trace (X * C))
      (d.physicalContraction_reconstruction η (vecMulVec s u) (Pi.single a 1))
    simpa [decode,Fintype.linearCombination_apply,Coefficients.gamma,traceCoordinates,
      Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,mul_comm] using h
  rw [simple_read] at hh
  change _ = (f.v₀ ᵥ* readV d _) ⬝ᵥ s
  rw [← dotProduct_mulVec,hh,dotProduct_smul,f.hv,smul_eq_mul,mul_one]

theorem represent (w : Word K) (hw : w ∈ f.S) (m : Word K) (hm : m ∈ M d η) :
    ∃ a ∈ f.S₂, a * f.x = w * m := by
  have he : w * m ∈ M d η * f.S := by rw [mul_comm w m];exact Submodule.mul_mem_mul hm hw
  rw [f.grows _ f.onS] at he
  exact he

theorem hits [IsAlgClosed K] (s : Col K) (hs : s ≠ 0) :
    ∃ w ∈ f.S₂, f.row w ⬝ᵥ s ≠ 0 := by
  by_contra! h
  have he (C : Box K) (hc : d.toCoefficients.gamma C ∈ f.S) (u : Col K) :
      trace (vecMulVec s u * C) = 0 := by
    obtain ⟨a,ha,he⟩ := f.represent _ hc _ (read_mem d η u)
    rw [f.trace_read s u C,← he]
    exact h a ha
  have hd : f.S ≤ code d η := fun w hw => ((f.exactA w).mp hw).1
  have hext : ∃ D₀ : Box K, code d η ≤ f.S ⊔ K ∙ d.toCoefficients.gamma D₀ := by
    by_cases hl : code d η ≤ f.S
    · exact ⟨0,hl.trans le_sup_left⟩
    have ht : finrank K (code d η) ≤ finrank K f.S + 1 := by
      have ha : finrank K (code d η) = 5 := f.five.dimE
      have hb := f.size.1
      omega
    obtain ⟨v,hv,hve⟩ := grow_cover (lt_of_le_not_ge hd hl) ht
    obtain ⟨D,hD⟩ := mul_conductor_le _ _ hv
    exact ⟨D,by rw [hD,hve]⟩
  obtain ⟨D₀,hD⟩ := hext
  let r := D₀ *ᵥ s
  let φ := dotProductBilin K K r
  have hdim := φ.finrank_range_add_finrank_ker
  have hu := Submodule.finrank_le φ.range
  rw [Module.finrank_self] at hu
  have hl := f.five.no_pure_plane s hs φ.ker (by
    intro u hu
    apply (mem_traceComplement _ _).mpr
    intro C hc
    obtain ⟨v,hv,w,hw,heq⟩ := Submodule.mem_sup.mp (hD hc)
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hm : d.toCoefficients.gamma (C - b • D₀) ∈ f.S := by
      rw [map_sub,map_smul,← heq,add_sub_cancel_right];exact hv
    have ht := he _ hm u
    have hz : trace (vecMulVec s u * D₀) = 0 := by
      rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec]
      exact hu
    rwa [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,hz,smul_zero,sub_zero] at ht)
  have h3 : finrank K (Col K) = 3 := by simp [Col]
  have hh := hdim.ge.trans (Nat.add_le_add hu hl)
  exact (show ¬ (3:ℕ) ≤ 2 by decide) (h3.ge.trans hh)

end Frame
end R21.W
