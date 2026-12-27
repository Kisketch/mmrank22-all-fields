import R21.WHinge
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

theorem unique_decode [IsAlgClosed K] (v : Word K) (hv : v ∈ sel f.J)
    (he : decode d η v = 0) : v = 0 := by
  have hz (i : Fin 21) (hi : i ∉ G d η) : v i = 0 := hv i (fun hj => hi (f.small hj))
  have heq : decode d η v = ∑ j : G d η, v j.val • d.toCoefficients.physicalContraction η j.val := by
    rw [Fintype.linearCombination_apply]
    exact Finset.sum_congr_set (G d η) _ _ (fun _ _ => rfl) (by
      intro j hj
      rw [hz j hj,zero_smul])
  rw [heq] at he
  have hh := Fintype.linearIndependent_iff.mp (f.five.independent f.pureU)
    (fun i : G d η => v i.val) he
  funext i
  by_cases hi : i ∈ G d η
  · exact hh ⟨i,hi⟩
  · exact hz i hi

theorem factor [IsAlgClosed K] (hb : Bounds d) (b : Word K) (hb₁ : b ∈ f.K₁ ⊓ f.S)
    (hb₀ : b ≠ 0) (w : Word K) (hw : w ∈ f.K₁) (y : Col K) :
    ∃ z : Col K, w * f.r y = b * f.r z := by
  have hl : K ∙ b ≤ f.K₁ ⊓ f.S := by rw [Submodule.span_singleton_le_iff_mem];exact hb₁
  have he := Submodule.eq_of_le_of_finrank_eq hl (by rw [f.bottom hb,finrank_span_singleton hb₀])
  obtain ⟨C,hC⟩ := mul_conductor_le _ _ ((f.exactA _).mp hb₁.2).1
  have hex (k : Fin 3) : ∃ z : K, ∀ T : Box K, decode d η (w*f.r y) T k = z * trace (T*C) := by
    obtain ⟨D,hD,hT⟩ := f.coefficient hb w hw y k
    rw [← he] at hD
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hD
    have hdc : D = z • C := d.gamma_injective (by rw [map_smul,hC,hz])
    exact ⟨z,fun T => by rw [hT,hdc,Matrix.mul_smul,trace_smul,smul_eq_mul]⟩
  choose z hz using hex
  refine ⟨z,sub_eq_zero.mp (f.unique_decode _ ?_ ?_)⟩
  · intro j hj
    have h1 := f.onS₁ _ ((f.pair_iff _).mp hw).1 j hj
    have h2 := f.onS _ hb₁.2 j hj
    simp [h1,h2]
  · rw [map_sub,sub_eq_zero,f.realize b hb₁.2 z]
    apply LinearMap.ext
    intro T
    funext k
    have ht : decode d z b T = trace (T*C) • z := by
      rw [← hC]
      exact realize_C C z T
    rw [ht,hz k T,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem base_full [IsAlgClosed K] (hb : Bounds d) (b : Word K)
    (hb₁ : b ∈ f.K₁ ⊓ f.S) (hb₀ : b ≠ 0) (i : Fin 21) (hi : i ∈ f.J) : b i ≠ 0 := by
  obtain ⟨w,hw,hw0⟩ := f.visible hb i hi
  obtain ⟨z,hz⟩ := f.factor hb b hb₁ hb₀ w hw η
  intro he
  rw [f.unit_r,mul_one] at hz
  exact hw0 (by rw [hz,Pi.mul_apply,he,zero_mul])
end Frame
end R21.W
