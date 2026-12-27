import R21.WSeparate
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

noncomputable abbrev code (d : Full K) (η : Col K) := M d η * D d η
noncomputable abbrev nextCode (d : Full K) (η : Col K) := M d η * code d η
noncomputable abbrev closed (d : Full K) (η : Col K) := conductor (nextCode d η) (M d η)
noncomputable abbrev decode (d : Full K) (y : Col K) :=
  Fintype.linearCombination K (d.toCoefficients.physicalContraction y)

theorem keep (h : Five d η) (w : Word K) (hw : w ∈ closed d η)
    (j : Fin 21) (hj : j ∉ G d η) : w j = 0 := by
  have hh : 1 * w ∈ nextCode d η := (mem_conductor.mp hw) 1 h.one
  rw [one_mul] at hh
  refine Submodule.mul_induction_on hh ?_ ?_
  · intro m _ v hv
    have he : v j = 0 := by
      refine Submodule.mul_induction_on hv ?_ ?_
      · intro a _ b hb
        have hb' : b j = 0 := by by_contra hn;exact hj ⟨b,hb,hn⟩
        change a j * b j = 0
        rw [hb',mul_zero]
      · intro a b ha hb
        rw [Pi.add_apply,ha,hb,zero_add]
    rw [Pi.mul_apply,he,mul_zero]
  · intro a b ha hb
    rw [Pi.add_apply,ha,hb,zero_add]

theorem decode_code (d : Full K) (η : Col K) (w : Word K) (hw : w ∈ code d η)
    (T : Box K) : ∃ k : K, ∀ y, decode d y w T = k • y := by
  obtain ⟨C,rfl⟩ := mul_conductor_le (M d η) d.toCoefficients.gamma.range hw
  refine ⟨trace (T*C),?_⟩
  intro y
  funext q
  have h := congrArg (fun X : Box K => trace (X * C))
    (d.physicalContraction_reconstruction y T (Pi.single q 1))
  simpa [decode,Fintype.linearCombination_apply,Coefficients.gamma,traceCoordinates,
    Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,mul_comm] using h

theorem PureOn.flip_read (hp : PureOn d η) (u v y s : Col K) (i : Fin 21)
    (hi : i ∈ G d η) (hu : d.toCoefficients.alpha (vecMulVec η u) = 1) :
    d.toCoefficients.physicalContraction y i (vecMulVec s v) =
      d.toCoefficients.alpha (vecMulVec η v) i •
        d.toCoefficients.physicalContraction y i (vecMulVec s u) := by
  have hv := d.toCoefficients.alpha_hyperplaneInput_apply η v i
  have h0 := d.toCoefficients.alpha_hyperplaneInput_apply η u i
  rw [hyperplaneInput_val] at hv h0
  rw [hu,Pi.one_apply] at h0
  obtain ⟨a,ha⟩ := hp.scale i hi y
  rw [ha,hv]
  simp only [LinearMap.smul_apply,Coefficients.physicalContraction_apply,vecMulVec_mulVec,
    op_smul_eq_smul,mulVec_smul,← h0,one_smul,smul_comm a]

theorem PureOn.simple (hp : PureOn d η) (h : Five d η) (w : Word K)
    (hw : w ∈ closed d η) (s v : Col K) :
    ∃ k : K, ∀ y, decode d y w (vecMulVec s v) = k • y := by
  obtain ⟨u,hu⟩ := read_exists h.good.1 h.one
  have hl (b : Word K) (hb : b ∈ nextCode d η) :
      ∃ k : K, ∀ y, decode d y b (vecMulVec s u) = k • y := by
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro m hm a ha
      obtain ⟨t,rfl⟩ := read_exists h.good.1 hm
      obtain ⟨k,hk⟩ := decode_code d η a ha (vecMulVec s t)
      refine ⟨k,?_⟩
      intro y
      rw [← hk]
      simp only [decode,Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ G d η
      · rw [hp.flip_read u t y s i hi hu,Pi.mul_apply,smul_smul,mul_comm]
      · have hz : a i = 0 := keep h a
          (mem_conductor.mpr (fun _ hm' => Submodule.mul_mem_mul hm' ha)) i hi
        rw [Pi.mul_apply,hz,mul_zero,zero_smul,zero_smul]
    · rintro a b ⟨k,hk⟩ ⟨l,hl⟩
      exact ⟨k+l,fun y => by rw [map_add,LinearMap.add_apply,hk,hl,add_smul]⟩
  obtain ⟨k,hk⟩ := hl _ ((mem_conductor.mp hw) _ (read_mem d η v))
  refine ⟨k,?_⟩
  intro y
  rw [← hk]
  simp only [decode,Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ G d η
  · rw [hp.flip_read u v y s i hi hu,Pi.mul_apply,smul_smul,mul_comm]
  · rw [Pi.mul_apply,keep h w hw i hi,mul_zero,zero_smul,zero_smul]

end R21.W
