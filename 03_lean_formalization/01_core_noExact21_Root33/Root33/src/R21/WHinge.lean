import R21.WStill
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

theorem realize (w : Word K) (hw : w ∈ f.S) (y : Col K) :
    decode d η (w * f.r y) = decode d y w := by
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ f.J
  · have he : d.toCoefficients.physicalContraction y j =
        f.r y j • d.toCoefficients.physicalContraction η j := by
      apply LinearMap.ext
      intro T
      rw [Coefficients.physicalContraction_apply,f.actual j hj y,LinearMap.smul_apply,
        Coefficients.physicalContraction_apply,mulVec_smul,mulVec_smul]
    rw [he,Pi.mul_apply,smul_smul]
  · rw [Pi.mul_apply,f.onS _ hw j hj,zero_mul,zero_smul,zero_smul]

theorem realize_C (C : Box K) (y : Col K) (T : Box K) :
    decode d y (d.toCoefficients.gamma C) T = trace (T*C) • y := by
  funext q
  have h := congrArg (fun X : Box K => trace (X * C))
    (d.physicalContraction_reconstruction y T (Pi.single q 1))
  simpa [decode,Fintype.linearCombination_apply,Coefficients.gamma,traceCoordinates,
    Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,mul_comm] using h

theorem hinging [IsAlgClosed K] (hb : Bounds d) (w : Word K) (hw : w ∈ f.S₁)
    (y : Col K) (T : Box K) (ht : T ∈ L d η) : decode d η (w*f.r y) T = 0 := by
  have h0 (v : Word K) (hv : v ∈ f.S) (X : Box K) (hX : X ∈ L d η) :
      decode d η (v*f.r y) X = 0 := by
    rw [f.realize v hv y]
    obtain ⟨C,rfl⟩ := mul_conductor_le _ _ ((f.exactA _).mp hv).1
    have hC : C ∈ E d η := ((f.exactA _).mp hv).1
    rw [realize_C,(mem_traceComplement _ _).mp hX C hC,zero_smul]
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hv
  let b : sel (K := K) f.J := ⟨a * f.r y,by
    intro i hi
    rw [Pi.mul_apply,f.onS _ ha i hi,zero_mul]⟩
  have hh : f.surface b = 0 := LinearMap.ext (fun X => h0 a ha X.val X.property)
  have he := DFunLike.congr_fun (f.still hb b hh) (⟨T,ht⟩ : L d η)
  change decode d η (a * f.r y * f.t) T = 0 at he
  change decode d η ((u + a * f.t) * f.r y) T = 0
  rw [add_mul,mul_right_comm a,map_add,LinearMap.add_apply,h0 u hu T ht,he,zero_add]

theorem coefficient [IsAlgClosed K] (hb : Bounds d) (w : Word K) (hw : w ∈ f.K₁)
    (y : Col K) (k : Fin 3) :
    ∃ C : Box K, d.toCoefficients.gamma C ∈ f.K₁ ⊓ f.S ∧
      ∀ T : Box K, decode d η (w*f.r y) T k = trace (T*C) := by
  let u := w*f.r y
  let g := (LinearMap.proj k : Col K →ₗ[K] K).comp (decode d η u)
  obtain ⟨C,hC,_⟩ := exists_unique_trace_representation g
  obtain ⟨hw1,hx,hz⟩ := (f.pair_iff w).mp hw
  have hg (T : Box K) : decode d η u T k = trace (T*C) := hC T
  have hm : d.toCoefficients.gamma C ∈ f.S := by
    rw [f.all_code hb]
    change C ∈ E d η
    rw [fixed f.five f.pureU,Coefficients.mem_supportedTests]
    intro j hj
    change trace (d.W j * C) = 0
    rw [← hg]
    exact congrFun (f.hinging hb w hw1 y _ (out_mem ⟨j,hj⟩)) k
  refine ⟨C,⟨(f.pair_iff _).mpr ⟨stay hm,?_,?_⟩,hm⟩,hg⟩
  · funext l
    have h := hg (vecMulVec (Pi.single l 1) f.a)
    rw [simple_read,f.read_a] at h
    have he : u * d.toCoefficients.alpha (vecMulVec η f.a) = w * f.x * f.r y := by
      change u * m d η f.a = _
      rw [f.ma];unfold u;ring
    rw [he,f.moment_read w (stay hw1) y,hx,dotProduct_single_one] at h
    simpa using h.symm
  · funext l
    have h := hg (vecMulVec (Pi.single l 1) f.b)
    rw [simple_read,f.read_b _ _ hm] at h
    have he : u * d.toCoefficients.alpha (vecMulVec η f.b) = w * f.t * f.x * f.r y := by
      change u * m d η f.b = _
      rw [f.mb]
      funext j
      by_cases hj : j ∈ f.J
      · simp only [u,Pi.mul_apply,f.step _ hj];ring
      · simp [u,f.onS₁ _ hw1 j hj]
    rw [he,f.moment_read _ (shift hw1) y,hz,dotProduct_single_one] at h
    simpa using h.symm
end Frame
end R21.W
