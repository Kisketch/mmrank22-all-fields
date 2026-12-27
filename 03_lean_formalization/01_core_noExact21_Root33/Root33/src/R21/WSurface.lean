import R21.WFour
set_option autoImplicit false
set_option maxHeartbeats 200000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

noncomputable def restrictL (d : Full K) (η : Col K) :
    activeSpan d η →ₗ[K] (L d η →ₗ[K] Col K) where
  toFun v := v.val.domRestrict (L d η)
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem Five.bulk (h : Five d η) : 15 ≤ finrank K (restrictL d η).ker := by
  let A := activeSpan d η
  let T := (restrictL d η).ker.map A.subtype
  let b := (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 3)).domRestrict (E d η)
  have hin : Function.Injective b := fun _ _ he => Subtype.ext (matrixTracePairing_injective he)
  have hs (v : E d η) (x : Col K) : separableMap b x v ∈ T := by
    have hm : separableMap b x v ∈ A :=
      d.conductorPhysicalSpace_separable_mem η h.good.1 (G d η)
        (fun w hw i hi => ⟨w,hw,hi⟩) v.val v.property x
    refine ⟨⟨_,hm⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    apply LinearMap.ext
    intro X
    funext i
    have hz := (mem_traceComplement _ _).mp X.property v.val v.property
    change trace (X.val * v.val) * x i = 0
    rw [hz,zero_mul]
  have ht := finrank_le_of_separable_maps_and_line b hin ⊤ T η h.good.1
    (fun v => hs v η) (fun v _ => hs v)
  have he : finrank K (E d η) = 5 := (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans h.dimE
  unfold T at ht
  rw [finrank_top,he,Fintype.card_fin,Submodule.finrank_map_subtype_eq] at ht
  exact ht

namespace Frame
variable (f : Frame d η)

theorem decode_in (v : Word K) (hv : v ∈ sel f.J) :
    decode d η v ∈ activeSpan d η := by
  rw [Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j ∈ f.J
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,f.small hj⟩,rfl⟩)
  · rw [hv _ hj,zero_smul]
    exact Submodule.zero_mem _

noncomputable def surface : sel (K := K) f.J →ₗ[K] (L d η →ₗ[K] Col K) :=
  (restrictL d η).comp (((decode d η).domRestrict (sel f.J)).codRestrict _
    (fun v => f.decode_in _ v.property))

theorem dim_parts (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] (g : X →ₗ[k] Y) :
    finrank k g.range + finrank k g.ker = finrank k X := g.finrank_range_add_finrank_ker

private theorem rankBudget (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] [AddCommGroup Y] [Module k Y]
    (A : Submodule k X) (g : A →ₗ[k] Y) (T : Submodule k Y)
    [FiniteDimensional k T] (hl : 15 ≤ finrank k g.ker) (ht : T ≤ g.range) :
    15 + finrank k T ≤ finrank k A := by
  rw [add_comm]
  exact (Nat.add_le_add (Submodule.finrank_mono ht) hl).trans g.finrank_range_add_finrank_ker.le

theorem surface_budget : 15 + finrank K f.surface.range ≤ (G d η).ncard := by
  have ht : f.surface.range ≤ (restrictL d η).range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨_,f.decode_in v.val v.property⟩,rfl⟩
  refine le_trans ?_ (d.toCoefficients.finrank_physicalContractionSpan_le η (G d η))
  exact rankBudget K (Box K →ₗ[K] Col K) (L d η →ₗ[K] Col K) (activeSpan d η)
    (restrictL d η) f.surface.range f.five.bulk ht

noncomputable def move : sel (K := K) f.J →ₗ[K] sel (K := K) f.J where
  toFun v := ⟨v.val*f.t, by
    intro j hj
    rw [Pi.mul_apply,v.property j hj,zero_mul]⟩
  map_add' := by intros;apply Subtype.ext;simp [add_mul]
  map_smul' := by intros;apply Subtype.ext;simp [smul_mul_assoc]

theorem label_shift (j : Fin 21) (hj : j ∈ f.J) (z : f.R) :
    d.toCoefficients.physicalContraction η j (f.back z) =
       f.t j • d.toCoefficients.physicalContraction η j (f.front z) := by
  have ha : f.a ⬝ᵥ (d.U j *ᵥ η) = f.x j :=
    (d.toCoefficients.alpha_hyperplaneInput_apply η f.a j).symm.trans (congrFun f.ma j)
  have hb : f.b ⬝ᵥ (d.U j *ᵥ η) = f.y j :=
    (d.toCoefficients.alpha_hyperplaneInput_apply η f.b j).symm.trans (congrFun f.mb j)
  have hc : f.c ⬝ᵥ (d.U j *ᵥ η) = f.z j :=
    (d.toCoefficients.alpha_hyperplaneInput_apply η f.c j).symm.trans (congrFun f.mc j)
  simp only [front,back,LinearMap.coe_mk,AddHom.coe_mk,Coefficients.physicalContraction_apply,
    add_mulVec,vecMulVec_mulVec,op_smul_eq_smul,ha,hb,hc,f.step j hj,f.step₂ j hj,
    mulVec_add,mulVec_smul,smul_add,smul_smul,pow_two,mul_assoc]

theorem shift_read (v : sel f.J) (z : f.R) :
    decode d η v.val (f.back z) = decode d η (f.move v).val (f.front z) := by
  change decode d η v.val (f.back z) = decode d η (v.val * f.t) (f.front z)
  simp only [decode,Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ f.J
  · rw [f.label_shift j hj,smul_smul]
  · rw [v.property _ hj,zero_mul,zero_smul,zero_smul]

end Frame
end R21.W
