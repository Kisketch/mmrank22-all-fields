import R21.AxisZero
import MMRank.AnnihilatorCapacity
set_option autoImplicit false
set_option maxHeartbeats 800000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

noncomputable abbrev sand (d : Alg21 K) (η : ProfileCol K) :=
  d.toCoefficients.physicalContractionSpan η Set.univ

theorem mem_sand (d : Alg21 K) (η : ProfileCol K) (i : Fin 21) :
    d.toCoefficients.physicalContraction η i ∈ sand d η :=
  Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩

theorem band_cost (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (a x y : ProfileCol K) (ha : a ≠ 0) (hxy : LinearIndependent K ![x,y])
    (L : Submodule K (sand d η))
    (hl : ∀ Q ∈ L, Q.val (vecMulVec x a) ∈ Submodule.span K {η} ∧
      Q.val (vecMulVec y a) ∈ Submodule.span K {η}) :
    4 + finrank K L ≤ finrank K (sand d η) := by
  let F := coordinateHyperplane η
  let W := sand d η
  let f : (F × F) →ₗ[K] (W →ₗ[K] K) := {
    toFun := fun r => {
      toFun := fun Q => r.1.val ⬝ᵥ Q.val (vecMulVec x a) + r.2.val ⬝ᵥ Q.val (vecMulVec y a)
      map_add' := by intros; simp [dotProduct_add]; ring
      map_smul' := by intros; simp [dotProduct_smul]; ring }
    map_add' := by intros; ext; simp [add_dotProduct];ring
    map_smul' := by intros; ext; simp [smul_dotProduct];ring }
  let m := d.toCoefficients.alpha (vecMulVec η a)
  have hm : m ∈ d.toCoefficients.alphaOn core.F := by
    rw [hf]
    exact ⟨_,(hyperplaneInput η a).property,rfl⟩
  have hm0 : m ≠ 0 := by
    intro hz
    have he : (hyperplaneInput η a).val = 0 := d.alpha_injective (hz.trans (map_zero _).symm)
    exact ha (hyperplaneInput_injective η hn ((show hyperplaneInput η a = 0 from
      Subtype.ext he).trans (map_zero _).symm))
  have hin : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨r,s⟩ hz
    let B := vecMulVec x r.val + vecMulVec y s.val
    have hprod : m * d.toCoefficients.beta B = 0 := by
      funext i
      have h := DFunLike.congr_fun hz (⟨_,mem_sand d η i⟩ : W)
      change r.val ⬝ᵥ d.toCoefficients.physicalContraction η i (vecMulVec x a) +
        s.val ⬝ᵥ d.toCoefficients.physicalContraction η i (vecMulVec y a) = 0 at h
      rw [Coefficients.physicalContraction_rankOne,Coefficients.physicalContraction_rankOne,
        ← mul_add] at h
      simpa only [m,B,Pi.mul_apply,map_add,Pi.add_apply,Pi.zero_apply] using h
    have hb := (core.full_nz m hm _ ⟨B,rfl⟩ hprod).resolve_left hm0
    have hzB : B = 0 := d.beta_injective (hb.trans (map_zero _).symm)
    obtain ⟨u,v,hux,huy,hvx,hvy⟩ := two_independent_dual_rows x y hxy
    have hr := congrArg (fun A : Mat K => u ᵥ* A) hzB
    have hs := congrArg (fun A : Mat K => v ᵥ* A) hzB
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simpa [B,vecMul_add,vecMul_vecMulVec,hux,huy] using hr
    · simpa [B,vecMul_add,vecMul_vecMulVec,hvx,hvy] using hs
  have hk (r : F × F) : L ≤ (f r).ker := by
    intro Q hQ
    obtain ⟨hx,hy⟩ := hl Q hQ
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨e,he⟩ := Submodule.mem_span_singleton.mp hy
    have hr (t : F) : t.val ⬝ᵥ η = 0 := by rw [dotProduct_comm];exact t.property
    change r.1.val ⬝ᵥ Q.val (vecMulVec x a) + r.2.val ⬝ᵥ Q.val (vecMulVec y a) = 0
    rw [← hb,← he,dotProduct_smul,dotProduct_smul,hr,hr,smul_zero,smul_zero,add_zero]
  have h := MMRank.finrank_le_annihilator_capacity (K := K) (V := ↥W) (W := K) (Z := ↥F × ↥F) L (⊤ : Submodule K K) f hin (fun _ => le_top) hk
  have hF : finrank K F = 2 := by
    have hh := core.codim_one
    rw [Fintype.card_fin,hf] at hh
    change finrank K F + 1 = 3 at hh
    omega
  rw [Module.finrank_prod,hF,finrank_top,Module.finrank_self,mul_one] at h
  change 2 + 2 ≤ finrank K (sand d η) - finrank K L at h
  omega

#print axioms band_cost
end R21.Pure
