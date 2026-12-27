import R21.WPair
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)
theorem rel_all [IsAlgClosed K] (w : Word K) (hw : w ∈ sel f.J)
    (hl : ∀ m ∈ M d η, readV d (w*m) = 0) : w = 0 := by
  have h0 : decode d η w = 0 := by
    apply Matrix.ext_linearMap
    intro a b
    apply LinearMap.ext_ring
    let y : Col K := Pi.single a 1
    let u : Col K := Pi.single b 1
    change decode d η w (Matrix.single a b 1) = 0
    rw [Matrix.single_eq_single_vecMulVec_single]
    have he := hl _ (read_mem d η u)
    rw [← show readV d (w * d.toCoefficients.alpha (vecMulVec η u)) *ᵥ y = 0 by rw [he,zero_mulVec]]
    simp only [decode,readV,Fintype.linearCombination_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro j _
    have hi : d.toCoefficients.alpha (vecMulVec η u) j = u ⬝ᵥ (d.U j *ᵥ η) :=
      d.toCoefficients.alpha_hyperplaneInput_apply η u j
    rw [Coefficients.physicalContraction_apply,vecMulVec_mulVec,op_smul_eq_smul,
      mulVec_smul,Pi.mul_apply,smul_mulVec,hi,smul_smul]
  have hz (i : Fin 21) (hi : i ∉ G d η) : w i = 0 := hw i (fun hj => hi (f.small hj))
  have he : decode d η w = ∑ j : G d η, w j.val • d.toCoefficients.physicalContraction η j.val := by
    rw [Fintype.linearCombination_apply]
    exact Finset.sum_congr_set (G d η) _ _ (fun _ _ => rfl) (by
      intro j hj
      rw [hz j hj,zero_smul])
  rw [he] at h0
  have hh := Fintype.linearIndependent_iff.mp (f.five.independent f.pureU)
    (fun i : G d η => w i.val) h0
  funext i
  by_cases hi : i ∈ G d η
  · exact hh ⟨i,hi⟩
  · exact hz i hi

theorem triple_zero [IsAlgClosed K] (v : Word K) (hv : v ∈ sel f.J)
    (h0 : readV d v = 0) (h1 : readV d (v*f.t) = 0)
    (h2 : readV d (v*f.t*f.t) = 0) : v = 0 := by
  let w := v / f.x
  have hw : w ∈ sel f.J := by
    intro j hj
    change v j / f.x j = 0
    rw [hv j hj,zero_div]
  have hx : w * f.x = v := by
    funext j
    change v j / f.x j * f.x j = v j
    by_cases hj : j ∈ f.J
    · exact div_mul_cancel₀ _ (f.unit j hj)
    · rw [hv j hj,zero_div,zero_mul]
  have hs : f.OnJ (sel f.J) := fun _ he => he
  obtain ⟨hy,hz⟩ := f.coords _ hs w hw
  rw [hx] at hy hz
  have hn : w = 0 := by
    apply f.rel_all w hw
    intro m hm
    obtain ⟨a,b,c,rfl⟩ := f.expand m hm
    rw [mul_comm,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      mul_comm f.x w,hx,hy,hz,map_add,map_add,map_smul,map_smul,map_smul,h0,h1,h2]
    simp
  rw [← hx,hn,zero_mul]
end Frame
end R21.W
