import R21.WNode
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

theorem Five.equal_high (h : Five d η) (hg : MatrixDirectionGeneric d.U η)
    (i j : Fin 21) (hi : High d η i) (he : d.U j *ᵥ η = d.U i *ᵥ η) : d.U j = d.U i := by
  obtain ⟨u,y,hu,hy⟩ := hi
  change d.toCoefficients.alpha (hyperplaneInput η u).val i = 0 at hu
  change d.toCoefficients.alpha (hyperplaneInput y u).val i ≠ 0 at hy
  rw [Coefficients.alpha_hyperplaneInput_apply] at hu hy
  have hgen := hg i j (by intro a b;rw [he,mul_comm])
  have hdot (x : Col K) (a : Fin 3) :
      (u ⬝ᵥ (d.U i *ᵥ x)) * (d.U j *ᵥ x) a = (u ⬝ᵥ (d.U j *ᵥ x)) * (d.U i *ᵥ x) a := by
    simp only [dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_assoc,hgen x b a];ring
  have hn : d.U i *ᵥ η ≠ 0 := by
    obtain ⟨v,hv⟩ := read_exists h.good.1 h.one
    have hv' := congrFun hv i
    change d.toCoefficients.alpha (hyperplaneInput η v).val i = 1 at hv'
    rw [Coefficients.alpha_hyperplaneInput_apply] at hv'
    intro hz
    rw [hz,dotProduct_zero] at hv'
    exact zero_ne_one hv'
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have hall (x : Col K) : u ⬝ᵥ (d.U i *ᵥ x) = u ⬝ᵥ (d.U j *ᵥ x) := by
    have ht := hdot (η+x) a
    simp only [mulVec_add,he,dotProduct_add,hu,zero_add,Pi.add_apply,mul_add] at ht
    rw [hdot x a] at ht
    exact mul_right_cancel₀ ha (add_right_cancel ht)
  have eqn (x : Col K) (hx : u ⬝ᵥ (d.U i *ᵥ x) ≠ 0) : d.U j *ᵥ x = d.U i *ᵥ x := by
    funext a
    have ht := hdot x a
    rw [← hall x] at ht
    exact mul_left_cancel₀ hx ht
  suffices hallx : ∀ x, d.U j *ᵥ x = d.U i *ᵥ x by
    ext a b
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using congrFun (hallx (Pi.single b 1)) a
  intro x
  by_cases hx : u ⬝ᵥ (d.U i *ᵥ x) = 0
  · have ht := eqn (y+x) (by rw [mulVec_add,dotProduct_add,hx,add_zero];exact hy)
    rw [mulVec_add,mulVec_add,eqn y hy] at ht
    exact add_left_cancel ht
  · exact eqn x hx

end R21.W
