import R21.TTwoRows
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem pair_span (y l w : ProfileCol K) (hy : y ≠ 0) (hl : y ⬝ᵥ l = 0) (hw : y ⬝ᵥ w = 0)
    (hi : LinearIndependent K ![l,w]) (q : ProfileCol K) (hq : y ⬝ᵥ q = 0) :
    ∃ a b : K, a • l + b • w = q := by
  have hd := finrank_coordinateHyperplane_add_one y hy
  rw [Fintype.card_fin] at hd
  have hl' : Submodule.span K (Set.range ![l,w]) ≤ coordinateHyperplane y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hl
    · exact hw
  have he := Submodule.eq_of_le_of_finrank_eq hl' (by
    rw [finrank_span_eq_card hi,Fintype.card_fin]
    exact (show finrank K (coordinateHyperplane y) = 2 from Nat.add_right_cancel hd).symm)
  rw [show Set.range ![l,w] = {l,w} by ext x;simp [or_comm]] at he
  exact Submodule.mem_span_pair.mp (he.symm ▸ (show q ∈ coordinateHyperplane y from hq))

def PlanePair (d : Alg21 K) (η x l w : ProfileCol K) : Prop :=
  ∃ P R : ProfileCol K, η ⬝ᵥ P = 0 ∧ η ⬝ᵥ R = 0 ∧ LinearIndependent K ![P,R] ∧
    ∀ i, (P ⬝ᵥ (d.V i *ᵥ x)) * (l ⬝ᵥ (d.U i *ᵥ η)) +
      (R ⬝ᵥ (d.V i *ᵥ x)) * (w ⬝ᵥ (d.U i *ᵥ η)) = 0

theorem change_rows (x y h f l w : ProfileCol K) (lam : K) (hy : y ≠ 0)
    (hh : η ⬝ᵥ h = 0) (hf : η ⬝ᵥ f = 0) (hhf : LinearIndependent K ![h,f])
    (hl : y ⬝ᵥ l = 0) (hw : y ⬝ᵥ w = 0) (hi : LinearIndependent K ![l,w])
    (hR : TwoRows d η x y h f lam) :
    PlanePair d η x l w := by
  obtain ⟨z,q,hz,hq,hli,hall⟩ := hR
  obtain ⟨a,b,hab⟩ := pair_span y l w hy hl hw hi q hq
  obtain ⟨c,e,hce⟩ := pair_span y l w hy hl hw hi z hz
  let g := h + lam • f
  let P := a • g + c • f
  let R := b • g + e • f
  have hη : η ⬝ᵥ g = 0 := by unfold g;rw [dotProduct_add,dotProduct_smul,hh,hf,smul_zero,zero_add]
  refine ⟨P,R,?_,?_,?_,?_⟩
  · unfold P;rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hη,hf,smul_zero,smul_zero,zero_add]
  · unfold R;rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hη,hf,smul_zero,smul_zero,zero_add]
  · apply LinearIndependent.pair_iff.mpr
    intro u v he
    have he' : (u*a+v*b) • h + ((u*a+v*b)*lam+(u*c+v*e)) • f = 0 := by
      unfold P R g at he
      rw [← he]
      module
    obtain ⟨h1,h2⟩ := LinearIndependent.pair_iff.mp hhf _ _ he'
    rw [h1,zero_mul,zero_add] at h2
    have hdet : a*e-b*c ≠ 0 := by
      intro h0
      have eq : e • q + (-b) • z = 0 := by
        rw [← hab,← hce]
        calc
          _ = (a*e-b*c) • l := by module
          _ = 0 := by rw [h0,zero_smul]
      obtain ⟨he0,hb⟩ := LinearIndependent.pair_iff.mp hli _ _ eq
      have hb0 := neg_eq_zero.mp hb
      rw [he0,zero_smul,add_zero] at hce
      rw [hb0,zero_smul,add_zero] at hab
      have eq' : c • q + (-a) • z = 0 := by rw [← hab,← hce];module
      obtain ⟨hc,_⟩ := LinearIndependent.pair_iff.mp hli _ _ eq'
      exact hli.ne_zero 1 (by change z = 0;rw [← hce,hc,zero_smul])
    constructor
    · apply mul_left_cancel₀ hdet;rw [mul_zero];linear_combination e*h1-b*h2
    · apply mul_left_cancel₀ hdet;rw [mul_zero];linear_combination a*h2-c*h1
  intro i
  have h0 := hall i
  rw [← hab,← hce] at h0
  change (g ⬝ᵥ _) * _ + _ = 0 at h0
  unfold P R
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at h0 ⊢
  linear_combination h0

#print axioms pair_span
#print axioms change_rows
end R21.Pole
