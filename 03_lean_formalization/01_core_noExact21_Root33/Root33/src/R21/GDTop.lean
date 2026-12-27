import R21.TSingleAxis
import R21.GDRead

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

open R21.Pole
variable {i j k : Fin 21}

theorem three_support (c : PhysicalAtom d.rotate)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hk : k ∈ c.support)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ z ∈ c.support, z ≠ i → z ≠ j → z = k := by
  have hsub : ({i,j,k} : Set (Fin 21)) ⊆ c.support := by
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have he := Set.eq_of_subset_of_ncard_le hsub (by
    rw [show c.support.ncard = 3 from c.card_support]
    simp [Set.ncard_insert_of_notMem,hij,hik,hjk])
  intro z hz h1 h2
  rw [← he] at hz
  simpa [h1,h2] using hz

theorem visible_word (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (ax : AxisForm d η J a y) (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (hp : a ⬝ᵥ b.first = 0) (hk : k ∈ c.support) (hb : k ∈ b.support)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hik : i ≠ k) (hij : i ≠ j)
    (hv : d.V j *ᵥ (J.val *ᵥ a) ≠ 0)
    (w : firstD d η) (hw : w.val k = 0)
    (hfree : ∀ u, input d η u * w.val = 0 → u = 0) : w.val i ≠ 0 := by
  intro hz
  have hne : c.last ⬝ᵥ b.first ≠ 0 := (b.inter_nonempty_iff c).mp (adjacent b c)
  obtain ⟨v,hv',he⟩ := next_row c i hi
  have h0 : i ∉ b.support := fun hi' => hik (adjacent_unique b c ⟨hi',hi⟩ ⟨hb,hk⟩)
  obtain ⟨r,hr⟩ := parallel_from_squares J a b.first c.last v ha hp hne (by
    intro q hq
    rw [← he]
    exact blind hn core hf ht b k hb w hw hfree i h0 hz _
      (square_mem J a y ha hy ht ax q (Or.inr hq)))
  have hr0 : r ≠ 0 := fun h => hv' (by rw [hr,h,zero_smul])
  rw [hr] at he
  exact hij (unique_read d c _ i hi r hr0 he j hj hv).symm

theorem top_nonzero (hn : η ≠ 0) (J : (Mat K)ˣ) (a y : ProfileCol K)
    (ha : a ≠ 0) (hy : y ≠ 0) (ax : AxisForm d η J a y) (c : PhysicalAtom d.rotate)
    (w : firstD d η) (hfree : ∀ u, input d η u * w.val = 0 → u = 0)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hk : k ∈ c.support)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hw : w.val k = 0)
    (hwi : w.val i ≠ 0) (hx : d.V i *ᵥ (J.val *ᵥ a) ≠ 0)
    (hind : LinearIndependent K ![d.U i *ᵥ η,d.U j *ᵥ η]) :
    c.last ⬝ᵥ y ≠ 0 := by
  intro hzero
  let x := J.val *ᵥ a
  obtain ⟨u,_,hui,huj,_,_⟩ := two_independent_dual_rows _ _ hind
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one c.first c.first_ne_zero
  let C := sliceMap d η w u
  obtain ⟨r,_,hr⟩ := on_x hn J a y ha hy ax w hfree
  have hc (l) : trace (d.W l * C) = (u ⬝ᵥ (d.U l *ᵥ η)) * w.val l := by
    change d.toCoefficients.gamma (sliceMap d η w u) l = _
    rw [sliceMap,LinearMap.comp_apply,gamma_conductorMatrix,Pi.mul_apply,
      Coefficients.alpha_hyperplaneInput_apply]
  have he := d.trace_identity c.test (vecMulVec x z) C
  rw [Finset.sum_eq_single i] at he
  · have hL : trace (C * vecMulVec x z * c.test) = 0 := by
      rw [Matrix.mul_assoc,show c.test = vecMulVec c.first c.last from rfl,
        vecMulVec_mul_vecMulVec,hz,one_smul,mul_vecMulVec,trace_vecMulVec,
        show C *ᵥ x = _ from hr u,smul_dotProduct,dotProduct_comm y,hzero,smul_zero]
    rw [hL,hc,hui,one_mul] at he
    obtain ⟨l,hl⟩ := c.U_mem hi
    change vecMulVec c.first l = d.V i at hl
    have hv : trace (d.V i * vecMulVec x z) ≠ 0 := by
      rw [← hl,vecMulVec_mul_vecMulVec,vecMulVec_smul,trace_smul,trace_vecMulVec,dotProduct_comm c.first,hz,
        smul_eq_mul,mul_one]
      intro h0
      exact hx (by change d.V i *ᵥ x = 0;rw [← hl,vecMulVec_mulVec,h0,op_smul_eq_smul,zero_smul])
    exact mul_ne_zero (mul_ne_zero (show trace (d.U i * c.test) ≠ 0 from hi) hv) hwi he.symm
  · intro l _ hli
    by_cases hcl : l ∈ c.support
    · rw [hc]
      by_cases hlj : l = j
      · rw [hlj,huj,zero_mul,mul_zero]
      · rw [three_support c hi hj hk hij hik hjk l hcl hli hlj,hw,mul_zero,mul_zero]
    · rw [show trace (d.U l * c.test) = 0 from not_ne_iff.mp hcl,zero_mul,zero_mul]
  · simp

end R21.GD


