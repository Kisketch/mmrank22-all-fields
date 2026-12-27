import R21.TPin
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem one_spare (c : PhysicalAtom d.rotate) (k i : Fin 21)
    (hk : k ∈ c.support) (hi : i ∈ c.support) (hne : k ≠ i) :
    ∃ g e : ProfileCol K,
      (∀ v, (∀ j ∈ c.support, j ≠ i → d.V j *ᵥ v = 0) → g ⬝ᵥ v = 0) ∧
      (∀ v, d.V i *ᵥ v = 0 → d.V k *ᵥ v = 0 → v = (g ⬝ᵥ v) • e) := by
  obtain ⟨j,hj,hjk,hji⟩ : ∃ j ∈ c.support, j ≠ k ∧ j ≠ i := by
    by_contra! hn
    have hle : c.support ⊆ {k,i} := fun j hj =>
      by by_cases hh : j = k; exact Or.inl hh;exact Or.inr (hn j hj hh)
    have hh := Set.ncard_le_ncard hle (Set.toFinite _)
    have hc : c.support.ncard = 3 := c.card_support
    rw [hc,Set.ncard_pair hne] at hh
    omega
  have hall : ∀ l ∈ c.support, l ≠ j → l = k ∨ l = i := by
    have he : ({j,k,i} : Set (Fin 21)) = c.support := by
      apply Set.eq_of_subset_of_ncard_le (show ({j,k,i} : Set (Fin 21)) ⊆ c.support from by
        intro l hl
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl
        rcases hl with rfl|rfl|rfl <;> assumption)
      rw [show c.support.ncard = 3 from c.card_support,Set.ncard_insert_of_notMem
        (by simp [hjk,hji]) (Set.toFinite _),Set.ncard_pair hne]
    rw [← he];simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ c.first_ne_zero
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ c.last_ne_zero
  let wj := trace (d.U j * c.test)
  refine ⟨r ᵥ* d.V j,wj • (d.W j *ᵥ s),?_,?_⟩
  · intro v hv
    rw [← dotProduct_mulVec,hv j hj hji,dotProduct_zero]
  intro v hvi hvk
  have he : vecMulVec v c.last = (wj * (r ⬝ᵥ (d.V j *ᵥ v))) • d.W j := by
    have h := d.exact_formula c.test (vecMulVec v r)
    change vecMulVec v r * vecMulVec c.first c.last =
      ∑ l, (trace (d.U l * c.test) * trace (d.V l * vecMulVec v r)) • d.W l at h
    rw [vecMulVec_mul_vecMulVec,hr,one_smul,Finset.sum_eq_single j] at h
    · rw [h,mul_vecMulVec,trace_vecMulVec,dotProduct_comm r]
    · intro l _ hlj
      by_cases hl : l ∈ c.support
      · have hz : d.V l *ᵥ v = 0 := by rcases hall l hl hlj with rfl|rfl;exact hvk;exact hvi
        rw [mul_vecMulVec,hz,zero_vecMulVec,trace_zero,mul_zero,zero_smul]
      rw [show trace (d.U l * c.test) = 0 from not_ne_iff.mp hl,zero_mul,zero_smul]
    · simp
  have h := congrArg (fun A : Mat K => A *ᵥ s) he
  change vecMulVec v c.last *ᵥ s = _ at h
  rw [vecMulVec_mulVec,op_smul_eq_smul,dotProduct_comm c.last,hs,one_smul,smul_mulVec] at h
  rw [← dotProduct_mulVec,smul_smul,mul_comm]
  exact h

theorem annihilate_pivot (hn : η ≠ 0) (w : firstD d η)
    (hw : ∀ u, input d η u * w.val = 0 → u = 0)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y)
    (c : PhysicalAtom d.rotate) (i : Fin 21) (hi : i ∈ c.support)
    (hiy : d.U i *ᵥ η ∈ Submodule.span K {y})
    (hz : ∀ j ∈ c.support, j ≠ i → a ⬝ᵥ (d.U j *ᵥ η) = 0)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (hsi : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0)
    (hyi : a ⬝ᵥ (d.U i *ᵥ η) ≠ 0)
    (b : ProfileCol K) (hb : y ⬝ᵥ b = 0) : d.V i *ᵥ (J.val *ᵥ b) = 0 := by
  let C := d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)
  have hC := top_column hn w J a y hy h i hiy (fun eq => hsi (by rw [eq,dotProduct_zero]))
  obtain ⟨h0,_,hG,_⟩ := fixed_axis hn w hw a ha c i hi hC hz hli hsi
  have hwi : w.val i ≠ 0 := by
    intro e
    apply ha
    apply free_all_columns d η hn w hw c.first c.first_ne_zero
    intro j hj
    exact hG j ⟨hj,fun e' => hj (e'.symm ▸ e)⟩
  have hγ (j) : d.toCoefficients.gamma C j = (a ⬝ᵥ (d.U j *ᵥ η)) * w.val j := by
    unfold C;rw [gamma_conductorMatrix,Pi.mul_apply,Coefficients.alpha_hyperplaneInput_apply]
  have hP := pin_one c i C (by intro j hj he;rw [hγ,hz j hj he,zero_mul])
  have hc0 : d.toCoefficients.gamma C i ≠ 0 := by rw [hγ];exact mul_ne_zero hyi hwi
  have hα : d.toCoefficients.alpha c.test i ≠ 0 := hi
  obtain ⟨k,hk⟩ := block_top d η hn J a y hy h w
  have hzero : C *ᵥ (J.val *ᵥ b) = 0 := by
    unfold C
    rw [mulVec_mulVec,hk,smul_mulVec,vecMulVec_mulVec,hb]
    simp
  have he : (d.toCoefficients.gamma C i * d.toCoefficients.alpha c.test i) •
      (d.V i *ᵥ (J.val *ᵥ b)) = 0 := by
    rw [← smul_mulVec,← hP,← mulVec_mulVec,hzero,mulVec_zero]
  exact (smul_eq_zero.mp he).resolve_left (mul_ne_zero hc0 hα)

#print axioms one_spare
#print axioms annihilate_pivot
end R21.Pole
