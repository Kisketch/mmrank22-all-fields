import R21.D0Slice
import MMRank.PointClassBudget

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators

namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

theorem trace_flip (M : Mat K) (u v : Vec K) :
    trace (Mᵀ * vecMulVec u v) = trace (M * vecMulVec v u) := by
  have h : trace (Mᵀ * vecMulVec u v) = trace (M * (vecMulVec u v)ᵀ) :=
    trace_transpose_mul M (vecMulVec u v)ᵀ
  rwa [transpose_vecMulVec] at h

omit [Fintype I] in
theorem supp_flip (U : I → Mat K) (u v : Vec K) :
    supp (fun i => (U i)ᵀ) u v = supp U v u := by
  ext i
  simp only [supp, Set.mem_ofPred_eq, trace_flip]

theorem separate {a u : Vec K} (ha : a ≠ 0) (hu : u ∉ K ∙ a) :
    ∃ c : Vec K, a ⬝ᵥ c = 0 ∧ u ⬝ᵥ c = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_dotProduct_eq_one a ha
  have hne : u ≠ (u ⬝ᵥ ρ) • a := fun h => hu (Submodule.mem_span_singleton.mpr ⟨_, h.symm⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let b := Pi.single i (1 : K) - a i • ρ
  have hab : a ⬝ᵥ b = 0 := by
    rw [dotProduct_comm]
    simp [b, sub_dotProduct, smul_dotProduct, hρ]
  have hub : u ⬝ᵥ b ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    simpa [b, dotProduct_sub, dotProduct_smul, mul_comm] using (sub_ne_zero.mpr hi)
  refine ⟨(u ⬝ᵥ b)⁻¹ • b, ?_, ?_⟩
  · rw [dotProduct_smul, hab, smul_zero]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hub]

namespace Pair
variable {d : Alg K I} (p : Pair d)

def swap : Pair d.rotate.reflect where
  q := p.r
  a := p.z
  z := p.a
  r := p.q
  hq := p.hr
  ha := p.hz
  hz := p.ha
  hr := p.hq
  left := by
    change (supp (fun i => (d.V i)ᵀ) p.r p.z).ncard = 3
    rw [supp_flip, p.right]
  right := by
    change (supp (fun i => (d.U i)ᵀ) p.a p.q).ncard = 3
    rw [supp_flip, p.left]
  sep := by
    change Disjoint (supp (fun i => (d.V i)ᵀ) p.r p.z) (supp (fun i => (d.U i)ᵀ) p.a p.q)
    rw [supp_flip, supp_flip]
    exact p.sep.symm

theorem swap_J : p.swap.J = p.J := by
  change (supp (fun i => (d.V i)ᵀ) p.r p.z ∪ supp (fun i => (d.U i)ᵀ) p.a p.q)ᶜ = _
  rw [supp_flip, supp_flip, Set.union_comm]
  rfl

def DX (u : Vec K) := p.J ∩ supp d.U p.q u
def DY (v : Vec K) := p.J ∩ supp d.V v p.r

theorem swap_DX (v : Vec K) : p.swap.DX v = p.DY v := by
  unfold DX DY
  rw [p.swap_J]
  exact congrArg (fun s => p.J ∩ s) (supp_flip d.V p.r v)

theorem rowsF : Submodule.span K ((fun i => (d.W i)ᵀ) '' p.F) =
    fixedColumnSpace (Q := Fin 3) p.a := by
  refine d.reflect.rotate.span_eq_fixedColumnSpace_of_minimal_gamma_support
    p.F p.a p.ha p.q p.hq ?_ (by rw [F, p.left, Fintype.card_fin])
  intro i hi
  change trace ((d.U i)ᵀ * vecMulVec p.a p.q) = 0
  rw [trace_flip]
  exact Classical.byContradiction hi

theorem outside_F {i : I} (hi : i ∈ p.F) (c y : Vec K) (hc : p.a ⬝ᵥ c = 0) :
    trace (d.W i * vecMulVec c y) = 0 := by
  have hm : (d.W i)ᵀ ∈ fixedColumnSpace (Q := Fin 3) p.a := by
    rw [← p.rowsF]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  obtain ⟨w, hw⟩ := hm
  change vecMulVec p.a w = (d.W i)ᵀ at hw
  have he := congrArg Matrix.transpose hw
  rw [transpose_transpose, transpose_vecMulVec] at he
  rw [← he, outer_mul, hc, zero_smul, trace_zero]

theorem column_DX (u : Vec K) (hu : u ∉ K ∙ p.a) :
    fixedColumnSpace (Q := Fin 3) p.q ≤ Submodule.span K (d.V '' p.DX u) := by
  classical
  obtain ⟨c, hc, hcu⟩ := separate p.ha hu
  rintro _ ⟨y, rfl⟩
  change vecMulVec p.q y ∈ _
  have h := d.rotate.rotate.exact_formula (vecMulVec c y) (vecMulVec p.q u)
  rw [outer_mul, hcu, one_smul] at h
  rw [h, Coefficients.evaluate]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ p.DX u
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  change (trace (d.W i * vecMulVec c y) * trace (d.U i * vecMulVec p.q u)) • d.V i ∈ _
  by_cases hf : i ∈ p.F
  · rw [p.outside_F hf c y hc, zero_mul, zero_smul]
    exact Submodule.zero_mem _
  have hz : trace (d.U i * vecMulVec p.q u) = 0 := by
    by_contra hn
    apply hi
    refine ⟨?_, hn⟩
    rintro (hf' | hh)
    · exact hf hf'
    · exact hn (p.vanishH hh p.q u p.orth)
  rw [hz, mul_zero, zero_smul]
  exact Submodule.zero_mem _

theorem count_DX (len : Fintype.card I = 21) (u : Vec K) (hu : u ∉ K ∙ p.a) :
    4 ≤ (p.DX u).ncard := by
  classical
  have lo := p.column_DX u hu
  have hd := Submodule.finrank_mono lo
  rw [finrank_fixedColumnSpace p.hq, Fintype.card_fin] at hd
  have hi : finrank K (Submodule.span K (d.V '' p.DX u)) ≤ (p.DX u).ncard :=
    d.rotate.finrank_span_coefficients_le_ncard _
  by_contra h
  have eq := Submodule.eq_of_le_of_finrank_eq lo (by
    rw [finrank_fixedColumnSpace p.hq, Fintype.card_fin]
    omega)
  have hs : Submodule.span K (d.V '' (p.F ∪ p.DX u)) ≤ fixedColumnSpace (Q := Fin 3) p.q := by
    rw [Set.image_union, Submodule.span_union, p.pureF, ← eq, sup_idem]
  have hb := d.rotate.point_class_budget rfl rfl rfl p.q p.hq (p.F ∪ p.DX u) hs
  have ht := (p.F ∪ p.DX u).ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, len] at ht
  have hdj : Disjoint p.F (p.DX u) := Set.disjoint_left.mpr fun _ hf hx => hx.1 (Or.inl hf)
  have hh := Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _)
  rw [show p.F.ncard = 3 from p.left] at hh
  dsimp only at hb
  omega

theorem count_DY (len : Fintype.card I = 21) (v : Vec K) (hv : v ∉ K ∙ p.z) :
    4 ≤ (p.DY v).ncard := by
  rw [← p.swap_DX]
  exact p.swap.count_DX len v hv

end Pair
end Kernel21.D0