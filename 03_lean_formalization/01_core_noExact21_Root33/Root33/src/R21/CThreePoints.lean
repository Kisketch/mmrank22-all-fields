import R21.CTangent

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {D : Submodule K (Mat K)}
  {x y : Fin 3 → Fin 3 → K}

def Separate (x : Fin 3 → Fin 3 → K) : Prop :=
  ∀ i j, i ≠ j → x j ∉ K ∙ x i

def PolarTriple (D : Submodule K (Mat K)) (x y : Fin 3 → Fin 3 → K) : Prop :=
  (∀ i, Polar D (x i) (y i)) ∧ Separate x ∧ Separate y ∧
    ∀ i, 2 ≤ finrank K (touch D (x i) (y i))

theorem PolarTriple.dual (h : PolarTriple D x y) : PolarTriple (transposeSpace D) y x := by
  refine ⟨fun i => (h.1 i).dual,h.2.2.1,h.2.1,?_⟩
  intro i
  rw [touch_dual,trans_dim]
  exact h.2.2.2 i

theorem action_ext (hx : LinearIndependent K x) (A : Mat K)
    (h : ∀ i, A *ᵥ x i = 0) : A = 0 := by
  have hs : Submodule.span K (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hx,Module.finrank_fintype_fun_eq_card])
  have ht : Submodule.span K (Set.range x) ≤ A.mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  rw [hs] at ht
  ext i j
  have he : A *ᵥ Pi.single j 1 = 0 := ht (Submodule.mem_top)
  simpa using congrFun he i

theorem PolarTriple.kernel_witness (h : PolarTriple D x y) (hd : finrank K D = 5)
    (hx : LinearIndependent K x) : ∃ w : Fin 3 → K, w ≠ 0 ∧ ∀ i, y i ⬝ᵥ w = 0 := by
  classical
  let H (i : Fin 3) := touch D (x i) (y i)
  let F : (∀ i, H i) →ₗ[K] Mat K :=
    { toFun := fun a => ∑ i, (a i).val
      map_add' := by intro a b; simp [Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Finset.smul_sum] }
  have hm : F.range ≤ D := by
    rintro _ ⟨a,rfl⟩
    change (∑ i, (a i).val) ∈ D
    exact Submodule.sum_mem _ (fun i _ => ((touch_iff _ _ _).mp (a i).property).1)
  have hn : F.ker ≠ ⊥ := by
    intro he
    have hu := Submodule.finrank_mono hm
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp he),Module.finrank_pi_fintype,hd] at hu
    have hl : (∑ _i : Fin 3, (2 : ℕ)) ≤ ∑ i, finrank K (H i) :=
      Finset.sum_le_sum fun i _ => h.2.2.2 i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hl
    omega
  obtain ⟨a,ha,ha0⟩ := F.ker.ne_bot_iff.mp hn
  have hw : ∃ i j, (a i).val *ᵥ x j ≠ 0 := by
    by_contra! he
    exact ha0 (funext fun i => Subtype.ext (action_ext hx _ (he i)))
  obtain ⟨i,j,hij⟩ := hw
  have hp (r) := (touch_iff _ _ _).mp (a r).property
  have hij' : i ≠ j := by intro he; subst j; exact hij (hp i).2.1
  refine ⟨_,hij,?_⟩
  intro k
  by_cases hik : i = k
  · subst k
    rw [dotProduct_mulVec,(hp i).2.2,zero_dotProduct]
  by_cases hjk : j = k
  · subst k
    exact (h.1 j).2.2 _ (hp i).1
  have he : ∑ r, (a r).val = 0 := ha
  have hsum : ∑ r, y k ⬝ᵥ ((a r).val *ᵥ x j) = 0 := by
    rw [← dotProduct_sum,← Matrix.sum_mulVec,he,Matrix.zero_mulVec,dotProduct_zero]
  rw [Finset.sum_eq_single i] at hsum
  · exact hsum
  · intro r _ hri
    have htri : ∀ l m n r : Fin 3, l ≠ m → l ≠ n → m ≠ n → r ≠ l → r = m ∨ r = n := by decide
    rcases htri i j k r hij' hik hjk hri with rfl|rfl
    · rw [(hp r).2.1,dotProduct_zero]
    · rw [dotProduct_mulVec,(hp r).2.2,zero_dotProduct]
  · simp

end R21
