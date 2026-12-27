import R21.WRoot
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {f : Frame d η}
namespace OneCase
variable (p : OneCase f)
noncomputable abbrev restricted := (coordinateRestriction f.S p.T).range
noncomputable abbrev multiplier := conductor p.restricted p.restricted

theorem mult [IsAlgClosed K] : (fun j : p.T => f.t j.val) ∈ p.multiplier := by
  apply mem_conductor.mpr
  rintro _ ⟨v,rfl⟩
  obtain ⟨b,hb,c,he⟩ := p.decomp _ (shift v.property)
  refine ⟨⟨b,hb⟩,?_⟩
  funext j
  have hh := congrFun he j.val
  have hw : p.w.val j.val = 0 := by by_contra hn;exact j.property.2 hn
  change b j.val = v.val j.val * f.t j.val
  simpa [hw,mul_comm] using hh.symm

theorem family [IsAlgClosed K] :
    ∃ (a : Fin (finrank K f.S) → K) (v : Fin (finrank K f.S) → Word K),
      (∀ j, p.Root (a j) (v j)) ∧ LinearIndependent K v := by
  have h1 : (1 : p.T → K) ∈ p.multiplier :=
    mem_conductor.mpr (fun m hm => by rw [mul_one];exact hm)
  have hm : p.multiplier * p.restricted = p.restricted := by
    apply le_antisymm _ (le_mul_of_one_mem _ _ h1)
    rw [mul_comm]
    exact mul_conductor_le _ _
  have hd : finrank K p.restricted = finrank K f.S :=
    LinearMap.finrank_range_of_inj p.inj
  obtain ⟨b,hb,hi⟩ := exists_linearIndependent_pointWords_of_invariant
    p.multiplier p.restricted h1 hm _ hd.ge
  choose w hw using fun j => (hb j).1
  choose a ha using fun j => (hb j).2.2 _ p.mult
  refine ⟨a,fun j => (w j).val,?_,?_⟩
  · intro j
    refine ⟨(w j).property,?_⟩
    intro l hl hne
    have he := ha j
    rw [← hw j] at he
    exact mul_right_cancel₀ hne (congrFun he (⟨l,hl⟩ : p.T))
  · let g : Word K →ₗ[K] (p.T → K) := {
      toFun := fun v j => v j.val
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
    apply LinearIndependent.of_comp g
    change LinearIndependent K (fun j => coordinateRestriction f.S p.T (w j))
    simpa only [funext hw] using hi

theorem same_node {a : K} {j k : Fin 21} (hj : j ∈ p.group a) (hk : k ∈ p.group a) :
    d.U j *ᵥ η = d.U k *ᵥ η := by
  have h1 : j ∈ f.J := hj.1.1
  have h2 : k ∈ f.J := hk.1.1
  have he (m : Word K) (hm : m ∈ M d η) : m j * f.x k = m k * f.x j := by
    obtain ⟨u,v,w,rfl⟩ := f.expand m hm
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,f.step j h1,f.step₂ j h1,
      f.step k h2,f.step₂ k h2,hj.2,hk.2]
    ring
  have hx := he 1 f.five.one
  rw [Pi.one_apply,Pi.one_apply,one_mul,one_mul] at hx
  funext b
  have hh := he _ (read_mem d η (Pi.single b 1))
  rw [hx] at hh
  have hh' := mul_right_cancel₀ (f.unit j h1) hh
  simpa only [← hyperplaneInput_val, Coefficients.alpha_hyperplaneInput_apply,
    single_dotProduct,one_mul] using hh'

theorem group_four (a : K) : (p.group a).ncard ≤ 4 := by
  by_cases hh : (p.group a).Nonempty
  · obtain ⟨j,hj⟩ := hh
    have hn : d.U j *ᵥ η ≠ 0 := by
      intro hz
      have h := f.rows j hj.1.1
      rw [hz] at h
      exact (d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl j).1 (by simpa using h.symm)
    apply p.bound.colU _ hn
    intro k hk
    rw [p.same_node hj hk]
    exact f.pureU k (f.small hk.1.1)
  · simp [Set.not_nonempty_iff_eq_empty.mp hh]
def cell (p : OneCase f) (a : K) := {j ∈ f.J | f.t j = a}

theorem same_cell {a : K} {j k : Fin 21} (hj : j ∈ p.cell a) (hk : k ∈ p.cell a) :
    d.U j *ᵥ η = d.U k *ᵥ η := by
  have h1 : j ∈ f.J := hj.1
  have h2 : k ∈ f.J := hk.1
  have he (m : Word K) (hm : m ∈ M d η) : m j * f.x k = m k * f.x j := by
    obtain ⟨u,v,w,rfl⟩ := f.expand m hm
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,f.step j h1,f.step₂ j h1,
      f.step k h2,f.step₂ k h2,hj.2,hk.2]
    ring
  have hx := he 1 f.five.one
  rw [Pi.one_apply,Pi.one_apply,one_mul,one_mul] at hx
  funext b
  have hh := he _ (read_mem d η (Pi.single b 1))
  rw [hx] at hh
  have hh' := mul_right_cancel₀ (f.unit j h1) hh
  simpa only [← hyperplaneInput_val, Coefficients.alpha_hyperplaneInput_apply,
    single_dotProduct,one_mul] using hh'

theorem cell_four (a : K) : (p.cell a).ncard ≤ 4 := by
  by_cases hh : (p.cell a).Nonempty
  · obtain ⟨j,hj⟩ := hh
    have hn : d.U j *ᵥ η ≠ 0 := by
      intro hz
      have h := f.rows j hj.1
      rw [hz] at h
      exact (d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl j).1 (by simpa using h.symm)
    apply p.bound.colU _ hn
    intro k hk
    rw [p.same_cell hj hk]
    exact f.pureU k (f.small hk.1)
  · simp [Set.not_nonempty_iff_eq_empty.mp hh]
end OneCase
end R21.W
