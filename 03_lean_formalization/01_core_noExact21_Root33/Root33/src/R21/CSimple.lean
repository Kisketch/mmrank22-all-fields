import R21.CEdge

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem EdgeFull.spokes (h : EdgeFull T) :
    ∃ Y : Fin 5 → Mat K, (∀ k, Y k ∈ T) ∧ ∀ k, EdgeEq (Y k) (axesA K k) := by
  have hh (k : Fin 5) : (axesA K k) 2 2 = 0 := by
    fin_cases k <;> simp [axesA,Matrix.single_apply]
  choose Y hy he using fun k => h _ (hh k)
  exact ⟨Y,hy,he⟩

set_option maxHeartbeats 1000000 in
theorem SliceCover.edge_obstruction [IsAlgClosed K] (h : SliceCover U V W T J)
    (hc : J.card = 13) (hf : EdgeFull T)
    (A : Mat K) (ha : A ∈ T) (he : EdgeEq A 0) (hn : A ≠ 0) : False := by
  obtain ⟨P,Q,hpq⟩ := edge_normal A he hn
  let L := lift2 P
  let R := lift2 Q
  let Z := (↑L⁻¹ : Mat K) * A * (↑R⁻¹ : Mat K)
  have hz : Z ∈ pullSpace T L R := by
    change (L : Mat K) * ((↑L⁻¹ : Mat K) * A * (↑R⁻¹ : Mat K)) * (R : Mat K) ∈ T
    rw [← Matrix.mul_assoc (L : Mat K),← Matrix.mul_assoc (L : Mat K),Units.mul_inv,
      one_mul,Matrix.mul_assoc,Units.inv_mul,mul_one]
    exact ha
  obtain ⟨Y,hy,hedge⟩ := (hf.pull P Q).spokes
  have hh := h.pull L R
  rcases hpq with h0|h0
  · change Z = _ at h0
    apply hh.no_shadow hc Y
    intro k
    by_cases hk : k = 0
    · subst k
      have h00 : shadow Y 0 = Matrix.single 0 0 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [shadow,Matrix.single_apply]
      rw [h00,← h0]
      exact hz
    · have hh' : shadow Y k = Y k := by
        ext i j
        by_cases hcase : i = 2 ∨ j = 2
        · rw [hedge k i j hcase]
          fin_cases k <;> simp at hk <;> fin_cases i <;> fin_cases j <;>
            simp [shadow,axesA,Matrix.single_apply] at hcase ⊢
        · fin_cases k <;> simp at hk <;> fin_cases i <;> fin_cases j <;> simp [shadow] at hcase ⊢
      rw [hh']
      exact hy k
  · change Z = _ at h0
    let X : Fin 5 → Mat K := fun k => if k = 0 then axesA K 0 else Y k
    apply hh.thick_forbidden hc X
    · intro k i j hcond
      by_cases hk : k = 0
      · subst k; rfl
      · simp only [X, if_neg hk]
        exact hedge k i j (hcond.resolve_left hk)
    · intro k
      by_cases hk : k = 0
      · simp only [X,hk,if_true,← h0]
        exact hz
      · simp only [X,if_neg hk]
        exact hy k

theorem edge_witness (hd : finrank K T = 5) (hz : ∀ A ∈ T, A 2 2 = 0) :
    ∃ A ∈ T, EdgeEq A 0 ∧ A ≠ 0 := by
  let r : Fin 4 → Fin 3 := ![0,1,2,2]
  let c : Fin 4 → Fin 3 := ![2,2,0,1]
  let f : T →ₗ[K] (Fin 4 → K) :=
    { toFun := fun A i => A.val (r i) (c i)
      map_add' := by intro A B; rfl
      map_smul' := by intro a X; rfl }
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := f.range.finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h2
  have hk : f.ker ≠ ⊥ := by intro he; rw [he,finrank_bot] at h1; omega
  obtain ⟨A,ha,hn⟩ := f.ker.ne_bot_iff.mp hk
  refine ⟨A.val,A.property,?_,fun h => hn (Subtype.ext h)⟩
  intro i j hij
  change A.val i j = 0
  have he : f A = 0 := ha
  have e0 : A.val 0 2 = 0 := congrFun he 0
  have e1 : A.val 1 2 = 0 := congrFun he 1
  have e2 : A.val 2 0 = 0 := congrFun he 2
  have e3 : A.val 2 1 = 0 := congrFun he 3
  have e4 := hz A.val A.property
  fin_cases i <;> fin_cases j <;> first | assumption | simp at hij

theorem SliceCover.no_simple [IsAlgClosed K] (h : SliceCover U V W T J)
    (hc : J.card = 13) (hd : finrank K T = 5) (hz : ∀ A ∈ T, A 2 2 = 0) : ¬EdgeFull T := by
  intro hf
  obtain ⟨A,ha,he,hn⟩ := edge_witness hd hz
  exact h.edge_obstruction hc hf A ha he hn

end R21
