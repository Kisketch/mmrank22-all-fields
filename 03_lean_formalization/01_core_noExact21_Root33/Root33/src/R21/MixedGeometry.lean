import R21.Stage
set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside.Stage

noncomputable def extra {K : Type*} [Field K] (e f : Fin 2 → Vec K) : Mat K :=
  vecMulVec (e 0) (f 0) + vecMulVec (e 1) (f 1)

theorem extra_flip {K : Type*} [Field K] (e f : Fin 2 → Vec K) :
    (extra e f)ᵀ = vecMulVec (f 0) (e 0) + vecMulVec (f 1) (e 1) := by
  ext; simp [extra,vecMulVec,mul_comm]

theorem test_axis {K : Type*} [Field K] (c : Chart K) (f : Fin 2 → Vec K)
    (j : Fin 2) (y : Vec K) : ∃ A : Mat K,
      (∀ l, A *ᵥ c.e l = if l = j then y else 0) ∧ weight (extra c.e f) A = f j ⬝ᵥ y := by
  obtain ⟨A,h0,h1⟩ := c.pair (if 0 = j then y else 0) (if 1 = j then y else 0)
  refine ⟨A,?_,?_⟩
  · intro l; fin_cases l <;> assumption
  · have he : weight (extra c.e f) A =
        weight (vecMulVec (c.e 0) (f 0)) A + weight (vecMulVec (c.e 1) (f 1)) A := by
      unfold weight extra; rw [Matrix.add_mul,Matrix.trace_add]
    rw [he,weight_pair,weight_pair,h0,h1]
    fin_cases j <;> simp

theorem expansion {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (c : Chart K) (v : Fin 2 → Basis (Fin 3) K (Vec K))
    (u : Fin 2 → Fin 3 → Vec K) (R : Fin 2 → Fin 3 → Mat K)
    (T : Mat K) (f g : Fin 2 → Vec K)
    (hw : Rewrite U V W J (paired c.e u (extra c.e f))
      (fun i => (paired c.s (fun j k => v j k) (extra c.s g) i)ᵀ) (tests R T)) :
    MixedExpansion U V W J c.e c.s R T (extra c.s g)ᵀ
      (fun j k => evalRow (u j k)) (fun j k => v j k) (fun j => evalRow (f j)) := by
  let e := c.e
  let s := c.s
  intro j y
  obtain ⟨A,ha,hp⟩ := test_axis c f j y
  refine ⟨A,ha,fun C => ?_⟩
  rw [hw.contract, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl
      intro k _
      have ht : (vecMulVec (s j) (v j k))ᵀ = vecMulVec (v j k) (s j) := by
        ext; simp [vecMulVec,mul_comm]
      change (weight (vecMulVec (c.e j) (u j k)) A * weight (R j k) C) •
        (vecMulVec (s j) (v j k))ᵀ = _
      rw [weight_pair,ha,ite_eq_left rfl,ht]
      rfl
    · intro l _ hn
      apply Finset.sum_eq_zero
      intro k _
      simp only [paired,Sum.elim_inl,weight_pair,ha,ite_eq_right hn,dotProduct_zero,zero_mul,zero_smul]
    · simp
  · simp only [Fintype.sum_unique,paired,tests,Sum.elim_inr,hp]
    rfl

theorem chart_hits {K : Type*} [Field K] [Infinite K] (hglobal : PlaneBound K)
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c : Chart K)
    (hx : c.x ≠ 0) (hJ : ∀ j, j ∈ J ↔ c.x ᵥ* U j ≠ 0)
    (hseven : Jᶜ.card = 7)
    (hs : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0)
    (hg : ∀ j, j ∈ J ↔ V j *ᵥ c.z ≠ 0)
    (u v : Fin 2 → Basis (Fin 3) K (Vec K)) (R : Fin 2 → Fin 3 → Mat K)
    (T : Mat K) (f g : Fin 2 → Vec K)
    (hd : ∀ j k t, u j k ⬝ᵥ v j t = if k = t then 1 else 0)
    (hf : ∀ j, f j ≠ 0)
    (hw : Rewrite U V W J (paired c.e (fun j k => u j k) (extra c.e f))
      (fun i => (paired c.s (fun j k => v j k) (extra c.s g) i)ᵀ) (tests R T)) :
    2 ≤ (Finset.univ.filter fun k =>
      GSix.test (R 0 k) (c.e 0) (c.s 1) ≠ 0 ∧ GSix.test (R 0 k) (c.e 1) (c.s 0) = 0).card := by
  have hex := expansion U V W J c v (fun j k => u j k) R T f g hw
  have hb := mixed_bounds hglobal U V W h J c hx hJ hseven hs
    (fun j hj => Classical.byContradiction fun he => hj ((hg j).mpr he))
    (fun j => (hg j).mp j.property) R T _ _ _ _ g hex (extra_flip _ _) (evalRow_ne (hf 1))
  exact axis_hits U V W h J c.e c.s R T (axes_from_rewrite U V W J c.e c.s v
    (fun j k => u j k) R T _ _ f c.x hb c.col_mem hd hf (test_axis c f) hw)

set_option maxHeartbeats 900000 in
theorem mixed_from_geometry {K : Type*} [Field K] [Infinite K] (hglobal : PlaneBound K)
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c d : Chart K)
    (hx : c.x ≠ 0) (hz : c.z ≠ 0)
    (he : d.e = c.s) (hs : d.s = c.e) (hdx : d.x = c.z) (hdz : d.z = c.x)
    (hJ : ∀ j, j ∈ J ↔ c.x ᵥ* U j ≠ 0)
    (hseven : Jᶜ.card = 7)
    (ht : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0)
    (hg : ∀ j, j ∈ J ↔ V j *ᵥ c.z ≠ 0)
    (u v : Fin 2 → Basis (Fin 3) K (Vec K)) (R : Fin 2 → Fin 3 → Mat K)
    (T : Mat K) (f g : Fin 2 → Vec K)
    (hd : ∀ j k t, u j k ⬝ᵥ v j t = if k = t then 1 else 0)
    (hf : ∀ j, f j ≠ 0) (hg' : ∀ j, g j ≠ 0)
    (hw : Rewrite U V W J (paired c.e (fun j k => u j k) (extra c.e f))
      (fun i => (paired c.s (fun j k => v j k) (extra c.s g) i)ᵀ) (tests R T)) : False := by
  have h1 := chart_hits hglobal U V W h J c hx hJ hseven ht hg u v R T f g hd hf hw
  have hdual (j : Fin 2) (k t : Fin 3) :
      v j k ⬝ᵥ u j t = if k = t then 1 else 0 := by
    rw [dotProduct_comm,hd]; simp [eq_comm]
  have hr := chart_hits hglobal _ _ _ h.reflect J d (hdx.symm ▸ hz)
    (fun j => by rw [hdx,Matrix.vecMul_transpose]; exact hg j) hseven
    (fun b j => by rw [he,hs]; exact (GSix.test_transpose (W j) (c.e b) (c.s b)).trans (ht b j))
    (fun j => by rw [hdz,Matrix.mulVec_transpose]; exact hJ j)
    v u (fun j k => (R j k)ᵀ) Tᵀ g f hdual hg' (by
      have htest : tests (fun j k => (R j k)ᵀ) Tᵀ = fun i => (tests R T i)ᵀ := by
        funext i; cases i <;> rfl
      rw [he,hs,htest]
      simpa only [Matrix.transpose_transpose] using hw.reflect)
  rw [he,hs] at hr
  exact intersect_hits c.e c.s (R 0) h1 hr

#print axioms mixed_from_geometry
end R21.Outside.Stage
