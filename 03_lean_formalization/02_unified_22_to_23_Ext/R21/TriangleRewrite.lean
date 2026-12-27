import R21.TriangleGeometry
set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside.Stage

noncomputable def rightTri {K : Type*} [Field K] (s : Fin 2 → Vec K)
    (v : Fin 2 → Fin 3 → Vec K) (r : Vec K) (b : Fin 3 → K) : SevenIndex → Mat K :=
  Sum.elim (fun t => vecMulVec (v t.1 t.2) (s t.1) +
    (if t.1 = 0 then b t.2 else 0) • vecMulVec r (s 1)) (fun _ => vecMulVec r (s 1))

theorem triangle_forward {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (e s : Fin 2 → Vec K) (u v : Fin 2 → Fin 3 → Vec K)
    (f r : Vec K) (b : Fin 3 → K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (hw : Rewrite U V W J (paired e u (vecMulVec (e 0) f)) (rightTri s v r b) (tests R T))
    (A C : Mat K) :
    inside U V W J A C =
      ((∑ k, (u 0 k ⬝ᵥ (A *ᵥ e 0) * weight (R 0 k) C) •
        (vecMulVec (v 0 k) (s 0) + b k • vecMulVec r (s 1))) +
       (∑ k, (u 1 k ⬝ᵥ (A *ᵥ e 1) * weight (R 1 k) C) • vecMulVec (v 1 k) (s 1))) +
       (f ⬝ᵥ (A *ᵥ e 0) * weight T C) • vecMulVec r (s 1) := by
  rw [hw.contract,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [paired,rightTri,tests,weight_pair]

theorem triangle_reverse {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (e s : Fin 2 → Vec K) (u v : Fin 2 → Fin 3 → Vec K)
    (f r : Vec K) (b : Fin 3 → K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (hw : Rewrite U V W J (paired e u (vecMulVec (e 0) f)) (rightTri s v r b) (tests R T))
    (A C : Mat K) :
    inside (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ) J A C =
      ((∑ k, ((v 0 k ⬝ᵥ (A *ᵥ s 0) + b k * (r ⬝ᵥ (A *ᵥ s 1))) *
        weight (R 0 k)ᵀ C) • vecMulVec (u 0 k) (e 0)) +
       (∑ k, (v 1 k ⬝ᵥ (A *ᵥ s 1) * weight (R 1 k)ᵀ C) • vecMulVec (u 1 k) (e 1))) +
       (r ⬝ᵥ (A *ᵥ s 1) * weight Tᵀ C) • vecMulVec f (e 0) := by
  have ht (a d : Vec K) : (vecMulVec a d)ᵀ = vecMulVec d a := by
    ext; simp [vecMulVec,mul_comm]
  have hadd (M N : Mat K) (t : K) :
      weight (M + t • N) A = weight M A + t * weight N A := by
    unfold weight
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  rw [hw.reflect.contract,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [paired,rightTri,tests,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    ite_eq_left rfl,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),Matrix.transpose_add,
    Matrix.transpose_smul,ht,hadd,weight_pair]
  simp

set_option maxHeartbeats 1000000 in
theorem triangular_from_rewrite {K : Type*} [Field K] [Infinite K] (hglobal : PlaneBound K)
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c d : Chart K)
    (hx : c.x ≠ 0) (hz : c.z ≠ 0)
    (he : d.e = c.s) (hs : d.s = c.e) (hdx : d.x = c.z) (hdz : d.z = c.x)
    (hJ : ∀ j, j ∈ J ↔ c.x ᵥ* U j ≠ 0) (hseven : Jᶜ.card = 7)
    (ht : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0)
    (hg : ∀ j, j ∈ J ↔ V j *ᵥ c.z ≠ 0)
    (u v : Fin 2 → Basis (Fin 3) K (Vec K))
    (f r : Vec K) (b : Fin 3 → K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (hd : ∀ j k t, u j k ⬝ᵥ v j t = if k = t then 1 else 0)
    (hw : Rewrite U V W J (paired c.e (fun j k => u j k) (vecMulVec (c.e 0) f))
      (rightTri c.s (fun j k => v j k) r b) (tests R T)) : False := by
  let D := fun k => vecMulVec (v 0 k) (c.s 0) + b k • vecMulVec r (c.s 1)
  let M := weight T (vecMulVec (c.e 0) (c.s 1)) • vecMulVec r (c.s 1)
  have hF := triangle_forward U V W J c.e c.s (fun j k => u j k)
    (fun j k => v j k) f r b R T hw
  have hR := triangle_reverse U V W J c.e c.s (fun j k => u j k)
    (fun j k => v j k) f r b R T hw
  have hd' (k t : Fin 3) : evalRow (v 0 k) (u 0 t) = if k = t then 1 else 0 := by
    change v 0 k ⬝ᵥ u 0 t = _
    rw [dotProduct_comm,hd]; simp [eq_comm]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 := Ne.symm h10
  refine triangular_chart hglobal U V W h J c d hx hz he hs hdx hdz hJ hseven ht hg
    (R 0) (R 1) (fun k => evalRow (u 1 k)) (fun k => evalRow (v 0 k))
    (v 1) (u 0) (hd 1) hd' ?_ ?_ ?_ ?_ (fun k => evalRow (u 0 k)) D (evalRow f) M ?_
  · intro y
    obtain ⟨A,ha,hb⟩ := c.pair 0 y
    refine ⟨A,hb,ha,fun C => ?_⟩
    rw [hF]
    simp only [ha,hb,dotProduct_zero,zero_mul,zero_smul,Finset.sum_const_zero,zero_add,add_zero]
    rfl
  · intro y
    obtain ⟨A,ha,hb⟩ := d.pair y 0
    rw [he] at ha hb
    refine ⟨A,ha,hb,fun C => ?_⟩
    rw [hR]
    simp only [ha,hb,dotProduct_zero,zero_mul,mul_zero,zero_smul,Finset.sum_const_zero,add_zero]
    rfl
  · intro C
    refine ⟨r,fun y => ?_⟩
    obtain ⟨A,ha,hb⟩ := c.pair y 0
    refine ⟨A,(∑ k, (u 0 k ⬝ᵥ y * weight (R 0 k) C) * b k) + f ⬝ᵥ y * weight T C,?_,?_⟩
    · intro a; fin_cases a <;> simp [ha,hb]
    rw [hF,ha,hb]
    simp only [dotProduct_zero,zero_mul,zero_smul,Finset.sum_const_zero,add_zero,
      Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sum_mulVec,outer_at,c.right,
      ite_eq_right h01,ite_true,one_smul,mul_one,zero_add,smul_smul,add_smul,Finset.sum_smul]
  · intro C
    let p := (∑ k, (b k * weight (R 0 k)ᵀ C) • u 0 k) + weight Tᵀ C • f
    refine ⟨p,fun y => ?_⟩
    obtain ⟨A,ha,hb⟩ := d.pair 0 y
    refine ⟨A,r ⬝ᵥ y,?_,?_⟩
    · intro a; fin_cases a <;> simp [ha,hb]
    rw [he] at ha hb
    rw [hR,ha,hb]
    have hdual (j : Fin 2) : c.e j ⬝ᵥ d.t 0 = if j = 0 then 1 else 0 := by
      rw [← hs,d.right]
    simp only [p,dotProduct_zero,zero_add,Matrix.add_mulVec,Matrix.smul_mulVec,
      Matrix.sum_mulVec,outer_at,hdual,ite_eq_right h10,ite_true,one_smul,mul_one,zero_smul,
      smul_zero,Finset.sum_const_zero,add_zero,smul_add,Finset.smul_sum,smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (b k) (r ⬝ᵥ y),mul_assoc]
  · intro y
    obtain ⟨A,ha,hb⟩ := c.pair y 0
    refine ⟨A,ha,?_⟩
    rw [hF,ha,hb]
    simp only [M,dotProduct_zero,zero_mul,zero_smul,Finset.sum_const_zero,add_zero,smul_smul]
    rfl

#print axioms triangular_from_rewrite
end R21.Outside.Stage
