import R21.TriangularEnd
set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

noncomputable def weight {K : Type*} [Field K] (M A : Mat K) := Matrix.trace (M * A)

theorem wt_transpose {K : Type*} [Field K] (M A : Mat K) :
    weight Mᵀ A = weight M Aᵀ := by
  simpa only [weight, Matrix.transpose_transpose] using (Matrix.trace_transpose_mul M Aᵀ)

def Rewrite {K : Type*} [Field K] {I : Type*} [Fintype I]
    (U V W : Terms K) (J : Finset (Fin 21)) (P Q R : I → Mat K) : Prop :=
  ∀ A B C : Mat K, (∑ i ∈ Jᶜ, weight (U i) A * weight (V i) B * weight (W i) C) =
    ∑ i, weight (P i) A * weight (Q i) B * weight (R i) C

theorem Rewrite.reflect {K : Type*} [Field K] {I : Type*} [Fintype I]
    {U V W : Terms K} {J : Finset (Fin 21)} {P Q R : I → Mat K}
    (h : Rewrite U V W J P Q R) :
    Rewrite (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ)
      J (fun i => (Q i)ᵀ) (fun i => (P i)ᵀ) (fun i => (R i)ᵀ) := by
  intro A B C
  simp only [wt_transpose]
  refine Eq.trans ?_ ((h Bᵀ Aᵀ Cᵀ).trans ?_)
  · apply Finset.sum_congr rfl; intro i _; rw [mul_comm (weight (V i) Aᵀ)]
  · apply Finset.sum_congr rfl; intro i _; rw [mul_comm (weight (P i) Bᵀ)]

theorem Rewrite.contract {K : Type*} [Field K] {I : Type*} [Fintype I]
    {U V W : Terms K} {J : Finset (Fin 21)} {P Q R : I → Mat K}
    (h : Rewrite U V W J P Q R) (A C : Mat K) :
    inside U V W J A C = ∑ i, (weight (P i) A * weight (R i) C) • Q i := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro B
  simp only [inside,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,Matrix.trace_mul_comm B]
  refine Eq.trans ?_ ((h A B C).trans ?_)
  · apply Finset.sum_congr rfl; intro i _; unfold weight; ring
  · apply Finset.sum_congr rfl; intro i _; unfold weight; ring

abbrev SevenIndex := (Fin 2 × Fin 3) ⊕ Unit

noncomputable def paired {K : Type*} (e : Fin 2 → Vec K) (v : Fin 2 → Fin 3 → Vec K)
    (S : Mat K) [Field K] : SevenIndex → Mat K :=
  Sum.elim (fun t => vecMulVec (e t.1) (v t.1 t.2)) (fun _ => S)

noncomputable def tests {K : Type*} (R : Fin 2 → Fin 3 → Mat K) (S : Mat K) :
    SevenIndex → Mat K :=
  Sum.elim (fun t => R t.1 t.2) (fun _ => S)

theorem weight_pair {K : Type*} [Field K] (p f : Vec K) (A : Mat K) :
    weight (vecMulVec p f) A = f ⬝ᵥ (A *ᵥ p) := by
  unfold weight
  rw [Matrix.trace_mul_comm,trace_outer]
  change (f ᵥ* A) ⬝ᵥ p = _
  simp only [Matrix.vecMul,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def evalRow {K : Type*} [Field K] (p : Vec K) : Vec K →ₗ[K] K where
  toFun y := p ⬝ᵥ y
  map_add' y z := dotProduct_add _ _ _
  map_smul' c y := by simp [dotProduct_smul]

theorem evalRow_ne {K : Type*} [Field K] {p : Vec K} (hp : p ≠ 0) :
    evalRow p ≠ 0 := by
  intro h
  apply hp
  funext i
  have he := DFunLike.congr_fun h (Pi.single i 1)
  change p ⬝ᵥ Pi.single i (1 : K) = 0 at he
  simpa [dotProduct,Pi.single_apply,mul_ite] using he

theorem axes_from_rewrite {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (e s : Fin 2 → Vec K) (v : Fin 2 → Basis (Fin 3) K (Vec K))
    (u : Fin 2 → Fin 3 → Vec K) (R : Fin 2 → Fin 3 → Mat K)
    (T P Q : Mat K) (f : Fin 2 → Vec K) (x : Vec K)
    (hb : LocalBounds U V W J x) (he : ∀ l, x ⬝ᵥ e l = 0)
    (hd : ∀ j k t, u j k ⬝ᵥ v j t = if k = t then 1 else 0)
    (hf : ∀ j, f j ≠ 0)
    (haxis : ∀ j (y : Vec K), ∃ A : Mat K,
      (∀ l, A *ᵥ e l = if l = j then y else 0) ∧ weight P A = f j ⬝ᵥ y)
    (hw : Rewrite U V W J (paired e u P)
      (fun i => (paired s (fun j k => v j k) Q i)ᵀ) (tests R T)) :
    AxisData U V W J e s R T := by
  refine ⟨x,Qᵀ,(fun j k => evalRow (u j k)),v,(fun j => evalRow (f j)),hb,he,
    hd,fun j => evalRow_ne (hf j),?_⟩
  intro j y
  obtain ⟨A,ha,hp⟩ := haxis j y
  refine ⟨A,ha,fun C => ?_⟩
  rw [hw.contract, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl
      intro k _
      have ht : (vecMulVec (s j) (v j k))ᵀ = vecMulVec (v j k) (s j) := by
        ext; simp [vecMulVec,mul_comm]
      change (weight (vecMulVec (e j) (u j k)) A * weight (R j k) C) •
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

#print axioms Rewrite.reflect
#print axioms axes_from_rewrite

theorem common_rewrite_excluded {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (e s : Fin 2 → Vec K) (u v : Fin 2 → Basis (Fin 3) K (Vec K))
    (R : Fin 2 → Fin 3 → Mat K) (T P Q : Mat K)
    (f g : Fin 2 → Vec K) (x x' : Vec K)
    (hb : LocalBounds U V W J x)
    (hb' : LocalBounds (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ) J x')
    (he : ∀ l, x ⬝ᵥ e l = 0) (hs : ∀ l, x' ⬝ᵥ s l = 0)
    (hd : ∀ j k t, u j k ⬝ᵥ v j t = if k = t then 1 else 0)
    (hf : ∀ j, f j ≠ 0) (hg : ∀ j, g j ≠ 0)
    (haxis : ∀ j (y : Vec K), ∃ A : Mat K,
      (∀ l, A *ᵥ e l = if l = j then y else 0) ∧ weight P A = f j ⬝ᵥ y)
    (haxis' : ∀ j (y : Vec K), ∃ A : Mat K,
      (∀ l, A *ᵥ s l = if l = j then y else 0) ∧ weight Q A = g j ⬝ᵥ y)
    (hw : Rewrite U V W J (paired e (fun j k => u j k) P)
      (fun i => (paired s (fun j k => v j k) Q i)ᵀ) (tests R T)) : False := by
  have hfwd := axes_from_rewrite U V W J e s v (fun j k => u j k) R T P Q f x
    hb he hd hf haxis hw
  have hd' (j : Fin 2) (k t : Fin 3) :
      v j k ⬝ᵥ u j t = if k = t then 1 else 0 := by
    rw [dotProduct_comm,hd]; simp [eq_comm]
  have hwr : Rewrite (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ)
      J (paired s (fun j k => v j k) Q)
      (fun i => (paired e (fun j k => u j k) P i)ᵀ)
      (tests (fun j k => (R j k)ᵀ) Tᵀ) := by
    have heq : tests (fun j k => (R j k)ᵀ) Tᵀ = fun i => (tests R T i)ᵀ := by
      funext i; cases i <;> rfl
    rw [heq]
    simpa only [Matrix.transpose_transpose] using hw.reflect
  exact mixed_excluded U V W h J e s R T hfwd
    (axes_from_rewrite _ _ _ J s e u (fun j k => v j k) (fun j k => (R j k)ᵀ)
      Tᵀ Q P g x' hb' hs hd' hg haxis' hwr)

#print axioms common_rewrite_excluded
end R21.Outside
