import R21.PhysicalRead

set_option autoImplicit false
open Module Matrix
open scoped Classical
namespace R21.Outside

noncomputable def colRead {K : Type*} [Field K] (M : Mat K) (e : Vec K) :
    Vec K →ₗ[K] K where
  toFun := GSix.test M e
  map_add' p q := by
    unfold GSix.test
    rw [show vecMulVec e (p + q) = vecMulVec e p + vecMulVec e q by
      ext; simp [vecMulVec, mul_add], Matrix.mul_add, Matrix.trace_add]
  map_smul' c p := by
    unfold GSix.test
    rw [show vecMulVec e (c • p) = c • vecMulVec e p by
      ext; simp [vecMulVec, mul_left_comm], Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

theorem project_one_axis {K I : Type*} [Field K]
    (v : Basis (Fin 3) K (Vec K)) (u : Fin 3 → Vec K →ₗ[K] K)
    (a : I → Vec K →ₗ[K] K) (Z : I → Vec K) (s : Vec K)
    (W : Fin 3 → Mat K) (T : Mat K) (p q : Vec K)
    (f : Vec K →ₗ[K] K) (g : I → K)
    (hdual : ∀ k t, u k (v t) = if k = t then 1 else 0)
    (haxis : colRead T p = 0 ∨ colRead T q ≠ 0)
    (hp : ∀ i y t, (t ⬝ᵥ Z i) * a i y =
      (s ⬝ᵥ Z i) * (∑ k, u k y * a i (v k) * GSix.test (W k) p t) +
      f y * (g i * GSix.test T p t))
    (hq : ∀ i y t, 0 =
      (s ⬝ᵥ Z i) * (∑ k, u k y * a i (v k) * GSix.test (W k) q t) +
      f y * (g i * GSix.test T q t)) :
    ∃ w : Fin 3 → Vec K →ₗ[K] K, ∀ i k,
      a i (v k) • evalZ (Z i) = (a i (v k) * (s ⬝ᵥ Z i)) • w k := by
  let star := (colRead T p,colRead T q)
  obtain ⟨P,hstar,hretain⟩ := GSix.mixed_read_projection star haxis
  refine ⟨fun k => P (colRead (W k) p,colRead (W k) q),fun i k => ?_⟩
  have hs (r : Vec K) (t : Vec K) :
      (∑ j, u j (v k) * a i (v j) * GSix.test (W j) r t) =
      a i (v k) * GSix.test (W k) r t := by simp [hdual,ite_mul]
  have he : a i (v k) • (evalZ (Z i), (0 : Vec K →ₗ[K] K)) =
      (a i (v k) * (s ⬝ᵥ Z i)) • (colRead (W k) p,colRead (W k) q) +
      (f (v k) * g i) • star := by
    apply Prod.ext
    · apply LinearMap.ext
      intro t
      have h := hp i (v k) t
      rw [hs] at h
      change a i (v k) * (t ⬝ᵥ Z i) =
        (a i (v k) * (s ⬝ᵥ Z i)) * GSix.test (W k) p t +
        (f (v k) * g i) * GSix.test T p t
      rw [mul_comm (a i (v k)) (t ⬝ᵥ Z i), h]; ring
    · apply LinearMap.ext
      intro t
      have h := hq i (v k) t
      rw [hs] at h
      change a i (v k) * 0 = (a i (v k) * (s ⬝ᵥ Z i)) * GSix.test (W k) q t +
        (f (v k) * g i) * GSix.test T q t
      rw [mul_zero]
      exact h.trans (by ring)
  have ht := congrArg P he
  rw [map_smul,hretain,map_add,map_smul,map_smul,hstar,smul_zero,add_zero] at ht
  exact ht

theorem project_mixed {K I : Type*} [Field K]
    (e s : Fin 2 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Basis (Fin 3) K (Vec K))
    (f : Fin 2 → Vec K →ₗ[K] K) (g : I → K)
    (a : I → Vec K →ₗ[K] K) (Z : I → Vec K)
    (hdual : ∀ j k t, u j k (v j t) = if k = t then 1 else 0)
    (hr : ∀ i j l y t, (if l = j then (t ⬝ᵥ Z i) * a i y else 0) =
      (s j ⬝ᵥ Z i) * (∑ k, u j k y * a i (v j k) * GSix.test (R j k) (e l) t) +
        f j y * (g i * GSix.test T (e l) t)) :
    ∃ (j : Fin 2) (w : Fin 3 → Vec K →ₗ[K] K), ∀ i k,
      a i (v j k) • evalZ (Z i) = (a i (v j k) * (s j ⬝ᵥ Z i)) • w k := by
  have hx : ∃ j l, l ≠ j ∧ (colRead T (e j) = 0 ∨ colRead T (e l) ≠ 0) := by
    by_cases h : colRead T (e 0) = 0
    · exact ⟨0,1,by decide,Or.inl h⟩
    · exact ⟨1,0,by decide,Or.inr h⟩
  obtain ⟨j,l,hne,haxis⟩ := hx
  refine ⟨j, project_one_axis (v j) (u j) a Z (s j) (R j) T (e j) (e l)
    (f j) g (hdual j) haxis ?_ ?_⟩
  · intro i y t; simpa only [ite_true] using hr i j j y t
  · intro i y t; simpa only [ite_eq_right hne] using hr i j l y t

#print axioms project_mixed
end R21.Outside
