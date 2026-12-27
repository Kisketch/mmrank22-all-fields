import R21.OrdinaryUpper
import R21.GSix

set_option autoImplicit false
open Module Matrix
open scoped Classical
namespace R21.Outside

noncomputable def inside {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (A C : Mat K) :=
  ∑ j ∈ Jᶜ, (Matrix.trace (W j * C) * Matrix.trace (U j * A)) • V j

noncomputable def probe {K : Type*} [Field K] (a : Vec K →ₗ[K] K) (Z : Vec K) :
    Mat K →ₗ[K] K where
  toFun M := a (M *ᵥ Z)
  map_add' _ _ := by simp [Matrix.add_mulVec]
  map_smul' _ _ := by simp [Matrix.smul_mulVec]

theorem probe_outer {K : Type*} [Field K] (a : Vec K →ₗ[K] K) (Z p s : Vec K) :
    probe a Z (vecMulVec p s) = (s ⬝ᵥ Z) * a p := by
  have he : vecMulVec p s *ᵥ Z = (s ⬝ᵥ Z) • p := by
    ext r
    change (∑ t, (p r * s t) * Z t) = (∑ t, s t * Z t) * p r
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  change a _ = _
  rw [he, map_smul, smul_eq_mul]

theorem read_inside {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (i : J) (a : Vec K →ₗ[K] K) (Z : Vec K)
    (hcoord : ∀ j : J, a (V j *ᵥ Z) = if j = i then 1 else 0)
    (A C : Mat K) (hz : Matrix.trace (W i * C) = 0) :
    probe a Z (A * C) = probe a Z (inside U V W J A C) := by
  let term (j : Fin 21) := (Matrix.trace (W j * C) * Matrix.trace (U j * A)) • V j
  have hzero : ∑ j ∈ J, probe a Z (term j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have he : probe a Z (V j) = if (⟨j,hj⟩ : J) = i then 1 else 0 := hcoord ⟨j,hj⟩
    unfold term
    rw [map_smul,he]
    split
    · rename_i hji
      have heq : j = i.val := congrArg Subtype.val hji
      rw [heq,hz,zero_mul,zero_smul]
    · rw [smul_zero]
  rw [h.cyclic.cyclic C A]
  change probe a Z (∑ j, term j) = probe a Z (∑ j ∈ Jᶜ, term j)
  rw [map_sum,map_sum,← Finset.sum_add_sum_compl J,hzero,zero_add]

theorem read_outer {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (i : J) (a : Vec K →ₗ[K] K) (Z x : Vec K)
    (hcoord : ∀ j : J, a (V j *ᵥ Z) = if j = i then 1 else 0)
    (hw : ∀ C : Mat K, x ᵥ* C = 0 → Matrix.trace (W i * C) = 0)
    (A : Mat K) (p s : Vec K) (hp : x ⬝ᵥ p = 0) :
    (s ⬝ᵥ Z) * a (A *ᵥ p) = probe a Z (inside U V W J A (vecMulVec p s)) := by
  have hz : x ᵥ* vecMulVec p s = 0 := by
    ext j
    change (∑ r, x r * (p r * s j)) = 0
    simp only [← mul_assoc, ← Finset.sum_mul]
    change (x ⬝ᵥ p) * s j = 0
    rw [hp,zero_mul]
  have hm : A * vecMulVec p s = vecMulVec (A *ᵥ p) s := by
    ext; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul,mul_assoc]
  rw [← read_inside U V W h J i a Z hcoord A _ (hw _ hz),hm,probe_outer]

def MixedExpansion {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (e s : Fin 2 → Vec K)
    (R : Fin 2 → Fin 3 → Mat K) (Rstar Vstar : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Fin 3 → Vec K)
    (f : Fin 2 → Vec K →ₗ[K] K) : Prop :=
  ∀ j y, ∃ A : Mat K,
    (∀ l, A *ᵥ e l = if l = j then y else 0) ∧
    ∀ C, inside U V W J A C =
      (∑ k : Fin 3, (u j k y * Matrix.trace (R j k * C)) • vecMulVec (v j k) (s j)) +
      (f j y * Matrix.trace (Rstar * C)) • Vstar

theorem mixed_read_scalar {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (i : J) (a : Vec K →ₗ[K] K) (Z x : Vec K)
    (hcoord : ∀ j : J, a (V j *ᵥ Z) = if j = i then 1 else 0)
    (hw : ∀ C : Mat K, x ᵥ* C = 0 → Matrix.trace (W i * C) = 0)
    (e s : Fin 2 → Vec K) (he : ∀ l, x ⬝ᵥ e l = 0)
    (R : Fin 2 → Fin 3 → Mat K) (Rstar Vstar : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Fin 3 → Vec K)
    (f : Fin 2 → Vec K →ₗ[K] K) (hexp : MixedExpansion U V W J e s R Rstar Vstar u v f)
    (j l : Fin 2) (y t : Vec K) :
    (if l = j then (t ⬝ᵥ Z) * a y else 0) =
    (s j ⬝ᵥ Z) * (∑ k : Fin 3, u j k y * a (v j k) * GSix.test (R j k) (e l) t) +
      f j y * (probe a Z Vstar * GSix.test Rstar (e l) t) := by
  obtain ⟨A,ha,hinside⟩ := hexp j y
  have ho := read_outer U V W h J i a Z x hcoord hw A (e l) t (he l)
  have hleft : (t ⬝ᵥ Z) * a (A *ᵥ e l) = if l = j then (t ⬝ᵥ Z) * a y else 0 := by
    rw [ha]; split <;> simp
  rw [← hleft, ho, hinside, map_add, map_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,smul_eq_mul,probe_outer]
    unfold GSix.test
    ring
  · rw [map_smul,smul_eq_mul]
    unfold GSix.test
    ring

#print axioms read_inside
#print axioms mixed_read_scalar
end R21.Outside
