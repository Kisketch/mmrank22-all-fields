import R21.CThick

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K]

def bPhysical : Fin 3 → ℕ := ![2,1,3]
def bAxis : Fin 5 → ℕ := ![3,5,4,4,6]
def bRow (t : Fin 10) : ℕ :=
  22 - (bAxis (triples t).1 + bAxis (triples t).2.1 + bAxis (triples t).2.2)
def bCol (s : Fin 10) : ℕ := 22 - (bAxis (pairs s).1 + bAxis (pairs s).2)
def bR (i : Fin 30) : ℕ := bRow (group i) + bPhysical (slot i)
def bC (i : Fin 30) : ℕ := bCol (group i) - bPhysical (slot i)

set_option maxRecDepth 4000 in
theorem b_faces : ∀ t s : Fin 10,
    (pairs s = ((triples t).2.1,(triples t).2.2) → bRow t + bAxis (triples t).1 = bCol s) ∧
    (pairs s = ((triples t).1,(triples t).2.2) → bRow t + bAxis (triples t).2.1 = bCol s) ∧
    (pairs s = ((triples t).1,(triples t).2.1) → bRow t + bAxis (triples t).2.2 = bCol s) := by
  decide

def ThickB (X : Fin 5 → Mat K) : Prop :=
  ∀ k i j, k = 1 ∨ k = 4 ∨ i ≠ 0 ∨ j ≠ 2 → X k i j = axesB K k i j

theorem b_eq (X : Fin 5 → Mat K) (hx : ThickB X) (i j : Fin 30) (hle : bR i ≤ bC j) :
    koszul X i j = koszul (axesB K) i j := by
  unfold bR bC at hle
  have hm (k : Fin 5) (hk : bRow (group i) + bAxis k = bCol (group j)) :
      X k (slot i) (slot j) = axesB K k (slot i) (slot j) := by
    apply hx
    by_contra! h
    rw [h.2.2.1,h.2.2.2] at hle
    have hl : bAxis k < 5 := by
      fin_cases k <;> simp [bAxis] at h ⊢
    have h0 : bPhysical 0 = 2 := rfl
    have h2 : bPhysical 2 = 3 := rfl
    omega
  obtain ⟨h1,h2,h3⟩ := b_faces (group i) (group j)
  simp only [koszul, Matrix.of_apply]
  split_ifs with h h' h''
  · exact hm _ (h1 h)
  · rw [hm _ (h2 h')]
  · exact hm _ (h3 h'')
  · rfl

theorem b_axis_zero (k : Fin 5) (a b : Fin 3)
    (h : bPhysical a + bPhysical b < bAxis k) : axesB K k a b = 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [bPhysical,bAxis,axesB,Matrix.single_apply] at h ⊢

theorem b_zero (i j : Fin 30) (hlt : bR i < bC j) :
    koszul (axesB K) i j = 0 := by
  unfold bR bC at hlt
  have hm (k : Fin 5) (hk : bRow (group i) + bAxis k = bCol (group j)) :
      axesB K k (slot i) (slot j) = 0 := b_axis_zero k _ _ (by omega)
  obtain ⟨h1,h2,h3⟩ := b_faces (group i) (group j)
  simp only [koszul, Matrix.of_apply]
  split_ifs with h h' h''
  · exact hm _ (h1 h)
  · rw [hm _ (h2 h'),neg_zero]
  · exact hm _ (h3 h'')
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem b_sum : (∑ i : Fin 26, bR (MinorB.r0 i)) = ∑ i : Fin 26, bC (MinorB.c0 i) := by
  decide

theorem thickB_rank (X : Fin 5 → Mat K) (hx : ThickB X) : 26 ≤ (koszul X).rank := by
  let f := Int.castRingHom K
  have he : ((koszul X).submatrix MinorB.r0 MinorB.c0).det =
      ((koszul (axesB K)).submatrix MinorB.r0 MinorB.c0).det :=
    graded_det _ _ _ _ b_sum (fun i j => b_zero _ _) (fun i j => b_eq X hx _ _)
  have hc : (koszul (axesB K)).submatrix MinorB.r0 MinorB.c0 =
      f.mapMatrix (MinorB.A.submatrix MinorB.r0 MinorB.c0) := by
    rw [← b_cast]
    rfl
  have hu : IsUnit ((koszul X).submatrix MinorB.r0 MinorB.c0) := by
    rw [Matrix.isUnit_iff_isUnit_det,he,hc,← RingHom.map_det,MinorB.signed]
    simp [f]
  have hm := (koszul X).rank_submatrix_le MinorB.r0 MinorB.c0
  rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin] at hm
  exact hm

end R21
