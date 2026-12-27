import R21.CShadowExclude
import MMRank.TwoByTwoNormalForm

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {T : Submodule K (Mat K)}

abbrev Square (K : Type u) := Matrix (Fin 2) (Fin 2) K

def block3 (A : Square K) (a : K) : Mat K := !![A 0 0,A 0 1,0; A 1 0,A 1 1,0; 0,0,a]

theorem block3_mul (A B : Square K) (a b : K) :
    block3 A a * block3 B b = block3 (A * B) (a*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block3,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_succ]

theorem block3_one : block3 (1 : Square K) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block3,Matrix.one_apply]

def lift2 (P : (Square K)ˣ) : (Mat K)ˣ where
  val := block3 P 1
  inv := block3 (↑P⁻¹ : Square K) 1
  val_inv := by rw [block3_mul, Units.mul_inv, one_mul, block3_one]
  inv_val := by rw [block3_mul, Units.inv_mul, one_mul, block3_one]

def blockPart (A : Mat K) : Square K := !![A 0 0,A 0 1; A 1 0,A 1 1]

def EdgeEq (A B : Mat K) : Prop := ∀ i j, i = 2 ∨ j = 2 → A i j = B i j

def EdgeFull (T : Submodule K (Mat K)) : Prop :=
  ∀ B : Mat K, B 2 2 = 0 → ∃ A ∈ T, EdgeEq A B

theorem edge_zero (A : Mat K) (h : EdgeEq A 0) : A = block3 (blockPart A) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h _ _ (by decide)

theorem edge_mul (P Q : Square K) (A B : Mat K) (h : EdgeEq A B) :
    EdgeEq (block3 P 1 * A * block3 Q 1) (block3 P 1 * B * block3 Q 1) := by
  have h0 : EdgeEq (A-B) 0 := by
    intro i j hij
    rw [Matrix.sub_apply,h i j hij,sub_self]
    rfl
  have he : block3 P 1 * A * block3 Q 1 - block3 P 1 * B * block3 Q 1 =
      block3 (P * blockPart (A-B) * Q) 0 := by
    rw [← Matrix.sub_mul,← Matrix.mul_sub]
    conv => lhs; rw [edge_zero (A-B) h0]
    rw [block3_mul,block3_mul,one_mul,zero_mul]
  intro i j hij
  apply sub_eq_zero.mp
  rw [← Matrix.sub_apply,he]
  fin_cases i <;> fin_cases j <;> first | rfl | simp at hij

theorem EdgeFull.pull (ht : EdgeFull T) (P Q : (Square K)ˣ) :
    EdgeFull (pullSpace T (lift2 P) (lift2 Q)) := by
  intro B hb
  let L := lift2 P
  let R := lift2 Q
  have hb' : ((L : Mat K) * B * (R : Mat K)) 2 2 = 0 := by
    change (block3 (P : Square K) 1 * B * block3 (Q : Square K) 1) 2 2 = 0
    simp [block3,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_succ,hb]
  obtain ⟨A,ha,he⟩ := ht _ hb'
  have undo (M : Mat K) : (↑L⁻¹ : Mat K) * ((L : Mat K) * M * (R : Mat K)) * (↑R⁻¹ : Mat K) = M := by
    rw [← Matrix.mul_assoc (↑L⁻¹ : Mat K),← Matrix.mul_assoc (↑L⁻¹ : Mat K),
      Units.inv_mul,one_mul,Matrix.mul_assoc,Units.mul_inv,mul_one]
  refine ⟨(↑L⁻¹ : Mat K) * A * (↑R⁻¹ : Mat K),?_,?_⟩
  · change (L : Mat K) * ((↑L⁻¹ : Mat K) * A * (↑R⁻¹ : Mat K)) * (R : Mat K) ∈ T
    rw [← Matrix.mul_assoc (L : Mat K),← Matrix.mul_assoc (L : Mat K),
      Units.mul_inv,one_mul,Matrix.mul_assoc,Units.inv_mul,mul_one]
    exact ha
  · have h1 : EdgeEq ((↑L⁻¹ : Mat K) * A * (↑R⁻¹ : Mat K))
        ((↑L⁻¹ : Mat K) * ((L : Mat K) * B * (R : Mat K)) * (↑R⁻¹ : Mat K)) :=
      edge_mul (↑P⁻¹ : Square K) (↑Q⁻¹ : Square K) _ _ he
    rwa [undo] at h1

def quarter (K : Type u) [Field K] : (Square K)ˣ where
  val := !![0,1;-1,0]
  inv := !![0,-1;1,0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.one_apply]

theorem edge_normal (A : Mat K) (h : EdgeEq A 0) (hn : A ≠ 0) :
    ∃ P Q : (Square K)ˣ,
      (↑(lift2 P)⁻¹ : Mat K) * A * (↑(lift2 Q)⁻¹ : Mat K) = Matrix.single 0 0 1 ∨
      (↑(lift2 P)⁻¹ : Mat K) * A * (↑(lift2 Q)⁻¹ : Mat K) = axesA K 0 := by
  have hu : blockPart A ≠ 0 := by
    intro he
    apply hn
    rw [edge_zero A h,he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block3]
  obtain ⟨P,Q,hp|hp⟩ := twoByTwo_nonzero_normal_form _ hu
  · refine ⟨P⁻¹,Q⁻¹,Or.inl ?_⟩
    change block3 (↑(P⁻¹)⁻¹ : Square K) 1 * A * block3 (↑(Q⁻¹)⁻¹ : Square K) 1 = _
    rw [inv_inv,inv_inv,edge_zero A h,block3_mul,block3_mul,hp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block3,Matrix.single_apply]
  · refine ⟨P⁻¹,(Q * quarter K)⁻¹,Or.inr ?_⟩
    change block3 (↑(P⁻¹)⁻¹ : Square K) 1 * A *
      block3 (↑((Q * quarter K)⁻¹)⁻¹ : Square K) 1 = _
    rw [inv_inv,inv_inv,edge_zero A h,block3_mul,block3_mul,Units.val_mul,
      ← Matrix.mul_assoc,hp,one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block3,quarter,axesA,Matrix.single_apply]

end R21
