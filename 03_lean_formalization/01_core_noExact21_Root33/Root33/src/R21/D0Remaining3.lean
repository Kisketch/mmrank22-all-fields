import R21.D0Zero
import R21.D0PlaneLink
set_option autoImplicit false
open Matrix Module MMRank
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem actual_no_zero (len : Fintype.card I = 21) : (p.ZX ∩ p.ZY).ncard ≠ 0 :=
  p.zero_transfer len (actual_W_planes len) (actual_every_Y len)

theorem actual_dark_range (len : Fintype.card I = 21) :
    1 ≤ (p.ZX ∩ p.ZY).ncard ∧ (p.ZX ∩ p.ZY).ncard ≤ 3 :=
  ⟨Nat.one_le_iff_ne_zero.mpr (p.actual_no_zero len), p.actual_dark_bound len⟩

theorem actual_X_set : p.ZX = {i ∈ p.J | d.U i *ᵥ p.q = 0} := by
  ext i
  simp only [ZX,Set.mem_ofPred_eq,test_X]

theorem actual_Y_set : p.ZY = {i ∈ p.J | p.r ᵥ* d.V i = 0} := by
  ext i
  simp only [ZY,Set.mem_ofPred_eq,test_Y]

def remaining19 : List (Nat × Nat × Nat) :=
  [(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,2,2),(1,2,3),(1,2,4),(1,3,3),(1,3,4),(1,4,4),
   (2,2,2),(2,2,3),(2,2,4),(2,3,3),(2,3,4),(2,4,4),
   (3,3,3),(3,3,4),(3,4,4)]

theorem remaining19_count : remaining19.length = 19 ∧ remaining19.Nodup := by decide

set_option maxHeartbeats 3000000 in
theorem remaining19_iff (δ m n : Nat) :
    (δ,m,n) ∈ remaining19 ↔ 1 ≤ δ ∧ δ ≤ 3 ∧ δ ≤ m ∧ m ≤ n ∧ n ≤ 4 := by
  constructor
  · have hall : ∀ t ∈ remaining19, 1 ≤ t.1 ∧ t.1 ≤ 3 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ 4 := by decide
    exact hall (δ,m,n)
  · rintro ⟨h1,h3,hm,hmn,hn⟩
    have hall : ∀ i j k : Fin 5, 1 ≤ i.val → i.val ≤ 3 → i.val ≤ j.val → j.val ≤ k.val →
        (i.val,j.val,k.val) ∈ remaining19 := by
      intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    exact hall ⟨δ,by omega⟩ ⟨m,by omega⟩ ⟨n,by omega⟩ h1 h3 hm hmn

theorem actual_remaining19 (len : Fintype.card I = 21) :
    ((p.ZX ∩ p.ZY).ncard, min p.ZX.ncard p.ZY.ncard, max p.ZX.ncard p.ZY.ncard) ∈
      remaining19 := by
  have hx : (p.ZX ∩ p.ZY).ncard ≤ p.ZX.ncard :=
    Set.ncard_le_ncard (fun _ h => h.1)
  have hy : (p.ZX ∩ p.ZY).ncard ≤ p.ZY.ncard :=
    Set.ncard_le_ncard (fun _ h => h.2)
  obtain ⟨h1,h3⟩ := p.actual_dark_range len
  have hX := p.actual_ZX_bound len
  have hY := p.actual_ZY_bound len
  rw [remaining19_iff]
  omega

#print axioms actual_no_zero
#print axioms actual_dark_range
#print axioms actual_X_set
#print axioms actual_Y_set
#print axioms remaining19_count
#print axioms remaining19_iff
#print axioms actual_remaining19
end Kernel21.D0.Pair

