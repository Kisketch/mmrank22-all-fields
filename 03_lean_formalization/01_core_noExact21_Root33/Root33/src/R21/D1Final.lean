import R21.D0Exceptional
import R21.D1X2
import R21.D1Y
import R21.D0Sixteen
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem one_kill (e : p.Frame) (len : Fintype.card I = 21) (cap : WPlanes d)
    (allY : EveryY K I) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 1) : False := by
  obtain ⟨s,hs,ht,hn,hcase⟩ := p.one_exceptional e len allY x y hx hy hd
  obtain ⟨_,_,_,he⟩ := p.small_dark e len allY x y hx hy hd.le
  have hpos : 0 < (p.both s).ncard := by
    rcases hcase with h|h <;> omega
  obtain ⟨j,hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  have hcnt : 0 < (p.onlyX s).ncard ∨ 0 < (p.onlyY s).ncard :=
    hn.imp ((Set.ncard_pos (Set.toFinite _)).mpr) ((Set.ncard_pos (Set.toFinite _)).mpr)
  by_cases hchoose : 0 < (p.onlyX s).ncard ∧ (p.onlyY s).ncard ≤ (p.onlyX s).ncard
  · obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp hchoose.1
    apply p.one_x_kill e len cap s hs ht x y hx hy he hi hj
    rcases hcase with ⟨h1,_,h2,h3|h3⟩ | h
    · exact False.elim ((Set.not_nonempty_iff_eq_empty.mpr h3) ⟨i,hi⟩)
    · exact Or.inl ⟨h1,h2,by rw [h3,Set.ncard_empty]⟩
    · right; refine ⟨h.1,h.2.2.1,by omega,h.2.1⟩
  · have hypos : 0 < (p.onlyY s).ncard := by omega
    obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp hypos
    apply p.one_y_kill e len cap s hs ht x y hx hy he hi hj
    rcases hcase with ⟨h1,_,h2,h3|h3⟩ | h
    · exact Or.inl ⟨h1,h2,by rw [h3,Set.ncard_empty]⟩
    · exact False.elim ((Set.not_nonempty_iff_eq_empty.mpr h3) ⟨i,hi⟩)
    · right; refine ⟨h.1,h.2.2.1,by omega,h.2.1⟩

theorem actual_no_one (len : Fintype.card I = 21) :
    (p.ZX ∩ p.ZY).ncard ≠ 1 := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let r := p.extend (algebraMap K (RatFunc K))
  intro hd
  obtain ⟨e⟩ := r.frame_exists
  obtain ⟨x,hx⟩ := r.seesX_exists
  obtain ⟨y,hy⟩ := r.sees_exists
  apply r.one_kill e len (actual_W_planes len _) (actual_every_Y len) x y hx hy
  rw [← r.count_dark]
  unfold r
  rw [p.lift_X,p.lift_Y,hd]

def remaining6 : List (Nat × Nat × Nat) :=
  [(2,2,4),(2,3,4),(2,4,4),(3,3,3),(3,3,4),(3,4,4)]

theorem remaining6_count : remaining6.length = 6 ∧ remaining6.Nodup := by decide

theorem actual_remaining6 (len : Fintype.card I = 21) :
    ((p.ZX ∩ p.ZY).ncard, min p.ZX.ncard p.ZY.ncard, max p.ZX.ncard p.ZY.ncard) ∈
      remaining6 := by
  have h : ∀ t ∈ remaining16, t.1 ≠ 1 → t ∈ remaining6 := by decide
  exact h _ (p.actual_remaining16 len) (p.actual_no_one len)

#print axioms one_kill
#print axioms actual_no_one
#print axioms remaining6_count
#print axioms actual_remaining6
end Kernel21.D0.Pair
