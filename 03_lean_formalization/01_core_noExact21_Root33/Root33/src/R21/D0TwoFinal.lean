import R21.D0DualMatch
import R21.D0YKilled

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem dual_planes (cap : WPlanes d) : WPlanes d.rotate.reflect := by
  intro P hp
  change {i | (d.W i)ᵀ ∈ matricesInto P}.ncard ≤ 7 ∧
    {i | ((d.W i)ᵀ)ᵀ ∈ matricesInto P}.ncard ≤ 7
  simpa only [transpose_transpose] using (cap P hp).symm

theorem two_kill (e : p.Frame) (len : Fintype.card I = 21)
    (allY : EveryY K I) (cap : WPlanes d)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2) : False := by
  classical
  obtain ⟨a, ha, h1, h2, hline | hline⟩ := p.delta_two_line e len allY x y hx hy hd
  · obtain ⟨hx', hy'⟩ := p.swap_sees x y hx hy
    have hd' : p.swap.dark.ncard = 2 := by
      rw [← p.swap.count_dark, p.swap_X, p.swap_Y, Set.inter_comm, p.count_dark, hd]
    have he := p.dual_range e len allY x y hx hy (Or.inl hd)
    refine p.swap.no_second_line (p.dualFrame e) len allY (dual_planes cap) y x hx' hy' hd'
      (a.2, a.1) ?_ h1 ?_
    · rw [← he]
      exact ⟨a, ha, rfl⟩
    · rw [← he]
      rintro _ ⟨b, hb, rfl⟩
      exact hline b hb
  · exact p.no_second_line e len allY cap x y hx hy hd a ha h2 hline

theorem two_transfer (len : Fintype.card I = 21)
    (cap : ∀ g : Alg (RatFunc K) I, WPlanes g) (allY : EveryY (RatFunc K) I) :
    (p.ZX ∩ p.ZY).ncard ≠ 2 := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let r := p.extend (algebraMap K (RatFunc K))
  intro h
  obtain ⟨e⟩ := r.frame_exists
  obtain ⟨x, hx⟩ := r.seesX_exists
  obtain ⟨y, hy⟩ := r.sees_exists
  apply r.two_kill e len allY (cap _) x y hx hy
  rw [← r.count_dark]
  unfold r
  rw [p.lift_X, p.lift_Y]
  exact h

end Kernel21.D0.Pair