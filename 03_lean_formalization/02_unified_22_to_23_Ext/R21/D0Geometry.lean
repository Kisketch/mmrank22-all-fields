import R21.D0Ratios

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem generate (e : p.Frame) (U : Submodule K (p.J → K))
    (hr : p.synth.ker ≤ U)
    (ht : ∀ u v, p.readU e.t u * p.readV e.τ v ∈ U) : U = ⊤ := by
  classical
  apply top_unique
  intro w _
  have hl (M : Mat K) : p.liftTN e M ∈ U := by
    have hm : M = ∑ i, vecMulVec (Pi.single i 1) (M i) := by
      ext i j
      simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
    rw [hm, map_sum]
    apply U.sum_mem
    intro i _
    rw [p.lift_outer]
    exact ht _ _
  obtain ⟨M, hM, _⟩ := p.split e w
  have h := U.add_mem (hr hM) (hl M)
  rwa [sub_add_cancel] at h

noncomputable def rel (s : Set p.J) := coordinateSection K p.synth.ker s
def both (s : Set p.J) := s ∩ (p.activeX ∩ p.activeY)
def onlyX (s : Set p.J) := s ∩ (p.activeX \ p.activeY)
def onlyY (s : Set p.J) := s ∩ (p.activeY \ p.activeX)

noncomputable def baseWord (x y : Vec K) (s : Set p.J) :=
  coordinateProjection K s (p.readU p.q x * p.readV p.r y)

noncomputable def stable (s : Set p.J) := ∀ w ∈ p.synth.ker, coordinateProjection K s w ∈ p.synth.ker

theorem stable_cut (s : Set p.J) (hs : p.stable s) (w : p.J → K) (hw : w ∈ p.synth.ker) :
    coordinateProjection K s w ∈ p.rel s :=
  mem_coordinateSection.mpr ⟨hs _ hw, fun i hi => by simp [hi]⟩

theorem base_support (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (s : Set p.J) (i : p.J) :
    p.baseWord x y s i ≠ 0 ↔ i ∈ p.both s := by
  classical
  constructor
  · intro hn
    have hi : i ∈ s := Classical.byContradiction (fun h => hn (by simp [baseWord, h]))
    rw [baseWord, coordinateProjection_apply, Set.indicator_of_mem hi, Pi.mul_apply] at hn
    exact ⟨hi, ⟨x, left_ne_zero_of_mul hn⟩, y, right_ne_zero_of_mul hn⟩
  · rintro ⟨hi, h1, h2⟩
    rw [baseWord, coordinateProjection_apply, Set.indicator_of_mem hi, Pi.mul_apply]
    exact mul_ne_zero (hx _ h1) (hy _ h2)

theorem cut_product (s : Set p.J) (x y u v : Vec K) :
    p.baseWord x y s * (p.readU e.t u * p.readV e.τ v) =
      coordinateProjection K s (p.readU e.t u * p.readV p.r y) *
        coordinateProjection K s (p.readU p.q x * p.readV e.τ v) := by
  classical
  ext i
  by_cases hi : i ∈ s
  · simp [baseWord, hi, mul_comm, mul_left_comm, mul_assoc]
  · simp [baseWord, hi]

theorem base_image (e : p.Frame) (s : Set p.J) (hs : p.stable s)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (U : Submodule K (p.J → K))
    (hr : ∀ w ∈ p.rel s, p.baseWord x y s * w ∈ U)
    (ht : ∀ u v, coordinateProjection K s (p.readU e.t u * p.readV p.r y) *
      coordinateProjection K s (p.readU p.q x * p.readV e.τ v) ∈ U) :
    p.block (p.both s) ≤ U := by
  classical
  let z := p.baseWord x y s
  have htop : U.comap (LinearMap.mulLeft K z) = ⊤ := by
    apply p.generate e
    · intro w hw
      change z * w ∈ U
      have he : z * w = z * coordinateProjection K s w := by
        ext i
        by_cases hi : i ∈ s <;> simp [z, baseWord, hi]
      rw [he]
      exact hr _ (p.stable_cut s hs w hw)
    · intro u v
      change p.baseWord x y s * _ ∈ U
      rw [p.cut_product e]
      exact ht u v
  intro w hw
  let b := fun i => w i / z i
  have hb : b ∈ U.comap (LinearMap.mulLeft K z) := by rw [htop]; exact Submodule.mem_top
  have he : z * b = w := by
    funext i
    change z i * (w i / z i) = w i
    by_cases hi : i ∈ p.both s
    · exact mul_div_cancel₀ _ ((p.base_support x y hx hy s i).mpr hi)
    · simp [(mem_coordinateSection.mp hw).2 i hi]
  rw [← he]
  exact hb

theorem common_square (e : p.Frame) (s : Set p.J) (hs : p.stable s)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    (p.both s).ncard ≤ finrank K (p.rel s * p.rel s : Submodule K (p.J → K)) := by
  classical
  rw [← p.block_card]
  apply Submodule.finrank_mono
  apply p.base_image e s hs x y hx hy
  · intro w hw
    exact Submodule.mul_mem_mul (p.stable_cut s hs _ (p.four e x y).1) hw
  · intro u v
    exact Submodule.mul_mem_mul (p.stable_cut s hs _ (p.four e u y).2.2.1)
      (p.stable_cut s hs _ (p.four e x v).2.1)

end Kernel21.D0.Pair