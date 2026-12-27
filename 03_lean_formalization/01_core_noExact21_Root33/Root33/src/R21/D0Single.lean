import R21.D0Geometry

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

noncomputable def leftCut (s : Set p.J) (y u : Vec K) :=
  coordinateProjection K s (p.readU e.t u * p.readV p.r y)
noncomputable def rightCut (s : Set p.J) (x v : Vec K) :=
  coordinateProjection K s (p.readU p.q x * p.readV e.τ v)

theorem cutL_mem (s : Set p.J) (hs : p.stable s) (y u : Vec K) :
    p.leftCut e s y u ∈ p.rel s := p.stable_cut s hs _ (p.four e u y).2.2.1
theorem cutR_mem (s : Set p.J) (hs : p.stable s) (x v : Vec K) :
    p.rightCut e s x v ∈ p.rel s := p.stable_cut s hs _ (p.four e x v).2.1

theorem cutL_zero (s : Set p.J) (y u : Vec K) {i : p.J} (hi : i ∈ p.onlyX s) :
    p.leftCut e s y u i = 0 := by simp [leftCut, hi.1, p.invisible hi.2.2 y]

theorem cutR_zero (s : Set p.J) (x v : Vec K) {i : p.J} (hi : i ∈ p.onlyY s) :
    p.rightCut e s x v i = 0 := by
  have h : p.readU p.q x i = 0 := Classical.byContradiction fun hn => hi.2.2 ⟨x, hn⟩
  simp [rightCut, hi.1, h]

theorem no_blank (i : p.J) (hr : ∀ w ∈ p.synth.ker, w i = 0)
    (ht : ∀ u v, p.readU e.t u i * p.readV e.τ v i = 0) : False := by
  have h := p.generate e (LinearMap.proj i : (p.J → K) →ₗ[K] K).ker
    (fun w hw => hr w hw) (fun u v => ht u v)
  have h1 : (1 : p.J → K) ∈ (LinearMap.proj i : (p.J → K) →ₗ[K] K).ker := by
    rw [h]; exact Submodule.mem_top
  exact one_ne_zero (show (1 : K) = 0 from h1)

theorem hitX (s : Set p.J) (x y : Vec K) (hx : p.seesX x)
    (he : (p.difference e x y).range = p.synth.ker) {i : p.J} (hi : i ∈ p.onlyX s) :
    ∃ v, p.rightCut e s x v i ≠ 0 := by
  by_contra! hn
  have hn' (v) : p.readV e.τ v i = 0 := by
    have h := hn v
    rw [rightCut, coordinateProjection_apply, Set.indicator_of_mem hi.1, Pi.mul_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (hx i hi.2.1)
  apply p.no_blank e i
  · intro w hw
    rw [← he] at hw
    obtain ⟨z, rfl⟩ := hw
    obtain ⟨v, hv⟩ := p.expandG e z.2.property
    change z.1.val i * p.readV p.r y i - p.readU p.q x i * z.2.val i = 0
    rw [hv, Pi.add_apply, p.invisible hi.2.2, p.invisible hi.2.2, hn']
    simp
  · intro u v
    rw [hn', mul_zero]

theorem hitY (s : Set p.J) (x y : Vec K) (hy : p.sees y)
    (he : (p.difference e x y).range = p.synth.ker) {i : p.J} (hi : i ∈ p.onlyY s) :
    ∃ u, p.leftCut e s y u i ≠ 0 := by
  by_contra! hn
  have hz (u) : p.readU p.q u i = 0 := Classical.byContradiction fun h => hi.2.2 ⟨u, h⟩
  have hn' (u) : p.readU e.t u i = 0 := by
    have h := hn u
    rw [leftCut, coordinateProjection_apply, Set.indicator_of_mem hi.1, Pi.mul_apply] at h
    exact (mul_eq_zero.mp h).resolve_right (hy i hi.2.1)
  apply p.no_blank e i
  · intro w hw
    rw [← he] at hw
    obtain ⟨z, rfl⟩ := hw
    obtain ⟨u, hu⟩ := p.expandE e z.1.property
    change z.1.val i * p.readV p.r y i - p.readU p.q x i * z.2.val i = 0
    rw [hu, Pi.add_apply, hz, hz, hn']
    simp
  · intro u v
    rw [hn', zero_mul]

theorem corner (e : p.Frame) (s : Set p.J) (hs : p.stable s) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y)
    (hsmall : (∀ u, p.leftCut e s y u ∈ K ∙ p.baseWord x y s) ∨
      (∀ v, p.rightCut e s x v ∈ K ∙ p.baseWord x y s)) :
    (p.both s).ncard ≤ finrank K (p.rel s) := by
  classical
  let z := p.baseWord x y s
  let A := (p.rel s).map (LinearMap.mulLeft K z)
  have hsub : p.block (p.both s) ≤ A := by
    apply p.base_image e s hs x y hx hy
    · exact fun w hw => ⟨w, hw, rfl⟩
    intro u v
    change p.leftCut e s y u * p.rightCut e s x v ∈ A
    rcases hsmall with hl | hr
    · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hl u)
      rw [← hk, smul_mul_assoc]
      exact A.smul_mem _ ⟨_, p.cutR_mem e s hs x v, rfl⟩
    · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hr v)
      rw [mul_comm, ← hk, smul_mul_assoc]
      exact A.smul_mem _ ⟨_, p.cutL_mem e s hs y u, rfl⟩
  rw [← p.block_card]
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)

end Kernel21.D0.Pair