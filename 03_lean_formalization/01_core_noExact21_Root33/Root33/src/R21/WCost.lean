import R21.WLeak
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

structure Bounds (d : Full K) : Prop where
  planeU : ∀ (y : Col K), y ≠ 0 → ∀ T : Set (Fin 21), (∀ i ∈ T, d.U i *ᵥ y = 0) → T.ncard ≤ 7
  planeV : ∀ (y : Col K), y ≠ 0 → ∀ T : Set (Fin 21), (∀ i ∈ T, d.V i *ᵥ y = 0) → T.ncard ≤ 7
  rowU : ∀ (s : Col K), s ≠ 0 → ∀ T : Set (Fin 21),
    (∀ i ∈ T, ∃ y, vecMulVec y s = d.U i) → T.ncard ≤ 4
  rowV : ∀ (s : Col K), s ≠ 0 → ∀ T : Set (Fin 21),
    (∀ i ∈ T, ∃ y, vecMulVec y s = d.V i) → T.ncard ≤ 4
  colU : ∀ (p : Col K), p ≠ 0 → ∀ T : Set (Fin 21),
    (∀ i ∈ T, ∃ y, vecMulVec p y = d.U i) → T.ncard ≤ 4
  smallV : ∀ T : Set (Fin 21), finrank K (vs d T) ≤ 4 → T.ncard ≤ finrank K (vs d T) + 3

namespace Frame
variable (f : Frame d η)
theorem actual (j : Fin 21) (hj : j ∈ f.J) (y : Col K) :
    d.U j *ᵥ y = f.r y j • (d.U j *ᵥ η) := by
  have hu : f.u₀ ⬝ᵥ (d.U j *ᵥ η) = 1 :=
    (d.toCoefficients.alpha_hyperplaneInput_apply η f.u₀ j).symm.trans (congrFun f.hu j)
  have he : f.r y j = f.u₀ ⬝ᵥ (d.U j *ᵥ y) := d.toCoefficients.alpha_hyperplaneInput_apply y f.u₀ j
  obtain ⟨s,hs⟩ := f.pureU j (f.small hj)
  have hy : d.U j *ᵥ y = (s ⬝ᵥ y) • (d.U j *ᵥ η) := by
    have h := congrArg (fun X : Box K => X *ᵥ y) hs
    simpa only [vecMulVec_mulVec,op_smul_eq_smul] using h.symm
  rw [he,hy,dotProduct_smul,hu,smul_eq_mul,mul_one]

theorem feed_kill (w : f.S₁) (y : Col K) (hy : f.feed w y = 0)
    (j : Fin 21) (hj : j ∈ f.O w) : f.r y j = 0 := by
  have hz : w.val j * f.x j * f.r y j = 0 := congrFun (congrArg Subtype.val hy) j
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hj (f.unit j (f.inside w hj)))

theorem feed_eta (w : f.S₁) (hw : w ≠ 0) : f.feed w η ≠ 0 := by
  intro h
  apply hw
  apply Subtype.ext
  funext j
  by_contra hn
  have hz := f.feed_kill w η h j hn
  rw [f.unit_r,Pi.one_apply] at hz
  exact one_ne_zero hz

theorem cost_one [IsAlgClosed K] (hb : Bounds d) (h1 : finrank K f.K₁ = 1)
    (w : f.S₁) (hw : w ∈ f.pair.ker) (hn : w ≠ 0) : finrank K (f.feed w).range = 1 := by
  have hle := f.small_feed h1 w hw
  have hd := (f.feed w).finrank_range_add_finrank_ker
  have h3 : finrank K (Col K) = 3 := by simp [Col]
  have hk : (f.feed w).ker ≠ ⊥ := by intro h;rw [h,finrank_bot] at hd;omega
  obtain ⟨y,hy,hyn⟩ := (f.feed w).ker.ne_bot_iff.mp hk
  have ho := hb.planeU y hyn (f.O w) (fun j hj => by
    rw [f.actual j (f.inside w hj),f.feed_kill w y hy j hj,zero_smul])
  have hnz : finrank K (f.feed w).range ≠ 0 := by
    intro hz
    have hh : f.feed w η ∈ (f.feed w).range := ⟨η,rfl⟩
    rw [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at hh
    exact f.feed_eta w hn hh
  have hl := f.leak_cost w hw
  by_contra he
  have hs := hb.smallV (f.O w) (by omega)
  omega

theorem common [IsAlgClosed K] (hb : Bounds d) (h1 : finrank K f.K₁ = 1)
    (w : f.S₁) (hw : w ∈ f.pair.ker) (hn : w ≠ 0) (y : Col K) :
    ∃ a : K, ∀ j ∈ f.O w, f.r y j = a := by
  have h := f.cost_one hb h1 w hw hn
  have he := eq_span_singleton_of_mem_of_finrank_eq_one h
    (LinearMap.mem_range_self (f.feed w) η) (f.feed_eta w hn)
  have ht := LinearMap.mem_range_self (f.feed w) y
  rw [he] at ht
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ht
  refine ⟨a,?_⟩
  intro j hj
  have hz := f.feed_kill w (y-a • η) (by rw [map_sub,map_smul,ha,sub_self]) j hj
  simpa [f.unit_r,sub_eq_zero] using hz

end Frame
end R21.W
