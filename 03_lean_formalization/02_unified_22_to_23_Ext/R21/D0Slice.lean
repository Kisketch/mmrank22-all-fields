import R21.D0Physical

set_option autoImplicit false

open Matrix Module MMRank
open scoped BigOperators

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

noncomputable def synth : (p.J → K) →ₗ[K] Mat K := by
  classical
  exact
    { toFun := fun f => ∑ i : p.J, f i • d.W i.val
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [smul_smul, Finset.smul_sum] }

def readU (c u : Vec K) : p.J → K := fun i => trace (d.U i.val * vecMulVec c u)
def readV (b v : Vec K) : p.J → K := fun i => trace (d.V i.val * vecMulVec v b)

theorem slice (c b : Vec K) (hc : p.r ⬝ᵥ c = 0) (hb : b ⬝ᵥ p.q = 0) (u v : Vec K) :
    p.synth (p.readU c u * p.readV b v) = (b ⬝ᵥ c) • vecMulVec v u := by
  classical
  let f : I → Mat K := fun i =>
    (trace (d.U i * vecMulVec c u) * trace (d.V i * vecMulVec v b)) • d.W i
  have he := d.exact_formula (vecMulVec c u) (vecMulVec v b)
  rw [outer_mul] at he
  change (∑ i : p.J, f i.val) = _
  rw [he]
  change (∑ i : p.J, f i.val) = ∑ i, f i
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i : I => i ∈ p.J))
    (p := fun i : I => i ∈ p.J) (by intro i; simp) f]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hu hi
  have hm : i ∈ p.F ∪ p.H := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨hu, h⟩)
  dsimp [f]
  rcases hm with hf | hh
  · rw [p.vanishF hf v b hb, mul_zero, zero_smul]
  · rw [p.vanishH hh c u hc, zero_mul, zero_smul]

structure Frame where
  t : Vec K
  τ : Vec K
  rt : p.r ⬝ᵥ t = 0
  τq : τ ⬝ᵥ p.q = 0
  τt : τ ⬝ᵥ t = 1

theorem frame_exists : Nonempty p.Frame := by
  obtain ⟨t, τ, ht, hq, h⟩ := p.frame
  exact ⟨⟨t, τ, ht, hq, h⟩⟩

variable (e : p.Frame)

theorem four (u v : Vec K) :
    p.readU p.q u * p.readV p.r v ∈ p.synth.ker ∧
    p.readU p.q u * p.readV e.τ v ∈ p.synth.ker ∧
    p.readU e.t u * p.readV p.r v ∈ p.synth.ker ∧
    p.synth (p.readU e.t u * p.readV e.τ v) = vecMulVec v u := by
  simp only [LinearMap.mem_ker, p.slice p.q p.r p.orth p.orth, p.slice p.q e.τ p.orth e.τq,
    p.slice e.t p.r e.rt p.orth, p.slice e.t e.τ e.rt e.τq, p.orth, e.τq, e.rt, e.τt,
    one_smul, zero_smul, and_self]

noncomputable def liftTN : Mat K →ₗ[K] (p.J → K) :=
  LinearMap.pi fun i : p.J =>
    (dotProductBilin K K e.τ).comp (d.toCoefficients.physicalContraction e.t i.val)

theorem lift_outer (v u : Vec K) :
    p.liftTN e (vecMulVec v u) = p.readU e.t u * p.readV e.τ v := by
  funext i
  exact d.toCoefficients.physicalContraction_rankOne e.t i.val v u e.τ

theorem section_id : p.synth.comp (p.liftTN e) = LinearMap.id := by
  apply Matrix.ext_linearMap
  intro i j
  apply LinearMap.ext_ring
  change p.synth (p.liftTN e (Matrix.single i j 1)) = Matrix.single i j 1
  rw [Matrix.single_eq_single_vecMulVec_single, p.lift_outer]
  exact (p.four e _ _).2.2.2

theorem split (w : p.J → K) :
    ∃! M : Mat K, w - p.liftTN e M ∈ p.synth.ker := by
  have h (M : Mat K) : p.synth (p.liftTN e M) = M := DFunLike.congr_fun (p.section_id e) M
  simp only [LinearMap.mem_ker, map_sub, h, sub_eq_zero]
  exact ⟨_, rfl, fun _ he => he.symm⟩

theorem rank_lift : finrank K (p.liftTN e).range = 9 := by
  have hinj : Function.Injective (p.liftTN e) := by
    have h : Function.LeftInverse p.synth (p.liftTN e) :=
      fun M => DFunLike.congr_fun (p.section_id e) M
    exact h.injective
  rw [LinearMap.finrank_range_of_inj hinj]
  simp [Mat, Module.finrank_matrix]

theorem rank_kernel (len : Fintype.card I = 21) : finrank K p.synth.ker = 6 := by
  classical
  obtain ⟨b⟩ := p.frame_exists
  have hs : Function.Surjective p.synth := fun M =>
    ⟨p.liftTN b M, DFunLike.congr_fun (p.section_id b) M⟩
  have h := p.synth.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi,
    Set.fintypeCard_eq_ncard, p.cardJ len] at h
  have hm : finrank K (Mat K) = 9 := by simp [Mat, Module.finrank_matrix]
  rw [hm] at h
  omega

end Kernel21.D0.Pair