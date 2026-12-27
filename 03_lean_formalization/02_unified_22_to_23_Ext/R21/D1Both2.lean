import R21.D1CutRank
import R21.D1Normalize
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

noncomputable def cutBoth (s : Set p.J) (i j : p.J) : Submodule K (p.J → K) :=
  (p.rel s ⊓ (LinearMap.proj i : (p.J → K) →ₗ[K] K).ker) ⊓
    (LinearMap.proj j : (p.J → K) →ₗ[K] K).ker

include e in
theorem rank_cut_both (s : Set p.J) (hs : p.stable s) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y)
    {i j : p.J} (hi : i ∉ p.both s) (hj : j ∈ p.both s)
    (hh : ∃ w ∈ p.rel s, w i ≠ 0) :
    finrank K (p.cutBoth s i j) + 2 ≤ finrank K (p.rel s) := by
  obtain ⟨w,hw,hw0⟩ := hh
  let A := p.rel s ⊓ (LinearMap.proj i : (p.J → K) →ₗ[K] K).ker
  have hA : A < p.rel s := lt_of_le_of_ne inf_le_left
    (fun h => hw0 ((h.symm ▸ hw : w ∈ A).2))
  have hm : p.baseWord x y s ∈ A :=
    ⟨p.stable_cut s hs _ (p.four e x y).1, Classical.byContradiction
      (fun h => hi ((p.base_support x y hx hy s i).mp h))⟩
  have hB : p.cutBoth s i j < A := lt_of_le_of_ne inf_le_left
    (fun h => (p.base_support x y hx hy s j).mpr hj
      ((h.symm ▸ hm : p.baseWord x y s ∈ p.cutBoth s i j).2))
  have h1 := Submodule.finrank_lt_finrank_of_lt hA
  have := Submodule.finrank_lt_finrank_of_lt hB
  omega

include e in
theorem cut_both_hit (s : Set p.J) (hs : p.stable s) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y)
    {i j k : p.J} (hj : j ∈ p.both s) (hk : k ∉ p.both s)
    (w : p.J → K) (hw : w ∈ p.rel s) (hwi : w i = 0)
    (hi : i ∉ p.both s) (hwk : w k ≠ 0) :
    ∃ z ∈ p.cutBoth s i j, z k ≠ 0 := by
  let b := p.baseWord x y s
  have hb : b ∈ p.rel s := p.stable_cut s hs _ (p.four e x y).1
  have hi0 : b i = 0 := Classical.byContradiction (fun h => hi ((p.base_support x y hx hy s i).mp h))
  have hk0 : b k = 0 := Classical.byContradiction (fun h => hk ((p.base_support x y hx hy s k).mp h))
  have hj0 : b j ≠ 0 := (p.base_support x y hx hy s j).mpr hj
  let c := w j / b j
  refine ⟨w - c • b,⟨⟨(p.rel s).sub_mem hw ((p.rel s).smul_mem _ hb),?_⟩,?_⟩,?_⟩
  · change w i - c * b i = 0; simp [hwi,hi0]
  · change w j - w j / b j * b j = 0
    rw [div_mul_cancel₀ _ hj0,sub_self]
  · simp [hk0,hwk]

theorem synth_full_shift (x y : Vec K) (j : p.J) (u v : Vec K) :
    p.synth (p.shiftedU e x u j * p.shiftedV e y v j) = vecMulVec v u := by
  obtain ⟨h1,h2,h3,h4⟩ := p.four e x y
  simp only [shiftedU, shiftedV,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,map_sub,map_smul,
    LinearMap.mem_ker.mp h1,LinearMap.mem_ker.mp (p.four e x v).2.1,
    LinearMap.mem_ker.mp (p.four e u y).2.2.1,smul_zero,sub_zero,(p.four e u v).2.2.2]

#print axioms rank_cut_both
#print axioms cut_both_hit
#print axioms synth_full_shift
end Kernel21.D0.Pair
