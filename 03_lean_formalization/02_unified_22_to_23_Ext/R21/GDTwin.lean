import R21.GDCount

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

namespace Axes
variable {C : Chart A} (b : Axes C)

variable [IsAlgClosed K]
theorem at_most_two {P : Form K} (hp : b.IsSlope P) {m n : Fin 21}
    (hm : b.Mix m) (hn : b.Mix n) (he : b.param m ≠ b.param n) :
    ∀ k, b.Mix k → k = m ∨ k = n := by
  obtain ⟨t,ht1,ht2⟩ := A.split (-1) 1
  have ht : S (A := A) t = 0 := by rw [S,LinearMap.add_apply,ht1,ht2,neg_add_cancel]
  obtain ⟨v,hv,hv1,hv2⟩ := misses A
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ hv
  let r := -(e.last ⬝ᵥ b.w A.r)/(e.last ⬝ᵥ t)
  have hε := (b.normalize_secant hp hm hn he t ht ht2).1
  have hr : r ≠ 0 := by
    apply div_ne_zero _ hε
    apply neg_ne_zero.mpr
    rw [w,T,dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero b.right.1.2.1) ((support_read (d := d.rotate) e A.r).mpr A.hr)
  let d' := fun m => (b.param m)⁻¹
  let u := fun m => g ⬝ᵥ (b.w m - b.w A.r)
  have reads (k : Fin 21) (hk : b.Mix k) (h : b.param m ≠ b.param k) :
      d' m * u m - d' k * u k + P t * (u m - u k) = (d' m - d' k)*(r * (g ⬝ᵥ t)) ∧
      P v * (u m - u k) = (d' m - d' k)*r := by
    have h0 := (b.normalize_secant hp hm hk h t ht ht2).2
    have h1 := congrArg (fun z => g ⬝ᵥ z) (h0 t ht)
    have h2 := congrArg (fun z => g ⬝ᵥ z) (h0 v hv1)
    rw [ht2,one_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul] at h1
    rw [hv2,zero_smul,zero_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
      hg,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at h2
    simp only [B,G,diff,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h1 h2
    simp only [d',r,u,dotProduct_sub]
    constructor
    · linear_combination h1
    linear_combination h2
  obtain ⟨h1,h3⟩ := reads n hn he
  have hmn : d' m ≠ d' n := mt inv_inj.mp he
  have hpv : P v ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at h3
    exact mul_ne_zero (sub_ne_zero.mpr hmn) hr h3.symm
  have solve (x y : K) (h : P v * x = y*r) : x = y * (r/P v) := by
    rw [← mul_div_assoc,eq_div_iff hpv,mul_comm]
    exact h
  intro k hk
  by_cases hmk : b.param m = b.param k
  · exact Or.inl (b.unique hm.1 hk.1 hmk (b.no_flat hm hn he _ hm.2)).symm
  obtain ⟨h2,h4⟩ := reads k hk hmk
  have heq := count_aux _ _ _ _ _ _ _ _ _ hmn (mt inv_inj.mp hmk) (div_ne_zero hr hpv)
    h1 h2 (solve _ _ h3) (solve _ _ h4)
  exact Or.inr (b.unique hn.1 hk.1 (inv_inj.mp heq) (b.no_flat hm hn he _ hn.2)).symm

end Axes
end Chart
end Coords
end R21.GD

