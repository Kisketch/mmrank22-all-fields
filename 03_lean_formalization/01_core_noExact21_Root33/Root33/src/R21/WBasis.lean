import R21.WChain
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)}
  {b c x y z : J → K}

theorem chain_basis (h : CleanPair B H) (hb : b ∈ H) (hc : c ∈ H)
    (hbc : LinearIndependent K ![b,c]) (hx : x ∈ B) (hy : y ∈ B)
    (hx0 : x ≠ 0) (h1 : x * b = y * c) (h2 : y * b = z * c) :
    LinearIndependent K ![x,y,z] := by
  have lin (a d : K) (he : a • b + d • c = 0) : a = 0 ∧ d = 0 := by
    rw [LinearIndependent.pair_iff] at hbc
    exact hbc a d he
  have hc0 : c ≠ 0 := by
    intro he
    exact one_ne_zero (lin 0 1 (by simp [he])).2
  have hn : x*c ≠ 0 := fun e => (h x hx c hc e).elim hx0 hc0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  obtain ⟨hxj,hcj⟩ := mul_ne_zero_iff.mp (show x j * c j ≠ 0 from hj)
  let r := b j / c j
  have hr : b j = r * c j := (div_mul_cancel₀ _ hcj).symm
  have hey : y j = r * x j := by
    apply mul_right_cancel₀ hcj
    rw [← show x j * b j = y j * c j from congrFun h1 j,hr];ring
  have hez : z j = r * y j := by
    apply mul_right_cancel₀ hcj
    rw [← show y j * b j = z j * c j from congrFun h2 j,hr];ring
  have hxy : y - r • x ≠ 0 := by
    intro e
    have e' : x * (b - r • c) = 0 := by
      rw [mul_sub,mul_smul_comm,h1,sub_eq_zero.mp e,smul_mul_assoc,sub_self]
    have hb' := (h x hx _ (H.sub_mem hb (H.smul_mem _ hc)) e').resolve_left hx0
    exact one_ne_zero (lin 1 (-r) (by simpa [sub_eq_add_neg] using hb')).1
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have hw' : w 0 • x + w 1 • y + w 2 • z = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hw
  have hwj : w 0 + w 1*r + w 2*r^2 = 0 := by
    apply mul_right_cancel₀ hxj
    rw [zero_mul]
    have e := congrFun hw' j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hez,hey] at e
    linear_combination e
  have hz : (y-r • x) * (w 2 • b + (w 1 + w 2*r) • c) = 0 := by
    funext t
    have ht1 := congrFun h1 t
    have ht2 := congrFun h2 t
    have ht3 := congrFun hw' t
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul] at *
    linear_combination w 2 * ht2 - r * w 2 * ht1 + c t * ht3 - x t * c t * hwj
  have hco := (h _ (B.sub_mem hy (B.smul_mem _ hx)) _
    (H.add_mem (H.smul_mem _ hb) (H.smul_mem _ hc)) hz).resolve_left hxy
  obtain ⟨h₂,h₁⟩ := lin _ _ hco
  rw [h₂,zero_mul,add_zero] at h₁
  rw [h₁,h₂,zero_mul,zero_mul,add_zero,add_zero] at hwj
  fin_cases i <;> assumption

end R21.W
