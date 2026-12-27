import R21.WObstruct
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {U V W : J → Box K}

theorem Blocks.six [IsAlgClosed K] (h : Blocks U V W)
    (hn : ∀ i, W i ≠ 0) (hd : 4 ≤ finrank K (Submodule.span K (Set.range W))) :
    6 ≤ Fintype.card J := by
  by_contra! hc
  let f := Fintype.linearCombination K W
  have hr : 4 ≤ finrank K f.range := by
    unfold f
    rw [Fintype.range_linearCombination]
    exact hd
  have ht := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at ht
  have hj : 4 ≤ Fintype.card J := by omega
  letI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let i : J := Classical.arbitrary J
  obtain ⟨k,hk,hki⟩ := h.visible hn hj i
  have hk0 : k ≠ 0 := fun he => hki (congrFun he i)
  have hl : Submodule.span K {k} ≤ f.ker := by rw [Submodule.span_singleton_le_iff_mem];exact hk
  have hb := Submodule.finrank_mono hl
  rw [finrank_span_singleton hk0] at hb
  have heq : Submodule.span K {k} = f.ker := Submodule.eq_of_le_of_finrank_eq hl
    (by rw [finrank_span_singleton hk0];omega)
  have all (j : J) : k j ≠ 0 := by
    obtain ⟨w,hw,hwj⟩ := h.visible hn hj j
    change w ∈ f.ker at hw
    rw [← heq] at hw
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact fun e => hwj (by simp [e])
  obtain ⟨a,b,hpair⟩ := five_values (K := K) (J := J) (by omega)
  obtain ⟨x,y,hxy,hT⟩ := choose_singular (f (k*a)) (f (k*b))
  let u : J → K := fun j => x * a j + y * b j
  let T := f (k*u)
  have ht' : ¬ IsUnit T := by
    have hz : k*u = x • (k*a) + y • (k*b) := by
      funext j
      simp only [u,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    unfold T
    rw [hz,map_add,map_smul,map_smul]
    exact hT
  have hex (p q : Fin 3) : ∃ c : K, ∀ j, c * k j =
      ((k*u) j • (1 : Box K) - V j * T * U j) p q := by
    have hm := h (k*u) p q
    change (fun j => ((k*u) j • (1 : Box K) - V j * T * U j) p q) ∈ f.ker at hm
    rw [← heq] at hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c,fun j => congrFun hc j⟩
  choose c hcoef using hex
  let A : Box K := Matrix.of c
  have hspec (j : J) : ¬ IsUnit (u j • (1 : Box K) - A) := by
    have hid : k j • (u j • (1 : Box K) - A) = V j * T * U j := by
      rw [smul_sub,smul_smul,sub_eq_iff_eq_add',← sub_eq_iff_eq_add]
      ext p q
      simpa only [A,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Pi.mul_apply,mul_comm] using
        (hcoef p q j).symm
    intro hu
    have hku : IsUnit (k j • (u j • (1 : Box K) - A)) :=
      by
        rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,isUnit_iff_ne_zero]
        rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hu
        exact mul_ne_zero (pow_ne_zero _ (all j)) hu
    rw [hid,Matrix.isUnit_iff_isUnit_det,det_mul,det_mul,isUnit_iff_ne_zero] at hku
    exact ht' ((Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr
      ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hku).1).2)))
  have m1 := spectral_bound A u hspec
  have m2 : 4 ≤ (Set.range u).ncard := hpair x y hxy
  omega

end R21.W
