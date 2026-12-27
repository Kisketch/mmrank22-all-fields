import R21.D0Scalar

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.SingleChart
variable {K J : Type*} [Field K] [Fintype J] (C : SingleChart K J)

theorem shifts (hn : ¬ C.X ≤ C.Q)
    (rightU : C.P * C.Y ≤ C.U) (hcross : C.X * (C.Q ⊓ C.U) ≤ C.U) :
    ∃ x ∈ C.X, x ∉ C.Y ∧ ∃ y ∈ C.Y, y ∉ C.X ∧
      (∀ a ∈ C.W, x*a ∈ C.V) ∧ (∀ a ∈ C.W, y*a ∈ C.V) := by
  classical
  obtain ⟨u,hu,hu',v,hv,hv'⟩ := C.axes
  obtain ⟨c,hc⟩ := C.scalar_shift hn u (Submodule.mem_sup_left hu)
    (fun w hw => hcross (Submodule.mul_mem_mul hu ⟨hw.2,Submodule.mem_sup_left hw.1⟩))
  obtain ⟨d,hd⟩ := C.scalar_shift hn v (Submodule.mem_sup_right hv) (by
    intro w hw
    rw [mul_comm]
    exact rightU (Submodule.mul_mem_mul hw.1 hv))
  refine ⟨_,C.X.sub_mem hu (C.X.smul_mem c C.hX), ?_, _, C.Y.sub_mem hv (C.Y.smul_mem d C.hY),
    ?_,hc,hd⟩
  · intro h; exact hu' (by simpa using C.Y.add_mem h (C.Y.smul_mem c C.hY))
  · intro h; exact hv' (by simpa using C.X.add_mem h (C.X.smul_mem d C.hX))

theorem zero_pair [Infinite K] (hn : ¬ C.X ≤ C.Q)
    (x y : J → K) (hx : x ∈ C.X) (hx' : x ∉ C.Y) (hy : y ∈ C.Y) (hy' : y ∉ C.X)
    (hX : ∀ a ∈ C.W, x*a ∈ C.V) (hY : ∀ a ∈ C.W, y*a ∈ C.V) :
    ∃ w ∈ C.W, w ∉ K ∙ (1 : J → K) ∧ x*w = 0 ∧ y*w = 0 := by
  classical
  let bad := fun i : J => -x i / y i
  obtain ⟨t,ht⟩ := (Set.finite_range bad).exists_notMem
  let z := x + t • y
  have hz (i) (hi : z i = 0) : x i = 0 ∧ y i = 0 := by
    change x i + t * y i = 0 at hi
    by_cases h : y i = 0
    · exact ⟨by simpa [h] using hi,h⟩
    · exact (ht ⟨i,(div_eq_iff h).mpr (eq_neg_of_add_eq_zero_right hi).symm⟩).elim
  let f := LinearMap.mulLeft K z
  have hle : C.W.map f ≤ C.V := by
    rintro _ ⟨a,ha,rfl⟩
    change (x + t • y) * a ∈ C.V
    rw [add_mul,smul_mul_assoc]
    exact C.V.add_mem (hX _ ha) (C.V.smul_mem _ (hY _ ha))
  have hne : C.W.map f ≠ C.V := by
    intro he
    have hsur (a) (ha : a ∈ C.V) : ∃ b ∈ C.W, z*b = a := he.ge ha
    obtain ⟨b,hb,hb1⟩ := hsur _ C.oneV
    have hi : Function.Injective f := by
      intro v w h
      funext i
      have h0 : z i * b i = 1 := congrFun hb1 i
      exact mul_left_cancel₀ (left_ne_zero_of_mul (h0.symm ▸ one_ne_zero)) (congrFun h i)
    obtain ⟨a,ha,ha'⟩ := outside_line C.W C.inter
    have collapse (v : J → K) (hv : v ∈ C.V) (hvw : ∀ b ∈ C.W, v*b ∈ C.V) :
        ∃ c : K, v = c • z := by
      obtain ⟨u,hu,hux⟩ := hsur v hv
      obtain ⟨w,hw,hw'⟩ := hsur _ (hvw a ha)
      have hew : a*u = w := by
        apply hi
        change z*(a*u) = z*w
        rw [hw',mul_left_comm,hux,mul_comm]
      have hmem := C.W_detect hn ha ha' (C.pR hu.1) (C.pR (hew.symm ▸ hw.1))
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (C.WV hn hu hmem)
      exact ⟨c, by rw [← hux, ← hc,mul_smul_comm,mul_one]⟩
    obtain ⟨r,hr⟩ := collapse x (Submodule.mem_sup_left hx) hX
    obtain ⟨q,hq⟩ := collapse y (Submodule.mem_sup_right hy) hY
    have hnq : q ≠ 0 := by
      intro h
      exact hy' (by rw [hq,h,zero_smul]; exact C.X.zero_mem)
    have hzy := (C.Y.smul_mem_iff hnq).mp (show q • z ∈ C.Y by rwa [← hq])
    exact hx' (by rw [hr]; exact C.Y.smul_mem _ hzy)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  have hdim := (f.domRestrict C.W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq C.W,
    Submodule.map_comap_subtype, show finrank K C.W = 3 from C.inter] at hdim
  rw [C.dimV] at hlt
  have hpos : C.W ⊓ f.ker ≠ ⊥ := by
    intro h; rw [h,finrank_bot] at hdim; omega
  obtain ⟨w,⟨hw,hk⟩,hw'⟩ := (C.W ⊓ f.ker).ne_bot_iff.mp hpos
  have hzw : z*w = 0 := hk
  have hxy (i : J) : x i * w i = 0 ∧ y i * w i = 0 := by
    rcases mul_eq_zero.mp (show z i * w i = 0 from congrFun hzw i) with h | h
    · simp [(hz i h).1,(hz i h).2]
    · simp [h]
  have hxw : x*w = 0 := funext (fun i => (hxy i).1)
  refine ⟨w,hw,?_,hxw,funext (fun i => (hxy i).2)⟩
  intro h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  rw [← hc,mul_smul_comm,mul_one] at hxw
  rcases smul_eq_zero.mp hxw with h0 | h0
  · exact hw' (by rw [← hc,h0,zero_smul])
  · exact hx' (by rw [h0]; exact C.Y.zero_mem)

end Kernel21.D0.SingleChart