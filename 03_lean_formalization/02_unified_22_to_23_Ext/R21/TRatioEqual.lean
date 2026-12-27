import R21.TThreeRays
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

theorem strip_plane [Infinite K] (A B C E : Form K)
    (hB : OnPlane A (poly B)) (hC : OnPlane A (poly C))
    (hz : ∀ t, A t = 0 → B t * C t * E t = 0) :
    ∀ t, A t = 0 → E t = 0 := by
  intro t ht
  by_contra he
  obtain ⟨v,hv,h⟩ := plane_product (plane_product hB hC)
    (show OnPlane A (poly E) from ⟨t,ht,by rwa [poly_eval]⟩)
  rw [map_mul,map_mul,poly_eval,poly_eval,poly_eval] at h
  exact h (hz v hv)

theorem ratio_equal [Infinite K] (B : Basis (Fin 3) K (ProfileCol K))
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (F G H : Form K) {P : ProfileCol K → Prop} (hd : R21.Joint.Dense P)
    (he : ∀ t, P t →
      c*B.coord 0 t*B.coord 1 t*(F t-G t) + a*B.coord 1 t*B.coord 2 t*(H t-F t) -
        b*B.coord 0 t*B.coord 2 t*(H t-G t) = 0) : F = G := by
  let X := B.coord 0
  let Y := B.coord 1
  let Z := B.coord 2
  have hp := dense_poly hd (C c * poly X * poly Y * (poly F - poly G) +
    C a * poly Y * poly Z * (poly H - poly F) -
    C b * poly X * poly Z * (poly H - poly G)) (by
      intro t ht
      simp only [map_mul,map_add,map_sub,poly_eval,eval_C]
      exact he t ht)
  have hall (t) : c*X t*Y t*(F t-G t)+a*Y t*Z t*(H t-F t)-b*X t*Z t*(H t-G t) = 0 := by
    have h := congrArg (eval t) hp
    simpa only [map_mul,map_add,map_sub,poly_eval,eval_C,map_zero] using h
  have on (i j : Fin 3) (h : i ≠ j) : OnPlane (B.coord i) (poly (B.coord j)) :=
    ⟨B j,by simp [Basis.coord_apply,h,h.symm],by simp [poly_eval,Basis.coord_apply]⟩
  have hZ : ∀ t, Z t = 0 → (F-G) t = 0 := by
    apply strip_plane Z X Y _ (on 2 0 (by decide)) (on 2 1 (by decide))
    intro t ht
    have hh := hall t
    simp only [ht,mul_zero,zero_mul,add_zero,sub_zero] at hh
    apply mul_left_cancel₀ hc
    rw [mul_zero,LinearMap.sub_apply,← mul_assoc,← mul_assoc,hh]
  have hX : ∀ t, X t = 0 → (H-F) t = 0 := by
    apply strip_plane X Y Z _ (on 0 1 (by decide)) (on 0 2 (by decide))
    intro t ht
    have hh := hall t
    simp only [ht,mul_zero,zero_mul,zero_add,sub_zero] at hh
    apply mul_left_cancel₀ ha
    rw [mul_zero,LinearMap.sub_apply,← mul_assoc,← mul_assoc,hh]
  have hY : ∀ t, Y t = 0 → (H-G) t = 0 := by
    apply strip_plane Y X Z _ (on 1 0 (by decide)) (on 1 2 (by decide))
    intro t ht
    have hh := hall t
    simp only [ht,mul_zero,zero_mul,zero_add,zero_sub,neg_eq_zero] at hh
    apply mul_left_cancel₀ hb
    rw [mul_zero,LinearMap.sub_apply,← mul_assoc,← mul_assoc,hh]
  apply B.ext
  intro i
  fin_cases i
  · exact sub_eq_zero.mp (hZ _ (by simp [Z,Basis.coord_apply]))
  · exact sub_eq_zero.mp (hZ _ (by simp [Z,Basis.coord_apply]))
  · exact (sub_eq_zero.mp (hX _ (by simp [X,Basis.coord_apply]))).symm.trans
      (sub_eq_zero.mp (hY _ (by simp [Y,Basis.coord_apply])))

#print axioms ratio_equal
end R21.Pole
