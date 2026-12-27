import R21.TActiveNonzero
import R21.TProjectRatio
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {x T l a y h f : ProfileCol K} {J : (Mat K)ˣ} {ζ : Fin 21 → K}

theorem det_identity (q A B L M X Y P R Z W G F H I c : K)
    (hq : q ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hx : A * X = (c * G) * L) (hy : B * Y = G * M)
    (h1 : A * (q * H) + (c * G) * P + (c * F) * Z = 0)
    (h2 : B * (q * I) + G * R + F * W = 0)
    (h3 : R * L = P * M) (h4 : W * L = Z * M) : X * I = Y * H := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hq hA) hB)
  linear_combination (A*X) * h2 - (B*Y) * h1 - (G*R+F*W) * hx + (c*G*P+c*F*Z) * hy -
    (c*G*G)*h3 - (c*G*F)*h4

theorem col_first (hp : PairEq d η J a y h f ζ) (hy : y ⬝ᵥ l = 0) (i : Fin 21) :
    (a ⬝ᵥ (d.U i *ᵥ η)) * (h ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ l))) =
    ((h + (y ⬝ᵥ a) • f) ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a))) * (l ⬝ᵥ (d.U i *ᵥ η)) := by
  have h1 := hp.2.2.2 i l
  rw [hy,zero_mul,add_zero] at h1
  rw [h1,add_dotProduct,smul_dotProduct,smul_eq_mul,hp.2.2.2 i a]
  ring

theorem col_det (hp : PairEq d η J a y h f ζ)
    (hc : ColumnData d η x T l J a y h f) (hy : y ⬝ᵥ l = 0) (hy0 : y ≠ 0)
    (hT : ∃ r : K, r ≠ 0 ∧ J.val *ᵥ l = r • T)
    (hR : TwoRows d η (J.val *ᵥ a) y h f (y ⬝ᵥ a))
    (i r : Fin 21) (c : K) (hc0 : c ≠ 0)
    (hix : d.V i *ᵥ (J.val *ᵥ a) = c • (d.V r *ᵥ (J.val *ᵥ a)))
    (hv : ¬ (h ⬝ᵥ (d.V r *ᵥ (J.val *ᵥ a)) = 0 ∧ f ⬝ᵥ (d.V r *ᵥ (J.val *ᵥ a)) = 0))
    (hi : l ⬝ᵥ (d.U i *ᵥ η) ≠ 0) (hr : a ⬝ᵥ (d.U r *ᵥ η) ≠ 0) :
    d.V i *ᵥ T ≠ 0 ∧
      (h ⬝ᵥ (d.V i *ᵥ T)) * (f ⬝ᵥ (d.V r *ᵥ T)) =
      (h ⬝ᵥ (d.V r *ᵥ T)) * (f ⬝ᵥ (d.V i *ᵥ T)) := by
  have hvi : ¬ (h ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)) = 0 ∧ f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)) = 0) := by
    simp only [hix,dotProduct_smul,smul_eq_mul,mul_eq_zero,hc0,false_or]
    exact hv
  obtain ⟨ha,hne⟩ := active_nonzero hp hc hy hT i hi hvi
  obtain ⟨u,hu,hyu,hui,hur⟩ := common_killer _ _ _ _ _ hR i r c hc0 hix hv
  have hratio := project_ratio y u l _ _ hy0 hu hy hyu hui hur hi
  obtain ⟨z,p,q,hq,ho⟩ := hc.2
  have h1 := col_eq hp z p q ho i
  have hx := col_first hp hy i
  dsimp only at h1
  rw [hix,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h1
  rw [hix,dotProduct_smul,smul_eq_mul] at hx
  have he := det_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq ha hr hx
    (col_first hp hy r) h1 (col_eq hp z p q ho r)
    (hratio _ p.property) (hratio _ z.property)
  obtain ⟨k,hk,he'⟩ := hT
  simp only [he',mulVec_smul,dotProduct_smul,smul_eq_mul] at he
  refine ⟨hne,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hk hk)
  linear_combination he

#print axioms det_identity
#print axioms col_det
end R21.Pole
