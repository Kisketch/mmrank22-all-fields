import R21.PairedRead

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

structure Chart (K : Type*) [Field K] where
  e : Fin 2 → Vec K
  s : Fin 2 → Vec K
  t : Fin 2 → Vec K
  z : Vec K
  x : Vec K
  coord : Vec K →ₗ[K] (K × K)
  col : ∀ p, x ⬝ᵥ p = 0 → p = (coord p).1 • e 0 + (coord p).2 • e 1
  col_mem : ∀ j, x ⬝ᵥ e j = 0
  right : ∀ j k, s j ⬝ᵥ t k = if j = k then 1 else 0
  killed : ∀ j, s j ⬝ᵥ z = 0
  pair : ∀ p q, ∃ A : Mat K, A *ᵥ e 0 = p ∧ A *ᵥ e 1 = q
  rows_complete : ∀ C : Mat K, C *ᵥ z = 0 →
    C = vecMulVec (C *ᵥ t 0) (s 0) + vecMulVec (C *ᵥ t 1) (s 1)

theorem lift_section {K I : Type*} [Field K] (x : Vec K) (R : Mat K →ₗ[K] (I → K))
    (D : Submodule K (I → K)) (hle : D ≤ (R.comp (rows x).ker.subtype).range) :
    ∃ C : D →ₗ[K] Mat K, ∀ d : D, R (C d) = d.val ∧ x ᵥ* C d = 0 := by
  let P := (rows x).ker
  let L := R.comp P.subtype
  have hsur : Function.Surjective L.rangeRestrict := by
    rintro ⟨_,p,rfl⟩
    exact ⟨p,rfl⟩
  obtain ⟨σ,hσ⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsur)
  let T := σ.comp (Submodule.inclusion hle)
  refine ⟨P.subtype.comp T, fun d => ⟨?_,(T d).property⟩⟩
  have he := DFunLike.congr_fun hσ (Submodule.inclusion hle d)
  exact congrArg Subtype.val he

noncomputable def crossCoords {K : Type*} [Field K] (c : Chart K) :
    Mat K →ₗ[K] (K × K) :=
  ((LinearMap.fst K K K).comp (c.coord.comp (evAt (c.t 1)))).prod
    ((LinearMap.snd K K K).comp (c.coord.comp (evAt (c.t 0))))

theorem in_columns {K : Type*} [Field K] (c : Chart K) (C : Mat K)
    (hc : c.x ᵥ* C = 0) (w : Vec K) :
    C *ᵥ w = (c.coord (C *ᵥ w)).1 • c.e 0 + (c.coord (C *ᵥ w)).2 • c.e 1 := by
  apply c.col
  have h : c.x ⬝ᵥ (C *ᵥ w) = (c.x ᵥ* C) ⬝ᵥ w := by
    simp only [dotProduct,Matrix.mulVec,Matrix.vecMul,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h,hc,zero_dotProduct]

theorem read_two_off {K I : Type*} [Field K] (c : Chart K) (R : Mat K →ₗ[K] (I → K))
    (hd : ∀ j, R (vecMulVec (c.e j) (c.s j)) = 0)
    (C : Mat K) (hc : c.x ᵥ* C = 0) (hz : C *ᵥ c.z = 0) :
    R C = (crossCoords c C).1 • R (vecMulVec (c.e 0) (c.s 1)) +
      (crossCoords c C).2 • R (vecMulVec (c.e 1) (c.s 0)) := by
  have hm (a b : K) (s : Vec K) :
      vecMulVec (a • c.e 0 + b • c.e 1) s =
        a • vecMulVec (c.e 0) s + b • vecMulVec (c.e 1) s := by
    ext; simp [vecMulVec,add_mul,mul_assoc]
  conv_lhs => rw [c.rows_complete C hz,in_columns c C hc (c.t 0),in_columns c C hc (c.t 1)]
  rw [hm,hm,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    hd,hd,smul_zero,smul_zero,zero_add,add_zero,add_comm]
  rfl

#print axioms lift_section
#print axioms read_two_off
end R21.Outside
