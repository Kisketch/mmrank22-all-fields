import R21.TPoleHit
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} (S : Samples b)

variable [Infinite K] {D : Form K}

theorem minor_zero (hD : S.IsPole D) (i : Fin 21) (hi : D (d.V i *ᵥ b.x) ≠ 0)
    (u v t : ProfileCol K) (ht : D t = 0) :
    readForm b.Y u t * readForm (d.U i) v t - readForm b.Y v t * readForm (d.U i) u t = 0 := by
  let N := poly (readForm b.Y u) * poly (readForm (d.U i) v) -
    poly (readForm b.Y v) * poly (readForm (d.U i) u)
  have he (r) : eval r N = readForm b.Y u r * readForm (d.U i) v r -
      readForm b.Y v r * readForm (d.U i) u r := by
    simp only [N,map_mul,map_sub,poly_eval]
  by_contra hn
  have hN : OnPlane D N := ⟨t,ht,by rwa [he]⟩
  let m := D (d.V i *ᵥ b.x)
  have hreg : RegularAt S.P D (fun r => eval r N * S.fp r) := by
    have hr := (((S.trace_regular hD.1 v i).mul (RegularAt.lin (readForm (d.U i) u))).sub
      ((S.trace_regular hD.1 u i).mul (RegularAt.lin (readForm (d.U i) v)))).mul
        (RegularAt.const m⁻¹)
    apply hr.congr
    intro r _
    rw [he]
    change _ * (D (d.V i *ᵥ b.x))⁻¹ = _
    field_simp
    <;> ring
  obtain ⟨U,V,hU,hV⟩ := hreg
  exact hD.2 ⟨U*N,V,plane_product hU hN,fun r hr => by rw [map_mul,mul_assoc,hV r hr]⟩

theorem divide_minor (A B C E D : Form K) (p : ProfileCol K) (hp : D p = 1)
    (hz : ∀ t, D t = 0 → A t * B t - C t * E t = 0) :
    ∃ L : Form K, ∀ t, A t * B t - C t * E t = D t * L t := by
  let L := (A p • B + B p • A) - (C p • E + E p • C) - (A p * B p - C p * E p) • D
  refine ⟨L,fun t => ?_⟩
  have hh := hz (t - D t • p) (by rw [map_sub,map_smul,hp,smul_eq_mul,mul_one,sub_self])
  simp only [map_sub,map_smul,smul_eq_mul] at hh
  simp only [L,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination hh

theorem linear_ratio (hD : S.IsPole D) (i : Fin 21) (hi : D (d.V i *ᵥ b.x) ≠ 0)
    (ha : b.row i ≠ 0) (u v : ProfileCol K) :
    ∃ L : Form K, ∀ t, readForm b.Y u t * readForm (d.U i) v t -
      readForm b.Y v t * readForm (d.U i) u t = b.row i t * L t := by
  obtain ⟨L,hL⟩ := divide_minor _ _ _ _ _ _ hD.1 (S.minor_zero hD i hi u v)
  have hp : b.row i b.p ≠ 0 := by
    intro hz
    apply ha
    exact LinearMap.ext (fun t => by rw [S.active_row hD i hi,hz,zero_mul];rfl)
  refine ⟨(b.row i b.p)⁻¹ • L,fun t => ?_⟩
  rw [hL,S.active_row hD i hi,LinearMap.smul_apply,smul_eq_mul]
  field_simp

#print axioms minor_zero
#print axioms divide_minor
#print axioms linear_ratio
end Samples
end R21.Pole
