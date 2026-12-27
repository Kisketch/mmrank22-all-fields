import R21.HRowProbe
import R21.HAtBase
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]


theorem no_repeated (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed) (hp : F.Repeated p) : False := by
  obtain ⟨u,hu,he⟩ := F.find_row
  obtain ⟨v,hv,hprobe⟩ := F.choose_test hd hn hp u hu he
  obtain ⟨t,w,ht,hx,hy,hi,hw,ha⟩ := F.flat_witness hd
  let L : Form K := (c.last ⬝ᵥ v) • F.X - F.rowCoeff F.X u v • F.Y
  let N := Variation.sideForm A w
  have hL : OnPlane F.Z (poly L) := by
    refine ⟨F.B 0,by simp [Z,Basis.coord_apply],?_⟩
    rw [poly_eval]
    simp [L,X,Y,Basis.coord_apply,hv]
  have hB : OnPlane F.Z (poly F.X * poly F.Y * poly (A.primary i) * poly N) := by
    refine ⟨t,ht,?_⟩
    simp only [map_mul,poly_eval,N,Variation.side_eval]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hi) ha
  obtain ⟨z,hz,hz'⟩ := plane_product hL hB
  simp only [map_mul,poly_eval,N,Variation.side_eval,mul_ne_zero_iff] at hz'
  obtain ⟨hL',⟨⟨hx',hy'⟩,hi'⟩,ha'⟩ := hz'
  obtain ⟨r,hr⟩ := F.flat_factor hd hn z hz hx' hy'
  have hr0 : r ≠ 0 := by
    intro h0
    have hh := F.x_probe hd hn z u w hu r hr
    rw [h0,zero_mul] at hh
    exact mul_ne_zero hx' (unscaled_ne z w hi' hw ha') hh
  have hX := F.x_probe hd hn z u v hu r hr
  have hY := F.y_probe hd hn z u v hu he r hr hprobe
  apply mul_ne_zero hr0 hL'
  simp only [L,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination F.Y z * hX - F.X z * hY

#print axioms no_repeated
end Plane
end Axes
end R21.Solo
