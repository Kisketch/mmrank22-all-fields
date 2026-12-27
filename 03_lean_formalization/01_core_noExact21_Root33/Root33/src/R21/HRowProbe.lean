import R21.HFlatRow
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


theorem y_probe (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed)
    (t u v : ProfileCol K) (hu : u ⬝ᵥ A.x = 1) (he : u ⬝ᵥ e.first = 0)
    (r : K) (hr : ∀ j, F.Z (A.observed j) ≠ 0 → eval t (A.cleared j) = r * A.primary j (F.B 1))
    (hv : ∀ j, F.RayLive j → u ⬝ᵥ (d.W j *ᵥ v) = 0) :
    F.Y t * (flatRow A t ⬝ᵥ v) = r * (c.last ⬝ᵥ v) := by
  rw [← F.flat_y_coeff hd hn u v hu]
  apply F.row_test t u v hu r hr
  intro j hz h0 hy
  by_cases hj : j ∈ e.support
  · obtain ⟨n,hW⟩ := e.U_mem hj
    change vecMulVec e.first n = d.W j at hW
    rw [← hW,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,he,smul_zero]
  have hne : A.cleared j ≠ 0 := fun h => h0 (by rw [h,map_zero])
  exact hv j ⟨hj,hz,by by_contra hx;exact hne (F.no_flat_x hd hn j hz hx),hy,hne⟩

theorem x_probe (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed)
    (t u v : ProfileCol K) (hu : u ⬝ᵥ A.x = 1)
    (r : K) (hr : ∀ j, F.Z (A.observed j) ≠ 0 → eval t (A.cleared j) = r * A.primary j (F.B 1)) :
    F.X t * (flatRow A t ⬝ᵥ v) = r * F.rowCoeff F.X u v := by
  apply F.row_test t u v hu r hr
  intro j hz h0 hx
  exact (h0 (by rw [F.no_flat_x hd hn j hz hx,map_zero])).elim

theorem unscaled_ne (t v : ProfileCol K) (hi : A.primary i t ≠ 0)
    (hv : c.last ⬝ᵥ v = 0) (ha : A.side t ⬝ᵥ v ≠ 0) : flatRow A t ⬝ᵥ v ≠ 0 := by
  rw [flatRow,sub_dotProduct,smul_dotProduct,smul_dotProduct,hv,smul_zero,sub_zero,smul_eq_mul]
  exact mul_ne_zero hi ha

theorem choose_test (hd : R21.Joint.Dense (F.At p)) (hn : ¬ F.Mixed) (hp : F.Repeated p)
    (u : ProfileCol K) (hu : u ⬝ᵥ A.x = 1) (he : u ⬝ᵥ e.first = 0) :
    ∃ v, c.last ⬝ᵥ v ≠ 0 ∧ ∀ j, F.RayLive j → u ⬝ᵥ (d.W j *ᵥ v) = 0 := by
  obtain ⟨t,v,ht,hx,hy,hi,hv,ha⟩ := F.flat_witness hd
  obtain ⟨r,hr⟩ := F.flat_factor hd hn t ht hx hy
  have hn' : ∃ j, F.RayLive j ∧ u ⬝ᵥ (d.W j *ᵥ v) ≠ 0 := by
    by_contra! h
    have hY := F.y_probe hd hn t u v hu he r hr h
    rw [hv,mul_zero] at hY
    exact mul_ne_zero hy (unscaled_ne t v hi hv ha) hY
  obtain ⟨j,hj,hj'⟩ := hn'
  obtain ⟨w,hw⟩ := exists_dotProduct_eq_one _ c.last_ne_zero
  let a := (u ⬝ᵥ (d.W j *ᵥ w)) / (u ⬝ᵥ (d.W j *ᵥ v))
  refine ⟨w - a • v,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_smul,hv,smul_zero,sub_zero,dotProduct_comm,hw]
    exact one_ne_zero
  intro k hk
  rw [F.one_ray hd hp k j hk hj,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hj').symm

#print axioms y_probe
#print axioms x_probe
#print axioms choose_test
end Plane
end Axes
end R21.Solo
