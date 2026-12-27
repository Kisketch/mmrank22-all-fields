import R21.TTwoPoles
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

theorem kernel_regular (hD : D b.p = 1) (w u : ProfileCol K) (hu : D u = 0)
    (g : ProfileCol K) :
    RegularAt S.P D (fun t => g ⬝ᵥ (b.action t (S.L t) (S.F t) w *ᵥ u)) := by
  let c := fun i => g ⬝ᵥ (d.W i *ᵥ S.β)
  let X := fun i t => b.row i u * (readForm (d.U i) w t * S.z t i) * c i
  have h (i) : RegularAt S.P D (X i) := by
    by_cases hz : b.row i u = 0
    · exact (RegularAt.const 0).congr (fun t _ => by simp [X,hz])
    have hB : OnPlane D (poly (b.row i)) :=
      ⟨u,hu,by rw [poly_eval];exact hz⟩
    have hZ : RegularAt S.P D (fun t => S.z t i) := by
      apply RegularAt.cancel _ hB
      exact (RegularAt.lin (b.height i)).congr (fun t ht => ((S.hv t ht).weight i).symm)
    exact ((RegularAt.const (b.row i u)).mul
      ((RegularAt.lin (readForm (d.U i) w)).mul hZ)).mul (RegularAt.const (c i))
  apply (RegularAt.sum Finset.univ X (fun i _ => h i)).congr
  intro t ht
  rw [S.reconstruct t ht,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dotProduct_smul,smul_eq_mul]
  rfl

theorem trace_regular (hD : D b.p = 1) (w : ProfileCol K) (i : Fin 21) :
    RegularAt S.P D (fun t =>
      readForm (d.U i) w t * S.z t i - (readForm b.Y w t * S.fp t) * D (d.V i *ᵥ b.x)) := by
  let e := fun j : Fin 3 => (Pi.single j 1 : ProfileCol K)
  let u := fun j => e j - D (e j) • b.p
  have hu (j) : D (u j) = 0 := by
    unfold u
    rw [map_sub,map_smul,hD,smul_eq_mul,mul_one,sub_self]
  let X := fun j t => d.V i j ⬝ᵥ (b.action t (S.L t) (S.F t) w *ᵥ u j)
  apply (RegularAt.sum Finset.univ X (fun j _ => S.kernel_regular hD w _ (hu j) _)).congr
  intro t ht
  let v := d.V i *ᵥ b.x
  let M := b.action t (S.L t) (S.F t) w
  have hv : ∑ j, v j • e j = v := by ext j;simp [e,Finset.sum_apply,Pi.single_apply]
  have hD' : D v = ∑ j, v j * D (e j) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg D hv.symm
  have hx (j) : X j t = (d.V i * M) j j - (readForm b.Y w t * S.fp t) * (v j * D (e j)) := by
    change d.V i j ⬝ᵥ (M *ᵥ (e j - D (e j) • b.p)) = _
    have hM : M *ᵥ b.p = (readForm b.Y w t * S.fp t) • b.x := b.action_p _ _ _ _
    rw [mulVec_sub,mulVec_smul,hM,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,dotProduct_mulVec]
    have he : (d.V i j ᵥ* M) ⬝ᵥ e j = (d.V i * M) j j := by
      rw [show e j = Pi.single j 1 from rfl,dotProduct_single,mul_one]
      rfl
    rw [he,show v j = d.V i j ⬝ᵥ b.x from rfl]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hx j),Finset.sum_sub_distrib,← Finset.mul_sum,← hD']
  exact congrArg (fun s => s - (readForm b.Y w t * S.fp t) * D v) ((S.hv t ht).coordinate w i)

#print axioms kernel_regular
#print axioms trace_regular
end Samples
end R21.Pole
