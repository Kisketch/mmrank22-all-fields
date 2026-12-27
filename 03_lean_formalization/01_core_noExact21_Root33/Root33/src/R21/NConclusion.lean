import R21.NFinish
import R21.CYShortEnd
import R21.FixedFields
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

theorem no_alg_closed [IsAlgClosed K] (a : Alg21 K) : False := by
  obtain ⟨p,hr⟩ := prepared_open a
  obtain ⟨ho,hy⟩ := fixed_directions hr
  apply CY.short_end hr ho hy
  intro d hd c ξ t o hfix i j hij hi hj
  obtain ⟨C,hJ,ha,hY⟩ := build_fiber o
  have hx : C.x = o.x := by rw [Fiber.x,hJ,ha]
  have hS : axisSet (d.rescale o.u) t C.y = axisSet d t o.y := by rw [raw_axis,hY]
  have hW (m : Fin 21) (hm : m ∈ axisSet d t o.y) :
      d.W m ∈ fixedColumnSpace (Q := Fin 3) o.x := by
    have hw := C.all_w m (by rw [hS];exact hm)
    rw [hx] at hw
    change (o.u m).val • d.W m ∈ _ at hw
    have hm' := Submodule.smul_mem _ ((o.u m)⁻¹).val hw
    rwa [smul_smul,Units.inv_mul,one_smul] at hm'
  have hs := CY.no_three_common hr ho hd o.x o.y o.xn o.yn (axisSet d t o.y) hfix hW
  have hli := C.two_ind (by rw [hS];exact hs) i j hij (by rw [hS];exact hi) (by rw [hS];exact hj)
  rw [hx] at hli
  exact ⟨hW i hi,hli⟩

theorem finish (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) : False :=
  no_alg_closed ((show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K)))

#print axioms no_alg_closed
#print axioms finish
end R21.Terminal
