import R21.GDMoment
import R21.GDRay

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

namespace Axes
variable {C : Chart A} (b : Axes C)

variable [IsAlgClosed K]


theorem ray_sum (X : Mat K)
    (h : ∑ m, b.wt X m * b.z m * C.E m c.first *
      ∏ j ∈ Finset.univ.erase m, b.den j (C.V A.r) = 0) :
    ∑ m, (if b.Ray m then b.wt X m * C.E m c.first else 0) = 0 := by
  have h1 := sub_eq_zero.mpr ((b.moment_p X).trans (b.remove_prod X h).symm)
  rw [← Finset.sum_sub_distrib] at h1
  refine Eq.trans ?_ h1
  apply Finset.sum_congr rfl
  intro m _
  by_cases hz : b.z m = 0
  · by_cases hu : b.u m = 0
    · simp [Ray,hz,hu,wt]
    by_cases he : C.E m c.first = 0 <;> simp [Ray,hz,hu,he]
  simp [Ray,hz]

theorem cancel_x (X : Mat K) (hx : X *ᵥ C.x = 0) :
    ∑ m, (if b.Ray m then b.wt X m * C.E m c.first else 0) = 0 := by
  apply b.ray_sum
  apply cancel_top (P := b.Good) b.good (b.wt X) b.z b.den b.num C.E c.first (C.V A.r)
    (fun m t k => (b.translate m t k).1) (fun m t k => (b.translate m t k).2)
    (fun m => (b.reg m).1) (fun m => (b.reg m).2) (fun _ => 1) (fun _ => 0)
    (Regular.const 1) (Regular.const 0) ⟨0,one_ne_zero⟩
  · intro t;exact ⟨0,0,by simp⟩
  intro t ht
  have hh := b.scaled ht X (by rw [hx,dotProduct_zero])
  rw [hx,dotProduct_zero,mul_zero,mul_zero,zero_mul] at hh
  rw [one_mul]
  exact (mul_eq_zero.mp hh).resolve_left (b.evaluate ht).2.2.1

theorem m_regular (m : Fin 21) : Regular (C.M m) := by
  have hu := ((Regular.lin A.L).mul (Regular.lin (readForm (d.U m) A.g))).sub
    ((Regular.lin A.N).mul (Regular.lin (readForm (d.U m) A.s)))
  have he : C.M m = fun t => A.L t * readForm (d.U m) A.g t - A.N t * readForm (d.U m) A.s t := by
    funext t
    rw [M,B,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    rfl
  rw [he]
  exact hu

theorem cancel_s {m : Fin 21} (hm : b.Mix m) (X : Mat K) (hx : A.s ⬝ᵥ (X *ᵥ C.x) = 0) :
    ∑ n, (if b.Ray n then b.wt X n * C.E n c.first else 0) = 0 := by
  have hE : C.E m ≠ 0 := fun h => hm.1.2.2 (DFunLike.congr_fun h _)
  have hn : ∃ t, C.M m t ≠ 0 := by
    obtain ⟨t,_,ht⟩ := b.good 1 one_ne_zero
    exact ⟨t,by rw [b.ray_ratio hm.1 ht];exact mul_ne_zero (mul_ne_zero hm.2 (b.evaluate ht).2.2.1) (ht.2.2 m hE)⟩
  let F := fun t => ((b.β ⬝ᵥ t) * (A.L t * (A.g ⬝ᵥ (X *ᵥ C.x)))) * b.prod t
  have hF : Regular F := by
    have hh : Regular (fun t => b.β ⬝ᵥ t) := Regular.lin (dotProductBilin K K b.β)
    exact (hh.mul ((Regular.lin A.L).mul (Regular.const _))).mul
      (Regular.prod _ _ (fun n _ => (b.reg n).1))
  apply b.ray_sum
  apply cancel_top (P := b.Good) b.good (b.wt X) b.z b.den b.num C.E c.first (C.V A.r)
    (fun n t k => (b.translate n t k).1) (fun n t k => (b.translate n t k).2)
    (fun n => (b.reg n).1) (fun n => (b.reg n).2) (C.M m) (fun t => b.param m * C.E m t * F t)
    (m_regular m) (((Regular.const _).mul (Regular.lin _)).mul hF) hn
  · intro t
    obtain ⟨a,ha⟩ := b.affine hm.1 t
    refine ⟨a,b.param m * C.E m c.first * F t,?_⟩
    intro k
    refine ⟨ha k,?_⟩
    have ht : F (t+k • c.first) = F t := by
      have hp : b.prod (t+k • c.first) = b.prod t :=
        Finset.prod_congr rfl (fun n _ => (b.translate n t k).1)
      unfold F
      rw [hp,dotProduct_add,dotProduct_smul,b.hβ,smul_zero,add_zero,map_add,map_smul,
        A.Lp,smul_zero,add_zero]
    rw [ht,map_add,map_smul,smul_eq_mul]
    ring
  intro t ht
  rw [b.ray_ratio hm.1 ht]
  have hh : b.slope t * packet (b.wt X) b.den b.num C.E t = F t := b.scaled ht X hx
  rw [← hh]
  ring

end Axes
end Chart
end Coords
end R21.GD

