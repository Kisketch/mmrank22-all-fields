import R21.WExpand
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)} {i : J}

structure Slice (B H : Submodule K (J → K)) (i : J) extends Pencil B (cut H i) where
  unit : (1 : J → K) ∈ B
  d₃ : finrank K B = 3
  dH : finrank K H = 3
  d₅ : finrank K (B * H) = 5
  act : Active H i
  reg : Regular B (cut H i)

namespace Slice
variable (s : Slice B H i)

include s

theorem slice_eq : B * cut H i = cut (B * H) i := exact_cut s.unit s.d₅ i s.act s.reg s.toPencil

theorem two : finrank K (cut H i) = 2 := by
  have h := cut_dim i s.act
  rw [s.dH] at h
  omega

theorem four : finrank K (B * cut H i) = 4 :=
  Pencil.dim_product s.unit s.reg (cut_product s.unit i s.act s.d₅) s.toPencil

theorem nodal (j : J) (hj : Active H j) (hno : ¬ Active (cut H i) j)
    (m : J → K) (hm : m ∈ B) : m j = m i := by
  obtain ⟨b,hb,hbj⟩ := hj
  have ht : (m - m i • 1) * b ∈ B * cut H i := by
    rw [s.slice_eq]
    exact ⟨Submodule.mul_mem_mul (B.sub_mem hm (B.smul_mem _ s.unit)) hb,
      show (m i - m i * 1) * b i = 0 by simp⟩
  have hl : B * cut H i ≤ (LinearMap.proj j : (J → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro u _ a ha
    have hz : a j = 0 := by by_contra hn;exact hno ⟨a,ha,hn⟩
    change u j * a j = 0
    rw [hz,mul_zero]
  have hh : (m j - m i * 1) * b j = 0 := hl ht
  rw [mul_one] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hbj)

theorem minors (w : J → K) (hw : w ∈ H) :
    (s.y i • s.x - s.x i • s.y) * w ∈ B * cut H i ∧
    (s.z i • s.x - s.x i • s.z) * w ∈ B * cut H i ∧
    (s.z i • s.y - s.y i • s.z) * w ∈ B * cut H i := by
  have hl (m n : J → K) (hm : m ∈ B) (hn : n ∈ B) :
      (n i • m - m i • n) * w ∈ B * cut H i := by
    rw [s.slice_eq]
    exact ⟨Submodule.mul_mem_mul (B.sub_mem (B.smul_mem _ hm) (B.smul_mem _ hn)) hw,
      show (n i * m i - m i * n i) * w i = 0 by ring⟩
  exact ⟨hl _ _ s.hx s.hy,hl _ _ s.hx s.hz,hl _ _ s.hy s.hz⟩

def conic : Prop := s.y i ^ 2 = s.x i * s.z i
def Long : Prop := LinearIndependent K (fun n : Fin 6 => s.moment n.val)

theorem dependence (h : s.Long) (a b c d e f : K)
    (he : ∀ j, Active (cut H i) j → a + b * s.param j + c * s.param j ^ 2 +
      d * s.param j ^ 3 + e * s.param j ^ 4 + f * s.param j ^ 5 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  let v : Fin 6 → K := ![a,b,c,d,e,f]
  have hv : ∑ n : Fin 6, v n • s.moment n.val = 0 := by
    funext j
    by_cases hj : Active (cut H i) j
    · simp [v,Fin.sum_univ_succ,Pencil.moment]
      linear_combination s.x j * s.c j * he j hj
    · have hc : s.c j = 0 := by by_contra hn;exact hj ⟨s.c,s.hc,hn⟩
      simp [Finset.sum_apply,Pencil.moment,hc]
  have hz := Fintype.linearIndependent_iff.mp h v hv
  exact ⟨hz 0,hz 1,hz 2,hz 3,hz 4,hz 5⟩

theorem interpolate (m : J → K) (hm : m ∈ B * cut H i) :
    ∃ a b c d : K, ∀ j, Active (cut H i) j →
     (a + b * s.param j + c * s.param j ^ 2 + d * s.param j ^ 3) * (s.x j * s.c j) = m j := by
  obtain ⟨a,b,c,d,rfl⟩ := s.rep₄ s.d₃ s.two m hm
  refine ⟨a,b,c,d,?_⟩
  intro j _
  simp only [Pencil.moment,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Slice
end R21.W
