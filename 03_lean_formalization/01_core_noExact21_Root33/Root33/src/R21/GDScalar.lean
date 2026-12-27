import R21.GDSecant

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

theorem lin_cancel (D F H E : Form K) (x : ProfileCol K) (hx : D x = 1)
    (hf : F x = 0) {P : ProfileCol K → Prop} (hd : R21.Joint.Dense P)
    (he : ∀ t, P t → D t * H t = E t * F t) :
    ∀ t, H t = E x * F t := by
  have h (t) : D t * H t - E t * F t = 0 :=
    (((Regular.lin D).mul (Regular.lin H)).sub ((Regular.lin E).mul (Regular.lin F))).everywhere
      (P := P) hd (fun t ht => sub_eq_zero.mpr (he t ht)) t
  have h0 := h x
  rw [hx,hf,mul_zero,one_mul,sub_zero] at h0
  intro t
  have ht := h (x+t)
  rw [map_add,map_add,map_add,map_add,hx,hf,h0] at ht
  linear_combination ht - h t

theorem aux_row (ε G : ProfileCol K) (hε : ε ≠ 0) :
    ∃ g x : ProfileCol K, g ⬝ᵥ G = 0 ∧ g ⬝ᵥ x = 1 ∧ ε ⬝ᵥ x = 0 := by
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ hε
  obtain ⟨g,hg,hG,hgu⟩ := separate_two G u
  have hi : LinearIndependent K ![g,ε] := by
    rw [linearIndependent_fin2]
    refine ⟨hε,?_⟩
    intro r hr
    change r • ε = g at hr
    rw [← hr,smul_dotProduct,dotProduct_comm ε,hu,smul_eq_mul,mul_one] at hgu
    exact hg (by rw [← hr,hgu,zero_smul])
  obtain ⟨x,_,hx,hx',_,_⟩ := two_independent_dual_rows _ _ hi
  exact ⟨g,x,hG,by rwa [dotProduct_comm],by rwa [dotProduct_comm]⟩

noncomputable def evalRow (m n : Fin 21) (v : ProfileCol K) : Form K :=
  (v ⬝ᵥ b.U m n) • S (A := A) - (v ⬝ᵥ b.B m n) • A.N

theorem row_eq {m n : Fin 21} (t v : ProfileCol K) :
    b.evalRow m n v t = S (A := A) t * (v ⬝ᵥ b.U m n) - A.N t * (v ⬝ᵥ b.B m n) := by
  rw [evalRow,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem coeff {m n : Fin 21} (hm : b.Mix m) (hn : b.Mix n) (he : b.param m ≠ b.param n) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ t, b.evalRow m n e.last t = κ * (e.last ⬝ᵥ t) := by
  obtain ⟨hG,hB⟩ := b.epsilon_diff hm hn he
  obtain ⟨g,x,hg,hx,hx'⟩ := aux_row e.last (b.G m n) e.last_ne_zero
  have h := lin_cancel (dotProductBilin K K g) (dotProductBilin K K e.last)
    (b.evalRow m n e.last) (b.evalRow m n g) x hx hx' b.good (by
      intro t ht
      obtain ⟨a,ha⟩ := b.secant hm hn ht
      have eq (v : ProfileCol K) (hv : v ⬝ᵥ b.G m n = 0) : b.evalRow m n v t = a * (v ⬝ᵥ t) := by
        have hh := congrArg (fun u => v ⬝ᵥ u) ha
        rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,
          dotProduct_smul,hv,smul_zero,sub_zero,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
        rw [b.row_eq];exact hh
      rw [eq e.last hG,eq g hg]
      change (g ⬝ᵥ t) * _ = _ * (e.last ⬝ᵥ t)
      ring)
  refine ⟨_,?_,h⟩
  intro hz
  obtain ⟨t,h1,h2⟩ := A.split (-1) 1
  have hh := h t
  rw [b.row_eq,hz,zero_mul,S,LinearMap.add_apply,h1,h2,neg_add_cancel,zero_mul,one_mul,zero_sub] at hh
  exact hB (neg_eq_zero.mp hh)

def Wide (b : Axes C) (t : ProfileCol K) : Prop := b.Good t ∧ e.last ⬝ᵥ t ≠ 0

theorem wide : R21.Joint.Dense b.Wide := by
  have h0 : dotProductBilin K K e.last ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ e.last_ne_zero
    intro hz
    have hh : e.last ⬝ᵥ v = 0 := DFunLike.congr_fun hz _
    rw [dotProduct_comm,hv] at hh
    exact one_ne_zero hh
  exact dense_avoid b.good _ h0

theorem full_secant {m n : Fin 21} (hm : b.Mix m) (hn : b.Mix n)
    (he : b.param m ≠ b.param n) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ t, b.Wide t →
      S (A := A) t • b.U m n - A.N t • b.B m n - b.slope t • b.G m n = κ • t := by
  obtain ⟨κ,hκ,h⟩ := b.coeff hm hn he
  refine ⟨κ,hκ,?_⟩
  intro t ht
  obtain ⟨a,ha⟩ := b.secant hm hn ht.1
  have hh := congrArg (fun u => e.last ⬝ᵥ u) ha
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,(b.epsilon_diff hm hn he).1,smul_zero,sub_zero,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    ← b.row_eq,h] at hh
  exact ha.trans (by rw [mul_right_cancel₀ ht.2 hh])

end Axes
end Chart
end Coords
end R21.GD

