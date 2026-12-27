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

noncomputable def Y (m : Fin 21) (η : ProfileCol K) :=
  (A.L η + A.N η) • (d.V m *ᵥ C.Z) - (A.N η + b.param m * b.slope η) • C.T m

theorem ray_eq {m : Fin 21} (hm : b.Ray m) (h : b.Good η)
    (f F : ProfileCol K)
    (he : C.M m η * (f ⬝ᵥ C.T m) = C.E m η * (f ⬝ᵥ (d.V m *ᵥ C.W η) + F ⬝ᵥ C.V m)) :
    f ⬝ᵥ (b.Y m η) + F ⬝ᵥ C.V m = 0 := by
  have hn := h.2.2 m (fun hz => hm.2.2 (DFunLike.congr_fun hz _))
  rw [b.ray_ratio hm h,W,mulVec_sub,mulVec_smul,mulVec_smul,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at he
  rw [Y,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  unfold T at *
  apply mul_left_cancel₀ hn
  linear_combination -he

theorem same_ray {m n : Fin 21} (hm : b.Ray m) (hn : b.Ray n)
    (ht : b.param m = b.param n) (h : b.Good η) :
    let q := b.u m / b.u n
    ∃ a : K, (A.L η + A.N η) • ((d.V m - q • d.V n) *ᵥ C.Z) -
      (A.N η + b.param m * b.slope η) • ((d.V m - q • d.V n) *ᵥ e.first) = a • η := by
  let s := b.point h
  let q := b.u m / b.u n
  have hv : C.V m = q • C.V n := by
    rw [b.ray_v hm,b.ray_v hn,ht,smul_smul,show q * b.u n = b.u m from div_mul_cancel₀ _ hn.2.1]
  have he (f F : ProfileCol K) (he : ∀ i, C.M i η * (f ⬝ᵥ C.T i) =
      C.E i η * (f ⬝ᵥ (d.V i *ᵥ C.W η) + F ⬝ᵥ C.V i)) :
      (b.Y m η - q • b.Y n η) ⬝ᵥ f = 0 := by
    have h1 := b.ray_eq hm h f F (he m)
    have h2 := b.ray_eq hn h f F (he n)
    rw [hv,dotProduct_smul,smul_eq_mul] at h1
    rw [dotProduct_comm,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    linear_combination h1 - q*h2
  obtain ⟨a,ha⟩ := two_q_annihilators_detect_line η _ _ _ s.o.hn s.o.hp.1 s.o.hp.2.1
    s.o.hp.2.2.1 (he _ _ s.eh) (he _ _ s.ef)
  refine ⟨a,?_⟩
  rw [← ha]
  simp only [Y,T,ht,sub_mulVec,smul_mulVec,q]
  module

def FlatSlope (b : Axes C) (v : K) : Prop :=
  ∃ a : K, R21.Joint.Dense (fun η => b.Good η ∧ A.N η + v * b.slope η = a * (A.L η + A.N η))

theorem nzS [IsAlgClosed K] :
    R21.Joint.Dense (fun η => b.Good η ∧ A.L η + A.N η ≠ 0) := by
  obtain ⟨t,h1,h2⟩ := A.split 1 0
  have he : A.L + A.N ≠ 0 := fun h => one_ne_zero
    ((by rw [LinearMap.add_apply,h1,h2,add_zero] : (A.L + A.N) t = 1).symm.trans (DFunLike.congr_fun h t))
  exact dense_avoid b.good _ he

theorem recover {B : Mat K} (hx : B *ᵥ C.x = 0)
    (hZ : B *ᵥ C.Z = 0) (hT : B *ᵥ e.first = 0) : B = 0 := by
  have ht : A.n ⬝ᵥ e.first = 1 := testRow_one A.ht
  have hk : A.z ⬝ᵥ e.first = 1 := testRow_one A.he
  have hall (v : ProfileCol K) : B *ᵥ v = 0 := by
    let u := v - (A.z ⬝ᵥ v) • e.first - ((A.n ⬝ᵥ v) - (A.z ⬝ᵥ v)) • C.Z
    obtain ⟨q,hq⟩ := C.along u (by
      simp only [u,dotProduct_sub,dotProduct_smul,C.zz,hk,smul_eq_mul];ring)
      (by simp only [u,dotProduct_sub,dotProduct_smul,C.nz,ht,smul_eq_mul];ring)
    have hh := congrArg (fun w => B *ᵥ w) hq
    simpa only [u,mulVec_sub,mulVec_smul,hx,hT,hZ,smul_zero,sub_zero] using hh
  ext i j
  have hh := congrFun (hall (Pi.single j 1)) i
  simpa [mulVec] using hh

theorem unique [IsAlgClosed K] {m n : Fin 21} (hm : b.Ray m) (hn : b.Ray n)
    (ht : b.param m = b.param n) (hf : ¬ b.FlatSlope (b.param m)) : m = n := by
  let q := b.u m / b.u n
  let B := d.V m - q • d.V n
  have hv : B *ᵥ C.x = 0 := by
    unfold B
    rw [sub_mulVec,smul_mulVec,sub_eq_zero]
    change C.V m = q • C.V n
    rw [b.ray_v hm,b.ray_v hn,ht,smul_smul,show q * b.u n = b.u m from div_mul_cancel₀ _ hn.2.1]
  have hh : R21.Joint.Dense (fun η => b.Good η ∧ A.L η + A.N η ≠ 0 ∧
      (A.L η + A.N η) • (B *ᵥ C.Z) = (A.N η + b.param m * b.slope η) • (B *ᵥ e.first)) := by
    intro p hp
    obtain ⟨t,hp',⟨h,h0⟩,he⟩ := miss_two b.nzS (B *ᵥ C.Z) (B *ᵥ e.first) p hp
    obtain ⟨a,ha⟩ := b.same_ray hm hn ht h
    exact ⟨t,hp',h,h0,he _ _ a ha⟩
  have hT : B *ᵥ e.first = 0 := by
    by_contra hne
    obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ hne
    apply hf
    refine ⟨r ⬝ᵥ (B *ᵥ C.Z),?_⟩
    intro p hp
    obtain ⟨t,hp',h,_,he⟩ := hh p hp
    have hq := congrArg (fun v => r ⬝ᵥ v) he
    rw [dotProduct_smul,dotProduct_smul,hr,smul_eq_mul,smul_eq_mul,mul_one,mul_comm] at hq
    exact ⟨t,hp',h,hq.symm⟩
  obtain ⟨η,_,h,h0,he⟩ := hh 1 one_ne_zero
  rw [hT,smul_zero] at he
  have hb := recover hv ((smul_eq_zero.mp he).resolve_left h0) hT
  exact (b.point h).o.distinct q (div_ne_zero hm.2.1 hn.2.1) (sub_eq_zero.mp hb) (b.ray_f hn h)

end Axes
end Chart
end Coords
end R21.GD

