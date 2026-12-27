import R21.NativeBounds
import R21.TriangleRewrite
import R21.MakeChart

set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem plane_bound {K : Type*} [Field K] : Stage.PlaneBound K :=
  fun U V W h x hx => all_plane_seven U V W h x hx

theorem outside_exact {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x : Vec K) (hx : x ≠ 0) (hj : Jᶜ.card = 7)
    (hoff : ∀ j ∉ J, x ᵥ* U j = 0) :
    ∀ j, j ∈ J ↔ x ᵥ* U j ≠ 0 := by
  let A := Finset.univ.filter fun i => x ᵥ* U i ≠ 0
  have hle : A ⊆ J := by
    intro i hi
    by_contra he
    exact (Finset.mem_filter.mp hi).2 (hoff i he)
  have hA : 14 ≤ A.card := all_plane_seven U V W h x hx
  rw [Finset.card_compl,Fintype.card_fin] at hj
  have heq := Finset.eq_of_subset_of_card_le hle (by omega)
  intro j; rw [← heq]; simp [A]

def TwoPackets {K : Type*} [Field K] (U V W : Terms K) (J : Finset (Fin 21))
    (e s : Fin 2 → Vec K) : Prop :=
  ∃ (u v : Fin 2 → Basis (Fin 3) K (Vec K))
    (R : Fin 2 → Fin 3 → Mat K) (T : Mat K),
    (∀ j k t, u j k ⬝ᵥ v j t = if k = t then 1 else 0) ∧
    ((∃ f g : Fin 2 → Vec K, (∀ j, f j ≠ 0) ∧ (∀ j, g j ≠ 0) ∧
      Rewrite U V W J (paired e (fun j k => u j k) (Stage.extra e f))
        (fun i => (paired s (fun j k => v j k) (Stage.extra s g) i)ᵀ) (tests R T)) ∨
     (∃ (f r : Vec K) (b : Fin 3 → K),
      Rewrite U V W J (paired e (fun j k => u j k) (vecMulVec (e 0) f))
        (Stage.rightTri s (fun j k => v j k) r b) (tests R T)))

set_option maxHeartbeats 900000 in
theorem two_axis_excluded {K : Type*} [Field K] [Infinite K] (U V W : Terms K)
    (h : Exact21 U V W) (J : Finset (Fin 21)) (hj : Jᶜ.card = 7)
    (x z : Vec K) (hx : x ≠ 0) (hz : z ≠ 0)
    (hu : ∀ j ∉ J, x ᵥ* U j = 0) (hv : ∀ j ∉ J, V j *ᵥ z = 0)
    (e s : Fin 2 → Vec K) (he : LinearIndependent K e) (hs : LinearIndependent K s)
    (hxe : ∀ j, x ⬝ᵥ e j = 0) (hsz : ∀ j, s j ⬝ᵥ z = 0)
    (ht : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (e b) (s b)) = 0)
    (hp : TwoPackets U V W J e s) : False := by
  have hJ := outside_exact U V W h J x hx hj hu
  have hg : ∀ j, j ∈ J ↔ V j *ᵥ z ≠ 0 := by
    intro j
    have hh := outside_exact _ _ _ h.reflect J z hz hj
      (fun k hk => by rw [Matrix.vecMul_transpose]; exact hv k hk) j
    rwa [Matrix.vecMul_transpose] at hh
  obtain ⟨c,hce,hcs,hcx,hcz⟩ := make_chart e s he hs x z hx hz hxe hsz
  obtain ⟨d,hde,hds,hdx,hdz⟩ := make_chart s e hs he z x hz hx
    (fun j => (dotProduct_comm _ _).trans (hsz j))
    (fun j => (dotProduct_comm _ _).trans (hxe j))
  rw [← hce,← hcs] at hp ht
  rw [← hcx] at hJ hx
  rw [← hcz] at hg hz
  rw [← hcs] at hde
  rw [← hce] at hds
  rw [← hcz] at hdx
  rw [← hcx] at hdz
  obtain ⟨u,v,R,T,hd,hpr⟩ := hp
  rcases hpr with ⟨f,g,hf,hg',hw⟩ | ⟨f,r,b,hw⟩
  · exact Stage.mixed_from_geometry plane_bound U V W h J c d hx hz hde hds hdx hdz
      hJ hj ht hg u v R T f g hd hf hg' hw
  · exact Stage.triangular_from_rewrite plane_bound U V W h J c d hx hz hde hds hdx hdz
      hJ hj ht hg u v f r b R T hd hw

#print axioms plane_bound
#print axioms two_axis_excluded
end R21.Outside
