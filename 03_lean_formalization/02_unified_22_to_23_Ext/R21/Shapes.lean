import R21.UnscaledTri
import R21.UnscaledMix
import R21.RecoverBasis
set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem rescale_sum {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (e : Fin 2 → Vec K) (u : Fin 2 → Fin 3 → Vec K)
    (P : Mat K) (Q : SevenIndex → Mat K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (hw : Rewrite U V W J (paired e u P) Q (tests R T))
    (a : Fin 2 → Fin 3 → K) (ha : ∀ j k, a j k ≠ 0) :
    Rewrite U V W J (paired e (fun j k => a j k • u j k) P) Q
      (tests (fun j k => (a j k)⁻¹ • R j k) T) := by
  intro A B C
  rw [hw A B C]
  apply Finset.sum_congr rfl
  intro i _
  rcases i with ⟨j,k⟩ | i
  · change weight (vecMulVec (e j) (u j k)) A * weight (Q (.inl (j,k))) B * weight (R j k) C =
      weight (vecMulVec (e j) (a j k • u j k)) A * weight (Q (.inl (j,k))) B * weight ((a j k)⁻¹ • R j k) C
    have ht : weight ((a j k)⁻¹ • R j k) C = (a j k)⁻¹ * weight (R j k) C := by
      unfold weight
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [ht,weight_pair,weight_pair,smul_dotProduct,smul_eq_mul]
    symm
    calc
      _ = (a j k * (a j k)⁻¹) * ((u j k ⬝ᵥ (A *ᵥ e j)) *
            weight (Q (.inl (j,k))) B * weight (R j k) C) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (ha j k),one_mul]
  · rfl

theorem dualize_packet {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (c : Chart K)
    (u v : Fin 2 → Fin 3 → Vec K)
    (P : Mat K) (Q : SevenIndex → Mat K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (hw : Rewrite U V W J (paired c.e u P) Q (tests R T))
    (h : ∀ j (y : Vec K), y = ∑ k, ((u j k ⬝ᵥ y) *
      weight (R j k) (vecMulVec (c.e j) (c.s j))) • v j k) :
    ∃ (p q : Fin 2 → Basis (Fin 3) K (Vec K)) (R' : Fin 2 → Fin 3 → Mat K),
      (∀ j k t, p j k ⬝ᵥ q j t = if k = t then 1 else 0) ∧
      (fun j k => q j k) = v ∧
      Rewrite U V W J (paired c.e (fun j k => p j k) P) Q (tests R' T) := by
  let a := fun j k => weight (R j k) (vecMulVec (c.e j) (c.s j))
  choose p q hp hq hd ha using fun j => normalize_one (u j) (v j) (a j) (h j)
  refine ⟨p,q,fun j k => (a j k)⁻¹ • R j k,hd,funext fun j => funext (hq j),?_⟩
  have he : (fun j k => p j k) = fun j k => a j k • u j k := funext fun j => funext (hp j)
  rw [he]
  exact rescale_sum U V W J c.e u P Q R T hw a ha

def Shape {K : Type*} [Field K] (U V W : Terms K) (J : Finset (Fin 21))
    (e s : Fin 2 → Vec K) : Prop :=
  ∃ (u v : Fin 2 → Fin 3 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K),
    (∃ f g : Fin 2 → Vec K, (∀ j, f j ≠ 0) ∧ (∀ j, g j ≠ 0) ∧
      Rewrite U V W J (paired e u (Stage.extra e f))
        (fun i => (paired s v (Stage.extra s g) i)ᵀ) (tests R T)) ∨
    (∃ (f r : Vec K) (b : Fin 3 → K),
      Rewrite U V W J (paired e u (vecMulVec (e 0) f))
        (Stage.rightTri s v r b) (tests R T))

theorem shape_to_packets {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (c : Chart K)
    (ht : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0)
    (hh : Shape U V W J c.e c.s) : TwoPackets U V W J c.e c.s := by
  obtain ⟨u,v,R,T,hcases⟩ := hh
  rcases hcases with ⟨f,g,hf,hg,hw⟩ | ⟨f,r,b,hw⟩
  · have he := unscaled_mixed_identity U V W h J c u v R T f g hf hg ht hw
    obtain ⟨p,q,R',hd,hq,hnew⟩ := dualize_packet U V W J c u v _ _ R T hw he
    refine ⟨p,q,R',T,hd,Or.inl ⟨f,g,hf,hg,?_⟩⟩
    rw [hq]; exact hnew
  · have he := unscaled_triangle_axis_identity U V W h J c ht u v f r b R T hw
    obtain ⟨p,q,R',hd,hq,hnew⟩ := dualize_packet U V W J c u v _ _ R T hw he
    refine ⟨p,q,R',T,hd,Or.inr ⟨f,r,b,?_⟩⟩
    rw [hq]; exact hnew

theorem exclude_shape {K : Type*} [Field K] [Infinite K] (U V W : Terms K)
    (h : Exact21 U V W) (J : Finset (Fin 21)) (hj : Jᶜ.card = 7)
    (x z : Vec K) (hx : x ≠ 0) (hz : z ≠ 0)
    (hu : ∀ j ∉ J, x ᵥ* U j = 0) (hv : ∀ j ∉ J, V j *ᵥ z = 0)
    (e s : Fin 2 → Vec K) (he : LinearIndependent K e) (hs : LinearIndependent K s)
    (hxe : ∀ j, x ⬝ᵥ e j = 0) (hsz : ∀ j, s j ⬝ᵥ z = 0)
    (ht : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (e b) (s b)) = 0)
    (hp : Shape U V W J e s) : False := by
  obtain ⟨c,hce,hcs,_,_⟩ := make_chart e s he hs x z hx hz hxe hsz
  apply two_axis_excluded U V W h J hj x z hx hz hu hv e s he hs hxe hsz ht
  rw [← hce, ← hcs] at ht hp ⊢
  exact shape_to_packets U V W h J c ht hp

#print axioms exclude_shape
end R21.Outside
