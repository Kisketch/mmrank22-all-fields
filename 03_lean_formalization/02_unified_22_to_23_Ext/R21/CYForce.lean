import R21.CYRowPair

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.CY
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

theorem scalar_pair (X y a u v : ProfileCol K) (H F z w : K)
    (ha : a ⬝ᵥ X ≠ 0) (hi : LinearIndependent K ![u,v])
    (h1 : ∀ t : ProfileCol K, H*(u ⬝ᵥ t) + (y ⬝ᵥ t)*(F*(u ⬝ᵥ a)) = (t ⬝ᵥ X)*z)
    (h2 : ∀ t : ProfileCol K, H*(v ⬝ᵥ t) + (y ⬝ᵥ t)*(F*(v ⬝ᵥ a)) = (t ⬝ᵥ X)*w) :
    H = 0 := by
  by_contra hn
  have h0 : (v ⬝ᵥ a)*z = (u ⬝ᵥ a)*w := by
    apply mul_left_cancel₀ ha
    linear_combination (u ⬝ᵥ a)*h2 a - (v ⬝ᵥ a)*h1 a
  have he : (v ⬝ᵥ a) • u + (-(u ⬝ᵥ a)) • v = 0 := by
    funext k
    let t : ProfileCol K := Pi.single k 1
    have ht : (v ⬝ᵥ a)*(u ⬝ᵥ t) - (u ⬝ᵥ a)*(v ⬝ᵥ t) = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination (v ⬝ᵥ a)*h1 t - (u ⬝ᵥ a)*h2 t + (t ⬝ᵥ X)*h0
    simpa only [t,dotProduct_single_one,sub_eq_add_neg,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,
      smul_eq_mul,neg_mul] using ht
  have hv := (LinearIndependent.pair_iff.mp hi _ _ he).1
  have hh := h2 a
  rw [hv,mul_zero,mul_zero,mul_zero,add_zero] at hh
  have hw := (mul_eq_zero.mp hh.symm).resolve_left ha
  apply hi.ne_zero 1
  change v = 0
  funext k
  have h := h2 (Pi.single k 1)
  rw [hv,hw,mul_zero,mul_zero,add_zero,mul_zero,dotProduct_single_one] at h
  exact (mul_eq_zero.mp h).resolve_left hn

theorem force_axis (X y a u v : ProfileCol K) (H F z w : K)
    (ha : a ⬝ᵥ X ≠ 0) (hi : LinearIndependent K ![u,v]) (hf : H = 0 → F ≠ 0)
    (h1 : ∀ t : ProfileCol K, H*(u ⬝ᵥ t) + (y ⬝ᵥ t)*(F*(u ⬝ᵥ a)) = (t ⬝ᵥ X)*z)
    (h2 : ∀ t : ProfileCol K, H*(v ⬝ᵥ t) + (y ⬝ᵥ t)*(F*(v ⬝ᵥ a)) = (t ⬝ᵥ X)*w)
    (hya : y ⬝ᵥ a ≠ 0) (b : ProfileCol K) (hb : b ≠ 0) (hyb : y ⬝ᵥ b = 0)
    (hB : H = 0 → u ⬝ᵥ a = 0 → v ⬝ᵥ a = 0 → u ⬝ᵥ b = 0 ∧ v ⬝ᵥ b = 0) :
    X ∈ K ∙ y := by
  have hh := scalar_pair X y a u v H F z w ha hi h1 h2
  have hf' := hf hh
  by_contra hn
  have kill (q : ProfileCol K) (s : K)
      (hs : ∀ t : ProfileCol K, H*(q ⬝ᵥ t) + (y ⬝ᵥ t)*(F*(q ⬝ᵥ a)) = (t ⬝ᵥ X)*s) :
      q ⬝ᵥ a = 0 := by
    by_contra h0
    have h' := hs a
    rw [hh,zero_mul,zero_add] at h'
    have hnz := right_ne_zero_of_mul (h' ▸ mul_ne_zero hya (mul_ne_zero hf' h0) : (a ⬝ᵥ X)*s ≠ 0)
    apply hn
    apply Submodule.mem_span_singleton.mpr
    refine ⟨F*(q ⬝ᵥ a)/s,?_⟩
    funext i
    have ht := hs (Pi.single i 1)
    rw [hh,zero_mul,zero_add,dotProduct_single_one,single_dotProduct,one_mul] at ht
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hnz,mul_comm]
    exact ht
  have hu := kill _ _ h1
  have hv := kill _ _ h2
  obtain ⟨h3,h4⟩ := hB hh hu hv
  have ha0 : a ≠ 0 := fun e => hya (by rw [e,dotProduct_zero])
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line a u v b ha0 (by rwa [dotProduct_comm])
    (by rwa [dotProduct_comm]) hi (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
  rw [hr,dotProduct_smul,smul_eq_mul] at hyb
  exact hb (by rw [hr,(mul_eq_zero.mp hyb).resolve_right hya,zero_smul])
end R21.CY

