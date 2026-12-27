import R21.TPoleHit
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

theorem one_detects {E : Form K} (hD : S.IsPole D) (hE : S.IsPole E)
    (hd : D (d.V b.r *ᵥ b.x) ≠ 0) (he : E (d.V b.r *ᵥ b.x) ≠ 0) : D = E := by
  obtain ⟨m,hm0,hm⟩ := b.hu
  obtain ⟨v,hv⟩ : ∃ v, LinearIndependent K ![b.Y *ᵥ v,m] := by
    by_contra! hn
    have hl : b.Y.mulVecLin.range ≤ Submodule.span K {m} := by
      rintro _ ⟨v,rfl⟩
      by_contra hnot
      apply hn v
      rw [linearIndependent_fin2]
      exact ⟨hm0,fun z hz => hnot (Submodule.mem_span_singleton.mpr ⟨z,hz⟩)⟩
    have hh := Submodule.finrank_mono hl
    rw [Matrix.finrank_range_mulVecLin,b.hY,finrank_span_singleton hm0] at hh
    omega
  obtain ⟨w,_,hw,hwm,_⟩ := two_independent_dual_rows _ _ hv
  have h1 := S.rank_one_detects hD hd m hm w hwm
  have h2 := S.rank_one_detects hE he m hm w hwm
  have hp : readForm b.Y w b.p ≠ 0 := by
    intro hz
    have hh := h1 v
    rw [hz,zero_mul] at hh
    exact one_ne_zero (hw.symm.trans hh)
  exact LinearMap.ext fun t => mul_left_cancel₀ hp ((h1 t).symm.trans (h2 t))

theorem form_vector (D : Form K) : ∃ u : ProfileCol K, ∀ v, D v = u ⬝ᵥ v := by
  refine ⟨fun i => D (Pi.single i 1),?_⟩
  intro v
  have hv : ∑ i, v i • (Pi.single i 1 : ProfileCol K) = v := by
    ext j;simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul,dotProduct,mul_comm] using congrArg D hv.symm

theorem shared_kernel {E : Form K} (p v : ProfileCol K) (hd : D p = 1) (he : E p = 1)
    (hne : D ≠ E) (hv : v ≠ 0) (hdv : D v = 0) (hev : E v = 0)
    (u : ProfileCol K) (hu : D u = 0) (hu' : E u = 0) :
    ∃ r : K, u = r • v := by
  obtain ⟨s,hs⟩ := form_vector D
  obtain ⟨t,ht⟩ := form_vector E
  have hli : LinearIndependent K ![s,t] := by
    rw [linearIndependent_fin2]
    refine ⟨?_,?_⟩
    · intro h0
      change t = 0 at h0
      rw [ht,h0,zero_dotProduct] at he
      exact zero_ne_one he
    intro r hr
    change r • t = s at hr
    rw [hs,← hr,smul_dotProduct,← ht,he,smul_eq_mul,mul_one] at hd
    rw [hd,one_smul] at hr
    exact hne (LinearMap.ext fun z => by rw [hs,ht,hr])
  exact two_q_annihilators_detect_line v s t u hv (by rw [dotProduct_comm,← hs,hdv])
    (by rw [dotProduct_comm,← ht,hev]) hli (by rw [dotProduct_comm,← hs,hu])
    (by rw [dotProduct_comm,← ht,hu'])

#print axioms one_detects
#print axioms shared_kernel
end Samples
end R21.Pole
