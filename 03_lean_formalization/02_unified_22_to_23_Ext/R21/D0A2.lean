import R21.D0Thin
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.SingleChart
variable {K J : Type*} [Field K] [Fintype J] (C : SingleChart K J)

theorem dim_plane (x : J → K) (hx : x ∈ C.X) (hn : x ∉ C.Y) :
    K ∙ x ⊔ C.Y = C.X ⊔ C.Y := by
  apply le_antisymm
  · exact sup_le_sup ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) le_rfl
  refine sup_le ?_ le_sup_right
  intro z hz
  have h : x ∉ K ∙ (1 : J → K) :=
    fun hh => hn ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hY hh)
  obtain ⟨a,b,rfl⟩ := axis_decompose C.hX C.rX hx h hz
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
    _,C.Y.smul_mem b C.hY,rfl⟩

theorem dim_plane' (y : J → K) (hy : y ∈ C.Y) (hn : y ∉ C.X) :
    K ∙ y ⊔ C.X = C.X ⊔ C.Y := by
  rw [sup_comm C.X]
  apply le_antisymm
  · exact sup_le_sup ((Submodule.span_singleton_le_iff_mem _ _).mpr hy) le_rfl
  refine sup_le ?_ le_sup_right
  intro z hz
  have h : y ∉ K ∙ (1 : J → K) :=
    fun hh => hn ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hX hh)
  obtain ⟨a,b,rfl⟩ := axis_decompose C.hY C.rY hy h hz
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
    _,C.X.smul_mem b C.hX,rfl⟩

theorem tail_basis (hYP : C.Y ≤ C.P)
    (x : J → K) (hx : x ∈ C.X) (hn : x ∉ C.Y) (t : J → K)
    (ht : t ∈ C.P) (ht' : t ∉ C.X ⊔ C.Y) :
    C.P = K ∙ t ⊔ (K ∙ x ⊔ C.Y) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [C.dim_plane x hx hn, sup_le_iff, sup_le_iff, Submodule.span_singleton_le_iff_mem]
    exact ⟨ht,C.hXP,hYP⟩
  · rw [← C.dim_plane x hx hn] at ht'
    rw [line_sum _ ht', line_sum _ hn, C.rY, C.rP]

theorem nonshared_tail (hYP : C.Y ≤ C.P) (x : J → K) (hx : x ∈ C.X)
    (hx' : x ∉ C.Y) (hxQ : x ∉ C.Q) :
    ∃ t ∈ C.P, t ∈ C.Q ∧ t ∉ C.X ⊔ C.Y ∧ K ∙ t ⊔ C.Y = C.P ⊓ C.Q := by
  classical
  have hn : ¬ C.P ⊓ C.Q ≤ C.Y := by
    intro h
    have hh := Submodule.finrank_mono h
    rw [C.inter, C.rY] at hh
    omega
  obtain ⟨t,ht,htY⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  refine ⟨t,ht.1,ht.2,?_,?_⟩
  · rw [← C.dim_plane x hx hx']
    intro h
    obtain ⟨a,u,hu,he⟩ := expand_one h
    by_cases ha : a = 0
    · rw [ha,zero_smul,zero_add] at he
      exact htY (he.symm ▸ hu)
    have hh := C.Q.sub_mem ht.2 (C.hYQ hu)
    rw [he,add_sub_cancel_right] at hh
    exact hxQ ((C.Q.smul_mem_iff ha).mp hh)
  · apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ht) (le_inf hYP C.hYQ)
    · rw [line_sum _ htY,C.rY,C.inter]

theorem not201 (hYP : C.Y ≤ C.P) (x y : J → K) (hx : x ∈ C.X)
    (hx' : x ∉ C.Y) (hy : y ∈ C.Y) (hy' : y ∉ C.X) (hxQ : x ∉ C.Q) : False := by
  classical
  obtain ⟨t,ht,htQ,ht',hW⟩ := C.nonshared_tail hYP x hx hx' hxQ
  have hn : y ∉ K ∙ (1 : J → K) :=
    fun h => hy' ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hX h)
  have hR : C.R = K ∙ x ⊔ C.Q := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.pR (C.hXP hx))) C.qR
    · rw [line_sum _ hxQ,C.rQ,C.rR]
  have hX (b) (hb : b ∈ C.Q) : x*b ∈ C.R := C.left (Submodule.mul_mem_mul hx hb)
  have hex (b) (hb : b ∈ C.Q) : ∃ a : K, ∃ w ∈ C.Q, x*b = a • x + w :=
    expand_one (hR ▸ hX b hb)
  obtain ⟨r,u,hu,he⟩ := hex y (C.hYQ hy)
  obtain ⟨k,v,hv,hf⟩ := hex t htQ
  have hsat := C.two_rows hYP y t hy hy' ht (by rw [C.dim_plane' y hy hy']; exact ht')
  have haux : y*(-v) + t*u ∈ C.R := by
    have heq : y*(-v) + t*u = k • (x*y) - r • (x*t) := by
      rw [show v = x*t - k • x from by rw [hf,add_sub_cancel_left],
        show u = x*y - r • x from by rw [he,add_sub_cancel_left]]
      ext i
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    exact C.R.sub_mem (C.R.smul_mem _ (hX _ (C.hYQ hy))) (C.R.smul_mem _ (hX _ htQ))
  have hvm := (hsat _ _ (C.Q.neg_mem hv) hu haux).1
  have hv' : v ∈ K ∙ t ⊔ C.Y := by
    rw [hW]
    exact ⟨(C.P.neg_mem_iff.mp hvm),hv⟩
  obtain ⟨ρ,q,hq,hvq⟩ := expand_one hv'
  obtain ⟨γ,δ,hq'⟩ := axis_decompose C.hY C.rY hy hn hq
  rw [hvq, hq'] at hf
  have key (b) (hb : b ∈ C.Q) : γ • b ∈ C.P ∧
      x*b - ρ • b ∈ K ∙ x ⊔ C.Y := by
    obtain ⟨l,w,hw,hbw⟩ := hex b hb
    have heq : y*(γ • b) + t*(ρ • b - w) = l • (x*t) - k • (x*b) - δ • b := by
      rw [show w = x*b - l • x from by rw [hbw,add_sub_cancel_left]]
      have hmul : (x*t)*b = (k • x + (ρ • t + (γ • y + δ • (1 : J → K))))*b := by rw [hf]
      have he' : y*(γ • b) + t*(ρ • b - (x*b - l • x)) =
          l • (x*t) - k • (x*b) - δ • b + ((k • x + (ρ • t + (γ • y + δ • (1 : J → K))))*b - (x*t)*b) := by
        ext i
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [he', hmul, sub_self, add_zero]
    have hmem : y*(γ • b) + t*(ρ • b - w) ∈ C.R := by
      rw [heq]
      exact C.R.sub_mem (C.R.sub_mem (C.R.smul_mem _ (hX _ htQ))
        (C.R.smul_mem _ (hX _ hb))) (C.R.smul_mem _ (C.qR hb))
    obtain ⟨hA,hB⟩ := hsat _ _ (C.Q.smul_mem _ hb) (C.Q.sub_mem (C.Q.smul_mem _ hb) hw) hmem
    refine ⟨hA, ?_⟩
    rw [hbw,add_sub_assoc]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨l,rfl⟩,
      _,by simpa using C.Y.neg_mem hB,rfl⟩
  have hγ : γ = 0 := by
    by_contra h
    have hle : C.Q ≤ C.P := fun b hb => (C.P.smul_mem_iff h).mp (key b hb).1
    have hlt := Submodule.finrank_mono hle
    rw [C.rQ,C.rP] at hlt
    omega
  let z := x - ρ • (1 : J → K)
  have hz : z ∈ C.X := C.X.sub_mem hx (C.X.smul_mem _ C.hX)
  have hz' : z ∉ C.Y := by
    intro h
    exact hx' (by simpa [z] using C.Y.add_mem h (C.Y.smul_mem ρ C.hY))
  apply C.thin z t y hz hz' hy hn (C.tail_basis hYP z hz hz' t ht ht')
  · unfold z
    rw [sub_mul,smul_mul_assoc,one_mul,hf,hγ,zero_smul,zero_add,add_sub_assoc,
      add_sub_cancel_left]
    exact C.X.add_mem (C.X.smul_mem _ hx) (C.X.smul_mem _ C.hX)
  · intro b hb
    rw [C.dim_plane z hz hz', ← C.dim_plane x hx hx']
    unfold z
    rw [sub_mul, smul_mul_assoc, one_mul]
    exact (key b hb).2

end Kernel21.D0.SingleChart