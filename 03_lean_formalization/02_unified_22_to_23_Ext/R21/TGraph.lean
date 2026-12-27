import R21.TLow
import MMRank.LowRankConductor
set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

noncomputable abbrev narrow (x η : ProfileCol K) :=
  matricesKilling (P := Fin 3) (coordinateHyperplane x) ⊓
    matricesInto (S := Fin 3) (coordinateHyperplane η)

theorem narrow_dim (x η : ProfileCol K) (hx : x ≠ 0) (hn : η ≠ 0) :
    finrank K (narrow x η) ≤ 2 := by
  have h := finrank_matricesKilling_inf_matricesInto_le (coordinateHyperplane x)
    (coordinateHyperplane η)
  have h1 := finrank_coordinateHyperplane_add_one x hx
  have h2 := finrank_coordinateHyperplane_add_one η hn
  rw [Fintype.card_fin] at h1 h2 h
  rw [show finrank K (coordinateHyperplane x) = 2 from Nat.add_right_cancel h1,
      show finrank K (coordinateHyperplane η) = 2 from Nat.add_right_cancel h2] at h
  exact h

theorem narrow_mem (x η : ProfileCol K) (A : Mat K) (hη : A *ᵥ η = 0)
    (h : ∀ t, A *ᵥ t ∈ Submodule.span K {x}) : A ∈ narrow x η := by
  constructor
  · apply (mem_matricesKilling _ _).mpr
    intro p hp
    change p ᵥ* A = 0
    ext i
    have hh := h (Pi.single i 1)
    rw [mulVec_single_one] at hh
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hh
    change p ⬝ᵥ A.col i = 0
    rw [← hk,dotProduct_smul,dotProduct_comm,show x ⬝ᵥ p = 0 from hp,smul_zero]
  · apply (mem_matricesInto _ _).mpr
    rintro _ ⟨p,rfl⟩
    change η ⬝ᵥ (p ᵥ* A) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,hη,dotProduct_zero]

theorem graph_kill {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (X : Words K) (hX : finrank K X ≤ 2)
    (M : Words K)
    (hnz : ∀ a ∈ M, ∀ b ∈ X, a*b = 0 → a = 0 ∨ b = 0)
    (p q : Fin 21 → K) (hp : p ∈ M) (hq : q ∈ M)
    (hp0 : p ≠ 0) (hi : ∀ t : K, q - t • p ≠ 0)
    (B C : V →ₗ[K] (Fin 21 → K))
    (hb : ∀ z, B z ∈ X) (hc : ∀ z, C z ∈ X)
    (hrel : ∀ z, q * B z = p * C z)
    (hin : Function.Injective B) (hV : 2 ≤ finrank K V) : False := by
  have hnt : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V from lt_of_lt_of_le (by decide : 0 < 2) hV)
  obtain ⟨z,hz⟩ := exists_ne (0 : V)
  have hbn : B z ≠ 0 := fun h => hz (hin (h.trans (map_zero _).symm))
  have hne : p * B z ≠ 0 := fun h => hbn ((hnz p hp _ (hb z) h).resolve_left hp0)
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hne
  change p i * B z i ≠ 0 at hi'
  have hpi := left_ne_zero_of_mul hi'
  let t := q i / p i
  let g := C - t • B
  have hz0 (a : V) : g a i = 0 := by
    have he : q i * B a i = p i * C a i := congrFun (hrel a) i
    change C a i - t * B a i = 0
    apply sub_eq_zero.mpr
    unfold t
    rw [div_mul_eq_mul_div,eq_div_iff hpi,mul_comm]
    exact he.symm
  have hin' : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have he : C a = t • B a := sub_eq_zero.mp ha
    have hm : (q - t • p) * B a = 0 := by
      rw [sub_mul,hrel,he,mul_smul_comm,smul_mul_assoc,sub_self]
    have hh := (hnz _ (M.sub_mem hq (M.smul_mem t hp)) _ (hb a) hm).resolve_left (hi t)
    exact hin (hh.trans (map_zero _).symm)
  have hle : g.range ≤ X := by
    rintro _ ⟨a,rfl⟩
    exact X.sub_mem (hc a) (X.smul_mem t (hb a))
  have hdim : finrank K g.range = finrank K X :=
    le_antisymm (Submodule.finrank_mono hle)
      (hX.trans (hV.trans_eq (LinearMap.finrank_range_of_inj hin').symm))
  have hmem := hb z
  rw [← Submodule.eq_of_le_of_finrank_eq hle hdim] at hmem
  obtain ⟨a,ha⟩ := hmem
  exact right_ne_zero_of_mul hi' (by rw [← ha];exact hz0 a)

#print axioms narrow_mem
#print axioms graph_kill
end R21.Joint
