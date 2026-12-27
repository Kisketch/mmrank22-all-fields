import R21.BandCost
set_option autoImplicit false
set_option maxHeartbeats 500000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

noncomputable abbrev envelope (d : Alg21 K) (η : ProfileCol K) :=
  conductorPhysicalSpace d.toCoefficients.gamma (d.toCoefficients.alphaOn (coordinateHyperplane η))

theorem cost17 (alg : Alg21 K) (η : ProfileCol K) (hη : η ≠ 0)
    (he : (profile alg η).2.1 = 4) :
    ∃ L : Submodule K (sand alg η), 17 ≤ finrank K L ∧
      ∀ Q ∈ L, ∀ T ∈ traceComplement (envelope alg η), Q.val T ∈ Submodule.span K {η} := by
  classical
  let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
  let H : Submodule K (ProfileCol K) := Submodule.span K {η}
  let constrain := w72Constrain E η
  let W := alg.toCoefficients.physicalContractionSpan η Set.univ
  let W' : Submodule K (Mat K →ₗ[K] ProfileCol K) := W ⊓ constrain.ker
  have hline (C : Mat K) : separableMap matrixTracePairing η C ∈ W' := by
    refine ⟨alg.trace_separable_mem_physicalContractionSpan η C, ?_⟩
    apply LinearMap.mem_ker.mpr
    ext x
    change H.mkQ (separableMap matrixTracePairing η C x.val) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton.mpr ⟨trace (x.val * C), rfl⟩
  have hs (C : Mat K) (hC : C ∈ E) (v : ProfileCol K) :
      separableMap matrixTracePairing v C ∈ W' := by
    refine ⟨alg.conductorPhysicalSpace_separable_mem η hη Set.univ
      (by intros; trivial) C hC v, ?_⟩
    apply LinearMap.mem_ker.mpr
    ext x
    change H.mkQ (separableMap matrixTracePairing v C x.val) = 0
    have hzero := (mem_traceComplement E x.val).mp x.property C hC
    have hz : separableMap matrixTracePairing v C x.val = 0 := by
      funext q
      rw [separableMap_apply, matrixTracePairing_apply, hzero, zero_mul]
      rfl
    rw [hz, map_zero]
  have hLower : 9 + 2 * finrank K E ≤ finrank K W' := by
    have hb := finrank_le_of_separable_maps_and_line
      (K := K) (U := Mat K) (V := Mat K) (Q := Fin 3) matrixTracePairing
      matrixTracePairing_injective E W' η hη hline hs
    simpa only [Module.finrank_matrix, finrank_self, Fintype.card_fin, Nat.mul_one] using hb
  have hK : ((constrain.domRestrict W).ker.map W.subtype) = W' := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨w.property, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hw)⟩
    · intro hx
      exact Submodule.mem_map.mpr ⟨⟨x, hx.1⟩,
        LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx.2), rfl⟩
  have hKdim : finrank K (constrain.domRestrict W).ker = finrank K W' := by
    rw [← Submodule.finrank_map_subtype_eq W, hK]
  have hE : finrank K E = 4 :=
    (finrank_conductorPhysicalSpace _ alg.gamma_injective _).trans he
  rw [hE] at hLower
  refine ⟨(constrain.domRestrict W).ker,by rw [hKdim];exact hLower,?_⟩
  intro Q hQ T hT
  have hh : constrain Q.val = 0 := LinearMap.mem_ker.mp hQ
  have hz := DFunLike.congr_fun hh (⟨T,hT⟩ : traceComplement E)
  change H.mkQ (Q.val T) = 0 at hz
  rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz

private theorem tight_cost {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P L : Submodule K V) (hle : P ≤ L) (hp : 17 ≤ finrank K P)
    (hc : 4 + finrank K L ≤ finrank K V) (hu : finrank K V ≤ 21) :
    finrank K V = 21 ∧ P = L := by
  have hm := Submodule.finrank_mono hle
  have he : finrank K P = finrank K L := by omega
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_eq hle he⟩

private theorem join_band {B Z : Type*} [AddCommGroup B] [Module K B] [AddCommGroup Z] [Module K Z]
    (W : Submodule K (B →ₗ[K] Z)) [FiniteDimensional K W]
    (X : Submodule K B) (H : Submodule K Z)
    (u v : B) (hu : u ∈ X) (hv : v ∈ X)
    (hW : finrank K W ≤ 21)
    (hp : ∃ P : Submodule K W, 17 ≤ finrank K P ∧ ∀ Q ∈ P, ∀ T ∈ X, Q.val T ∈ H)
    (hc : ∀ L : Submodule K W, (∀ Q ∈ L, Q.val u ∈ H ∧ Q.val v ∈ H) →
      4 + finrank K L ≤ finrank K W) :
    finrank K W = 21 ∧ ∀ Q ∈ W, Q u ∈ H → Q v ∈ H → ∀ T ∈ X, Q T ∈ H := by
  obtain ⟨P,h17,hm⟩ := hp
  let L : Submodule K W := {
    carrier := {Q | Q.val u ∈ H ∧ Q.val v ∈ H}
    add_mem' := fun h1 h2 => ⟨H.add_mem h1.1 h2.1,H.add_mem h1.2 h2.2⟩
    zero_mem' := ⟨H.zero_mem,H.zero_mem⟩
    smul_mem' := fun r _ h => ⟨H.smul_mem r h.1,H.smul_mem r h.2⟩ }
  have hl : P ≤ L := fun z hz => ⟨hm z hz u hu,hm z hz v hv⟩
  obtain ⟨hw,heq⟩ := tight_cost P L hl h17 (hc L (fun _ h => h)) hW
  refine ⟨hw,?_⟩
  intro Q hQ h1 h2 T hT
  have hin : (⟨Q,hQ⟩ : W) ∈ L := ⟨h1,h2⟩
  rw [← heq] at hin
  exact hm ⟨Q,hQ⟩ hin T hT

theorem upper21 (d : Alg21 K) (η : ProfileCol K) :
    finrank K (sand d η) ≤ 21 := by
  have h : (Set.univ : Set (Fin 21)).ncard ≤ 21 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card,Fintype.card_fin]
  exact (d.toCoefficients.finrank_physicalContractionSpan_le η Set.univ).trans h

theorem tight_band (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (he : (profile d η).2.1 = 4)
    (a x y : ProfileCol K) (ha : a ≠ 0) (hxy : LinearIndependent K ![x,y])
    (hx : vecMulVec x a ∈ traceComplement (envelope d η))
    (hy : vecMulVec y a ∈ traceComplement (envelope d η)) :
    finrank K (sand d η) = 21 ∧
    ∀ Q ∈ sand d η, Q (vecMulVec x a) ∈ Submodule.span K {η} →
      Q (vecMulVec y a) ∈ Submodule.span K {η} →
      ∀ T ∈ traceComplement (envelope d η), Q T ∈ Submodule.span K {η} := by
  have hu := upper21 d η
  exact join_band (sand d η) (traceComplement (envelope d η)) (Submodule.span K {η})
    (vecMulVec x a) (vecMulVec y a) hx hy hu (cost17 d η hn he)
    (band_cost d η hn core hf a x y ha hxy)

#print axioms cost17
#print axioms tight_band
end R21.Pure
