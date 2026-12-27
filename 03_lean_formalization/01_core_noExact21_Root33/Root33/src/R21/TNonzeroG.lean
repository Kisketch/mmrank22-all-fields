import R21.TRaisedSolo
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem full_read (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (J : (Mat K)ˣ) (a y h f : ProfileCol K)
    (hy : y ⬝ᵥ a ≠ 0) (A B : Module.End K (PlaneV y))
    (ho : ∀ v, R21.Joint.OneRead d η J a h f v.val (A v).val (B v).val)
    (i : Fin 21) (hv : f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)) ≠ 0) :
    a ⬝ᵥ (d.U i *ᵥ η) ≠ 0 := by
  intro hz
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨l,hl⟩ := d.exists_normalizing_row η hn h1
  let z := l - ((y ⬝ᵥ l)/(y ⬝ᵥ a)) • a
  have h0 : y ⬝ᵥ z = 0 := by
    unfold z
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hy,sub_self]
  let v : PlaneV y := ⟨z,h0⟩
  have hh := ho v i
  have he : v.val ⬝ᵥ (d.U i *ᵥ η) = 1 := by
    change z ⬝ᵥ _ = 1
    unfold z
    rw [sub_dotProduct,smul_dotProduct,hz,smul_zero,sub_zero,hl i]
  rw [hz,zero_mul,zero_add,he,one_mul] at hh
  exact hv hh

theorem nonzero_g (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (J : (Mat K)ˣ) (a y h f : ProfileCol K)
    (ζ : Fin 21 → K) (hp : PairEq d η J a y h f ζ)
    (hy : y ⬝ᵥ a ≠ 0) (A B : Module.End K (PlaneV y))
    (ho : ∀ v, R21.Joint.OneRead d η J a h f v.val (A v).val (B v).val)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (h0 : h ⬝ᵥ c.first ≠ 0) (hv0 : y ⬝ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first) ≠ 0)
    {i k : Fin 21} (hi : i ∈ c.support) (hk : k ∈ c.support)
    (he : k ∈ e.support) (hne : i ≠ k)
    (hxi : d.V i *ᵥ (J.val *ᵥ a) ≠ 0) :
    (h + (y ⬝ᵥ a) • f) ⬝ᵥ c.first ≠ 0 := by
  intro hg
  have hf0 : f ⬝ᵥ c.first ≠ 0 := by
    intro h'
    rw [add_dotProduct,smul_dotProduct,h',smul_zero,add_zero] at hg
    exact h0 hg
  obtain ⟨n,hn'⟩ := c.U_mem hi
  change vecMulVec c.first n = d.V i at hn'
  have hfv : f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)) ≠ 0 := by
    rw [← hn',vecMulVec_mulVec,op_smul_eq_smul] at hxi ⊢
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero (fun h => hxi (by rw [h,zero_smul])) hf0
  have hai := full_read hn core hf J a y h f hy A B ho i hfv
  have hζ : ζ i = 0 := by
    have hh : (h + (y ⬝ᵥ a) • f) ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)) = 0 := by
      rw [← hn',vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hg,smul_zero]
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,hp.2.2.2 i a] at hh
    exact (mul_eq_zero.mp hh).resolve_left hai
  have hh := hp.2.2.2 i ((↑(J⁻¹) : Mat K) *ᵥ e.first)
  rw [show J.val *ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first) = e.first by
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec],anchor_kills c e hk he hi hne,
    dotProduct_zero,zero_add,hζ,mul_zero] at hh
  exact mul_ne_zero hv0 hfv hh

#print axioms full_read
#print axioms nonzero_g
end R21.Pole
