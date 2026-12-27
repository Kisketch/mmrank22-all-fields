import R21.TFixedOpen
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem read_off_axis (c : PhysicalAtom d.rotate) (J : (Mat K)ˣ) (a y h f : ProfileCol K)
    (ζ : Fin 21 → K) (hp : PairEq d η J a y h f ζ)
    (h0 : h ⬝ᵥ c.first ≠ 0) {j : Fin 21} (hj : j ∈ c.support)
    (hx : d.V j *ᵥ (J.val *ᵥ a) = 0) : a ⬝ᵥ (d.U j *ᵥ η) = 0 := by
  obtain ⟨v,hv⟩ := c.exists_basis
  let t : c.support := ⟨j,hj⟩
  have hV : d.V j = vecMulVec c.first (v t) := hv t
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one _ (v.ne_zero t)
  have hζ : ζ j ≠ 0 := by
    intro hζ
    have hh := hp.2.2.2 j ((↑(J⁻¹) : Mat K) *ᵥ z)
    have he : J.val *ᵥ ((↑(J⁻¹) : Mat K) *ᵥ z) = z := by
      rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
    rw [he,hx,dotProduct_zero,mul_zero,add_zero,hζ,mul_zero,hV,
      vecMulVec_mulVec,op_smul_eq_smul,dotProduct_comm (v t),hz,one_smul] at hh
    exact h0 hh
  have hh := hp.2.2.2 j a
  rw [hx,dotProduct_zero,dotProduct_zero,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right hζ

theorem same_slot (hn : η ≠ 0) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (ha : a ≠ 0) (hy : y ≠ 0) (hs : y ⬝ᵥ a ≠ 0) (haxis : AxisForm d η J a y)
    (hp : PairEq d η J a y h f ζ) (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (hap : a ⬝ᵥ b.first = 0) (h0 : h ⬝ᵥ c.first ≠ 0)
    {i : Fin 21} (hi : i ∈ c.support) (hiy : d.U i *ᵥ η ∈ Submodule.span K {y}) :
    ∀ j ∈ c.support, j ≠ i → a ⬝ᵥ (d.U j *ᵥ η) = 0 := by
  obtain ⟨v,hv,hw⟩ := next_row c i hi
  have hne := (b.inter_nonempty_iff c).mp (adjacent b c)
  obtain ⟨r,hr⟩ := parallel_from_squares J a b.first c.last v ha hap hne
    (fun q hq => by rw [← hw];exact kill_block hn ht J a y ha hy hs haxis i hiy q hq)
  have hr0 : r ≠ 0 := by intro hz;rw [hz,zero_smul] at hr;exact hv hr
  rw [hr] at hw
  intro j hj hji
  apply read_off_axis c J a y h f ζ hp h0 hj
  by_contra hh
  exact hji (unique_read d c _ i hi r hr0 hw j hj hh)

theorem row_intersection (s a l p m U V : ProfileCol K)
    (ha : a ≠ 0) (hp : s ⬝ᵥ p ≠ 0) (hap : a ⬝ᵥ p = 0)
    (hsm : s ⬝ᵥ m = 0) (ham : a ⬝ᵥ m = 0) (hlm : l ⬝ᵥ m ≠ 0)
    (hu : l ⬝ᵥ U = 0) (hv : l ⬝ᵥ V = 0) (hsv : s ⬝ᵥ V ≠ 0)
    (hr : (s ⬝ᵥ U) * (a ⬝ᵥ V) = (a ⬝ᵥ U) * (s ⬝ᵥ V)) :
    U ∈ Submodule.span K {V} := by
  have hli : LinearIndependent K ![s,a] := by
    rw [linearIndependent_fin2]
    refine ⟨ha,?_⟩
    intro c hc
    change c • a = s at hc
    exact hp (by rw [← hc,smul_dotProduct,hap,smul_zero])
  let r := (s ⬝ᵥ U) / (s ⬝ᵥ V)
  have h0 : m ≠ 0 := fun he => hlm (by rw [he,dotProduct_zero])
  obtain ⟨q,hq⟩ := two_q_annihilators_detect_line m s a (U - r • V) h0
    (by rw [dotProduct_comm,hsm]) (by rw [dotProduct_comm,ham]) hli
    (by rw [dotProduct_comm,dotProduct_sub,dotProduct_smul,smul_eq_mul,
          show r * (s ⬝ᵥ V) = _ from div_mul_cancel₀ _ hsv,sub_self])
    (by rw [dotProduct_comm,dotProduct_sub,dotProduct_smul,smul_eq_mul]
        unfold r
        field_simp
        <;> linear_combination -hr)
  have hh := congrArg (fun v => l ⬝ᵥ v) hq
  rw [dotProduct_sub,dotProduct_smul,hu,hv,smul_zero,sub_zero,dotProduct_smul,smul_eq_mul] at hh
  rw [(mul_eq_zero.mp hh.symm).resolve_right hlm,zero_smul] at hq
  exact Submodule.mem_span_singleton.mpr ⟨r,(sub_eq_zero.mp hq).symm⟩

#print axioms read_off_axis
#print axioms same_slot
#print axioms row_intersection
end R21.Pole
