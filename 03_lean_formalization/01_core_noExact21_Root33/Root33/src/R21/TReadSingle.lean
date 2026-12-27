import R21.TCompare
import R21.TEraseSquare
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem read_unique (hn : η ≠ 0) (w : firstD d η)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0)
    (l v : ProfileCol K) (j : Fin 21)
    (hcmp : ∀ i, w.val i * (l ⬝ᵥ (d.U i *ᵥ v)) = if i = j then 1 else 0) :
    let G := {i | w.val i ≠ 0 ∧ i ≠ j}
    l ⬝ᵥ (d.U j *ᵥ v) ≠ 0 ∧
      (∀ i ∈ G, l ⬝ᵥ (d.U i *ᵥ v) = 0) ∧
      (∀ r : ProfileCol K, (∀ i ∈ G, r ⬝ᵥ (d.U i *ᵥ v) = 0) → ∃ z : K, r = z • l) := by
  intro G
  have hj : l ⬝ᵥ (d.U j *ᵥ v) ≠ 0 := by
    have hh := hcmp j
    rw [if_pos rfl] at hh
    exact right_ne_zero_of_mul (hh.symm ▸ one_ne_zero : w.val j * (l ⬝ᵥ (d.U j *ᵥ v)) ≠ 0)
  have hv : v ≠ 0 := fun h0 => hj (by rw [h0,mulVec_zero,dotProduct_zero])
  have hg (i) (hi : i ∈ G) : l ⬝ᵥ (d.U i *ᵥ v) = 0 := by
    have hh := hcmp i
    rw [if_neg hi.2] at hh
    exact (mul_eq_zero.mp hh).resolve_left hi.1
  refine ⟨hj,hg,?_⟩
  intro r hr
  let z := (r ⬝ᵥ (d.U j *ᵥ v)) / (l ⬝ᵥ (d.U j *ᵥ v))
  refine ⟨z,sub_eq_zero.mp ?_⟩
  apply free_all_columns d η hn w hfree v hv
  intro i hi
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  by_cases hij : i = j
  · subst i;unfold z;rw [div_mul_cancel₀ _ hj,sub_self]
  rw [hr i ⟨hi,hij⟩,hg i ⟨hi,hij⟩,mul_zero,sub_zero]

theorem read_single (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y) (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) {k j : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (hj : j ∈ e.support) (hne : j ≠ k) (hz : a ⬝ᵥ (d.U j *ᵥ η) = 0)
    (w : firstD d η) (hw : w.val k = 0)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (v : ProfileCol K) (hv : d.V j = vecMulVec v ((d.U j *ᵥ η) ᵥ* (↑(J⁻¹) : Mat K))) :
    ∃ l, sliceMap d η w l = square J (d.U j *ᵥ η) ∧ c.last ᵥ* sliceMap d η w l = 0 ∧
      ∀ i, w.val i * (l ⬝ᵥ (d.U i *ᵥ v)) = if i = j then 1 else 0 := by
  obtain ⟨hs,l,hl⟩ := erase_square hn core hf ht J a y ha hy h b c e hk he hj hne hz w hw hfree
  refine ⟨l,hl,?_,compare_read hn hli w l v _ j hv hl⟩
  rw [hl,square,vecMul_vecMulVec,hs,zero_smul]

#print axioms read_unique
#print axioms read_single
end R21.Pole
