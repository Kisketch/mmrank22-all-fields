import R21.TYRow
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K}

def shifted (c : PhysicalAtom d.rotate) (u : Fin 21 → Kˣ) :
    PhysicalAtom (d.rescale u).rotate where
  first := c.first
  last := c.last
  first_ne_zero := c.first_ne_zero
  last_ne_zero := c.last_ne_zero
  card_support := by
    have he : {i | (d.rescale u).rotate.toCoefficients.gamma c.test i ≠ 0} = c.support := by
      ext i
      change trace (((↑((u i)⁻¹) : K) • d.U i) * c.test) ≠ 0 ↔ trace (d.U i * c.test) ≠ 0
      simp [Matrix.smul_mul,trace_smul,Units.ne_zero]
    change {i | (d.rescale u).rotate.toCoefficients.gamma c.test i ≠ 0}.ncard = _
    rw [he]; exact c.card_support

theorem shifted_support (c : PhysicalAtom d.rotate) (u : Fin 21 → Kˣ) :
    (shifted c u).support = c.support := by
  ext i
  change trace (((↑((u i)⁻¹) : K) • d.U i) * c.test) ≠ 0 ↔ trace (d.U i * c.test) ≠ 0
  simp [Matrix.smul_mul,trace_smul,Units.ne_zero]

theorem single_original (η : ProfileCol K) (hn : η ≠ 0)
    (hg : W72Generic d η) (u : Fin 21 → Kˣ)
    (ht : profile (d.rescale u) η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (ha : a ≠ 0) (hy : y ≠ 0) (hs : y ⬝ᵥ a ≠ 0)
    (haxis : AxisForm (d.rescale u) η J a y) (hpair : PairEq (d.rescale u) η J a y h f ζ)
    (b : PhysicalAtom d) (c : PhysicalAtom d.rotate) (hap : a ⬝ᵥ b.first = 0)
    (hbx : b.last ⬝ᵥ (J.val *ᵥ a) = 0)
    (hp : h ⬝ᵥ c.first = 0) :
    ∃ i ∈ c.support, i ∉ b.support ∧ d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧
      d.U i *ᵥ η ∈ Submodule.span K {y} ∧
      (∃ k : K, k ≠ 0 ∧ d.W i = vecMulVec (k • (J.val *ᵥ a)) c.last) ∧
      ∀ j ∈ c.support, d.V j *ᵥ (J.val *ᵥ a) ≠ 0 → j = i := by
  let x := J.val *ᵥ a
  obtain ⟨i,hi,hv,hiy,⟨k,hk,hW⟩,hun⟩ := single_read (d.rescale u) η hn
    ((w72_generic_rescale d u η).mpr hg) ht J a y h f ζ ha hy hs haxis hpair
    (b.rescale u) (shifted c u) hap hp
  rw [shifted_support] at hi hun
  refine ⟨i,hi,?_,hv,?_,?_,hun⟩
  · intro hbi
    have hz : d.V i *ᵥ x = 0 := by
      funext j
      have hm := (mem_matricesInto _ _).mp (b.V_mem hbi) (show d.V i j ∈ (d.V i).vecMulLinear.range from
        ⟨Pi.single j 1,by simp;rfl⟩)
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
      change d.V i j ⬝ᵥ x = 0
      rw [← hr,smul_dotProduct,hbx,smul_zero]
    exact hv hz
  · have hh := (Submodule.span K {y}).smul_mem (u i : K) hiy
    change (u i : K) • (((↑((u i)⁻¹) : K) • d.U i) *ᵥ η) ∈ _ at hh
    rwa [smul_mulVec,smul_smul,Units.mul_inv,one_smul] at hh
  · refine ⟨(↑((u i)⁻¹) : K) * k,mul_ne_zero (Units.ne_zero _) hk,?_⟩
    change (u i : K) • d.W i = vecMulVec (k • x) c.last at hW
    rw [← smul_smul,smul_vecMulVec,← hW,smul_smul,Units.inv_mul,one_smul]

#print axioms single_original
end R21.Joint
