import R21.TSameSlot
import R21.GDBase

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

open R21.Pole
variable {c : PhysicalAtom d.rotate} {i j : Fin 21}

theorem read_row (c : PhysicalAtom d.rotate) (J : (Mat K)ˣ)
    (a y h f : ProfileCol K) (ζ : Fin 21 → K) (hp : PairEq d η J a y h f ζ)
    {i : Fin 21} (s : ProfileCol K) (hV : d.V i = vecMulVec c.first s)
    (u : ProfileCol K) :
    (s ⬝ᵥ (J.val *ᵥ u)) * (h ⬝ᵥ c.first) +
      (y ⬝ᵥ u) * ((s ⬝ᵥ (J.val *ᵥ a)) * (f ⬝ᵥ c.first)) =
      (u ⬝ᵥ (d.U i *ᵥ η)) * ζ i := by
  have hh := hp.2.2.2 i u
  rwa [hV,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh

theorem distinct_reads (c : PhysicalAtom d.rotate) {i j : Fin 21}
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hne : i ≠ j)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hp : PairEq d η J a y h f ζ) (hh : h ⬝ᵥ c.first ≠ 0)
    (hxi : d.V i *ᵥ (J.val *ᵥ a) ≠ 0) (hxj : d.V j *ᵥ (J.val *ᵥ a) ≠ 0)
    (hai : a ⬝ᵥ (d.U i *ᵥ η) ≠ 0) (haj : a ⬝ᵥ (d.U j *ᵥ η) ≠ 0) :
    (h + (y ⬝ᵥ a) • f) ⬝ᵥ c.first ≠ 0 ∧
      LinearIndependent K ![d.U i *ᵥ η,d.U j *ᵥ η] := by
  obtain ⟨b,hb⟩ := c.exists_basis
  let I : c.support := ⟨i,hi⟩
  let L : c.support := ⟨j,hj⟩
  have hVi : d.V i = vecMulVec c.first (b I) := hb I
  have hVj : d.V j = vecMulVec c.first (b L) := hb L
  let x := J.val *ᵥ a
  have hx : b I ⬝ᵥ x ≠ 0 := by
    intro he
    exact hxi (by rw [hVi,vecMulVec_mulVec,op_smul_eq_smul,he,zero_smul])
  have hx' : b L ⬝ᵥ x ≠ 0 := by
    intro he
    exact hxj (by rw [hVj,vecMulVec_mulVec,op_smul_eq_smul,he,zero_smul])
  have hi' := read_row c J a y h f ζ hp _ hVi
  have hj' := read_row c J a y h f ζ hp _ hVj
  have hn : ¬ ∀ u, (b L ⬝ᵥ x) * ((u ⬝ᵥ (d.U i *ᵥ η)) * ζ i) =
      (b I ⬝ᵥ x) * ((u ⬝ᵥ (d.U j *ᵥ η)) * ζ j) := by
    intro hall
    have he : (b L ⬝ᵥ x) • b I = (b I ⬝ᵥ x) • b L := by
      funext m
      obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr J.isUnit (Pi.single m 1)
      have ht := hall u
      rw [← hi',← hj',hu,dotProduct_single_one,dotProduct_single_one] at ht
      change (b L ⬝ᵥ x) * b I m = (b I ⬝ᵥ x) * b L m
      apply mul_right_cancel₀ hh
      unfold x at ht ⊢
      linear_combination ht
    have hiL : I ≠ L := fun e => hne (congrArg Subtype.val e)
    have ht := b.linearIndependent
    have hl : LinearIndependent K ![b I,b L] := by
      let g : Fin 2 → c.support := ![I,L]
      have hg : Function.Injective g := by
        intro r s he
        fin_cases r <;> fin_cases s <;> first | rfl | exact False.elim (hiL he) | exact False.elim (hiL he.symm)
      simpa only [show b ∘ g = ![b I,b L] by funext k;fin_cases k <;> rfl] using ht.comp g hg
    exact hx' (LinearIndependent.pair_iff.mp hl _ (-(b I ⬝ᵥ x))
      (by rw [he,neg_smul,add_neg_cancel])).1
  let g := (h + (y ⬝ᵥ a) • f) ⬝ᵥ c.first
  have he1 : (b I ⬝ᵥ x) * g = (a ⬝ᵥ (d.U i *ᵥ η)) * ζ i := by
    unfold g x
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination hi' a
  have he2 : (b L ⬝ᵥ x) * g = (a ⬝ᵥ (d.U j *ᵥ η)) * ζ j := by
    unfold g x
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination hj' a
  constructor
  · intro hz
    change g = 0 at hz
    rw [hz,mul_zero] at he1 he2
    apply hn
    intro u
    rw [(mul_eq_zero.mp he1.symm).resolve_left hai,(mul_eq_zero.mp he2.symm).resolve_left haj]
    ring
  · rw [linearIndependent_fin2]
    refine ⟨fun (e : d.U j *ᵥ η = 0) => haj (by rw [e,dotProduct_zero]),?_⟩
    intro t ht
    change t • (d.U j *ᵥ η) = d.U i *ᵥ η at ht
    rw [← ht,dotProduct_smul,smul_eq_mul] at he1
    apply hn
    intro u
    rw [← ht,dotProduct_smul,smul_eq_mul]
    apply mul_left_cancel₀ haj
    linear_combination -(b L ⬝ᵥ x) * (u ⬝ᵥ (d.U j *ᵥ η)) * he1 +
      (b I ⬝ᵥ x) * (u ⬝ᵥ (d.U j *ᵥ η)) * he2

end R21.GD


