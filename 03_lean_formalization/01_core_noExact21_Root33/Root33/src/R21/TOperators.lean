import R21.TPairEq
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

abbrev PlaneV (y : ProfileCol K) := ↥(coordinateHyperplane y)

def OneRead (d : Alg21 K) (η : ProfileCol K) (J : (Mat K)ˣ) (a h f : ProfileCol K)
    (z p q : ProfileCol K) : Prop :=
  ∀ i : Fin 21, (a ⬝ᵥ (d.U i *ᵥ η)) *
    (h ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ p)) + f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ q))) +
      (z ⬝ᵥ (d.U i *ᵥ η)) * (f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a))) = 0

theorem observation (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (he : (profile d η).2.1 = 4)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (haxis : AxisForm d η J a y) (hh : η ⬝ᵥ h = 0) (hf' : η ⬝ᵥ f = 0)
    (hi : LinearIndependent K ![h,f]) (z : PlaneV y) :
    ∃ p q : PlaneV y, OneRead d η J a h f z.val p.val q.val := by
  have hd := finrank_coordinateHyperplane_add_one y hy
  rw [Fintype.card_fin] at hd
  have h2 : finrank K (coordinateHyperplane y) = 2 := Nat.add_right_cancel hd
  obtain ⟨b,hb,e,he',hli⟩ := independent_in_plane _ h2.ge
  have hl : LinearIndependent K ![J.val *ᵥ b,J.val *ᵥ e] := by
    have hin : Function.Injective J.val.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit
    rw [show ![J.val *ᵥ b,J.val *ᵥ e] = J.val.mulVecLin ∘ ![b,e] by
      funext i;fin_cases i <;> rfl]
    exact hli.map' _ (LinearMap.ker_eq_bot.mpr hin)
  obtain ⟨r,s,t,w,hq⟩ := band_observe d η hn c hf he a _ _ ha hl
    (axis_orthogonal d η J a y haxis b hb).1
    (axis_orthogonal d η J a y haxis e he').1 h f hh hf' hi _
    (axis_orthogonal d η J a y haxis z.val z.property).2
  let F := coordinateHyperplane y
  let g := fun m n : K => (⟨m • b + n • e,F.add_mem (F.smul_mem m hb) (F.smul_mem n he')⟩ : F)
  refine ⟨g r s,g t w,?_⟩
  intro i
  have eq := hq i
  dsimp only at eq
  simp only [Coefficients.physicalContraction_apply,vecMulVec_mulVec,op_smul_eq_smul,
    mulVec_smul,dotProduct_smul,smul_eq_mul] at eq
  simp only [g,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
  linear_combination eq

theorem choose_operators (d : Alg21 K) (η : ProfileCol K)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K)
    (hobs : ∀ z : PlaneV y, ∃ p q : PlaneV y, OneRead d η J a h f z.val p.val q.val) :
    ∃ A B : Module.End K (PlaneV y),
      ∀ z, OneRead d η J a h f z.val (A z).val (B z).val := by
  let b := Module.finBasis K (PlaneV y)
  choose p q hp using fun i => hobs (b i)
  let A := b.constr K p
  let B := b.constr K q
  refine ⟨A,B,?_⟩
  intro z
  have hz : z ∈ Submodule.span K (Set.range b) := by rw [b.span_eq];exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    simpa only [A,B,Basis.constr_basis] using (show OneRead d η J a h f (b i).val (p i).val (q i).val from hp i)
  | zero => intro i;simp
  | add v w _ _ hv hw =>
    intro i
    simp only [map_add,Submodule.coe_add,mulVec_add,dotProduct_add,add_dotProduct]
    linear_combination hv i + hw i
  | smul r v _ hv =>
    intro i
    simp only [map_smul,Submodule.coe_smul,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    linear_combination r * hv i

#print axioms observation
#print axioms choose_operators
end R21.Joint
