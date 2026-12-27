import R21.PRigid
import MMRank.ConductorAlternatingBound
import MMRank.SmallGrowthLocalization
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K]
abbrev Words (K : Type*) [Field K] := Submodule K (Fin 21 → K)

theorem no_high_point (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : MatrixDirectionGeneric d.U η) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η)
    (w : Fin 21 → K)
    (hw : w ∈ coordinateOrthogonal (d.toCoefficients.alphaOn c.F * d.toCoefficients.gamma.range))
    (hp : IsPointWord (d.toCoefficients.alphaOn c.F) w) :
    ∀ i ∈ high d, w i = 0 := by
  intro i hi
  by_contra hwi
  rw [coordinateOrthogonal_mul] at hw
  apply no_supported_relation d i w hwi _ (conductor_le_of_one_mem _ _ c.one_mem hw)
  intro j hj
  have h1 := c.one_mem
  rw [hf] at hp h1
  have he : d.U i *ᵥ η = d.U j *ᵥ η := by
    funext k
    let x := hyperplaneInput η (Pi.single k 1)
    have h := (isPointWord_iff_constant_on_support _ _).mp hp |>.2
      (d.toCoefficients.alpha x.val) ⟨_,x.property,rfl⟩ i j hwi hj
    simpa only [x,Coefficients.alpha_hyperplaneInput_apply,single_dotProduct,one_mul] using h
  obtain ⟨u,hu⟩ := d.exists_normalizing_row η hn h1
  have hne : d.U i *ᵥ η ≠ 0 := by
    intro hz
    have h := hu i
    rw [hz,dotProduct_zero] at h
    exact zero_ne_one h
  symm
  exact rigid_direction _ _ η hne he (hg i j (fun a b => by rw [he,mul_comm]))
    (Finset.mem_filter.mp hi).2

theorem one_bad_block (M V : Words K) (h1 : (1 : Fin 21 → K) ∈ M)
    (hM : finrank K M = 3)
    (hV : finrank K V = 8) (hD : 7 ≤ finrank K (conductor V M))
    (T : Finset (Fin 21))
    (hp : ∀ w ∈ V, IsPointWord M w → ∀ i ∈ T, w i = 0) :
    (∃ E : Words K, E ≤ V ∧ 7 ≤ finrank K E ∧ ∀ w ∈ E, ∀ i ∈ T, w i = 0) ∨
    ∃ (G : Set (Fin 21)) (a : Fin 21 → K), a ∈ M ∧ a ≠ 0 ∧
      (∀ j ∈ G, a j = 0) ∧ (∀ w ∈ V, coordinateProjection K G w ∈ V) ∧
      ∀ w ∈ V, ∀ i ∈ T, w i ≠ 0 → i ∈ G := by
  let E := M * conductor V M
  have hle : E ≤ V := mul_conductor_le M V
  have h7 : 7 ≤ finrank K E := hD.trans (Submodule.finrank_mono (le_mul_of_one_mem M _ h1))
  have h8 := (Submodule.finrank_mono hle).trans hV.le
  by_cases h : ∀ w ∈ E, ∀ i ∈ T, w i = 0
  · exact Or.inl ⟨E,hle,h7,h⟩
  right
  push Not at h
  obtain ⟨w,hw,i,hi,hn⟩ := h
  have ht (j : Fin 21) (hj : j ∈ T) (v : Fin 21 → K) (hv : v ∈ E) (hnv : v j ≠ 0) :
      2 ≤ finrank K (coordinateRestriction M (coordinateComponent E j)).range := by
    by_contra! hs
    let G := coordinateComponent E j
    have hjG : j ∈ G := mem_coordinateComponent_self E j
    have hn' : coordinateProjection K G v ≠ 0 := by
      intro hz
      exact hnv (by simpa [hjG] using congrFun hz j)
    have hw' := coordinateComponent_stable E j v hv
    have hpt := isPointWord_of_supported_of_restriction_finrank_le_one M h1 G
      (coordinateProjection K G v) hn' (fun l hl => by simp [hl]) (Nat.le_of_lt_succ hs)
    exact hnv (by simpa [G,mem_coordinateComponent_self] using hp _ (hle hw') hpt j hj)
  have h2 := ht i hi w hw hn
  have hle' : finrank K (coordinateRestriction M (coordinateComponent E i)).range ≤
      finrank K E - finrank K (conductor V M) + 1 := saturated_component_restriction_finrank_le M V h1 i
  have hE : E = V := Submodule.eq_of_le_of_finrank_eq hle (by rw [hV];omega)
  let G := coordinateComponent E i
  let r := coordinateRestriction M G
  have hker : r.ker ≠ ⊥ := by
    intro hz
    have he : finrank K r.range = 3 :=
      (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hz)).trans hM
    change finrank K (coordinateRestriction M (coordinateComponent E i)).range = 3 at he
    omega
  obtain ⟨a,ha,ha0⟩ := r.ker.ne_bot_iff.mp hker
  refine ⟨G,a.val,a.property,fun he => ha0 (Subtype.ext he),
    fun j hj => congrFun (show r a = 0 from ha) ⟨j,hj⟩,?_,?_⟩
  · intro v hv
    rw [← hE] at hv ⊢
    exact coordinateComponent_stable E i v hv
  intro v hv j hj hnj
  rw [← hE] at hv
  let β := Set.range (coordinateComponent E)
  letI : Fintype β := Fintype.ofFinite β
  let ci : β := ⟨G,⟨i,rfl⟩⟩
  let cj : β := ⟨coordinateComponent E j,⟨j,rfl⟩⟩
  have hcard : (Finset.univ.filter (fun b : β =>
      2 ≤ finrank K (coordinateRestriction M b.val).range)).card ≤ 1 :=
    (saturated_nontrivial_components_card_le M V h1).trans
      (show finrank K E - finrank K (conductor V M) ≤ 1 by omega)
  have heq : ci = cj := Finset.card_le_one.mp hcard ci
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩) cj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht j hj v hv hnj⟩)
  change j ∈ ci.val
  rw [heq]
  exact mem_coordinateComponent_self E j

#print axioms no_high_point
#print axioms one_bad_block
end R21.Flat
