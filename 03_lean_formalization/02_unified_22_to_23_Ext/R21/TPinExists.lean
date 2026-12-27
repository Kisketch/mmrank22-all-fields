import R21.TPinnedLow
set_option autoImplicit false
set_option maxHeartbeats 880000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

def DoubleZero (c : PhysicalAtom d.rotate) (i : Fin 21) (η : ProfileCol K) : Prop :=
  η ≠ 0 ∧ W72Generic d η ∧ ∃ u J a y h f,
    StableInput d η u J a y h f ∧ h ⬝ᵥ c.first = 0 ∧
    d.U i *ᵥ η ≠ 0 ∧ d.U i *ᵥ η ∈ Submodule.span K {y} ∧
    (∀ j ∈ c.support, j ≠ i → d.V j *ᵥ (J.val *ᵥ a) = 0) ∧
    ∀ j ∈ c.support, j ≠ i → a ⬝ᵥ (d.U j *ᵥ η) = 0

def Defines (c : PhysicalAtom d.rotate) (i k : Fin 21)
    (G : Set (Fin 21)) (a : ProfileCol K) : Prop :=
  a ⬝ᵥ (d.U k *ᵥ c.first) = 0 ∧ a ⬝ᵥ (d.U i *ᵥ c.first) ≠ 0 ∧
    (∀ j ∈ G, a ⬝ᵥ (d.U j *ᵥ c.first) = 0) ∧
    (∀ r : ProfileCol K, (∀ j ∈ G, r ⬝ᵥ (d.U j *ᵥ c.first) = 0) → ∃ m : K, r = m • a)

theorem linear_read {p : ProfileCol K} (c : PhysicalAtom d.rotate) (k : Fin 21)
    (hk : k ∈ c.support) (hr : (d.U k).rank ≤ 1) (η : ProfileCol K)
    (hn : d.U k *ᵥ η ≠ 0) : p ⬝ᵥ (d.U k *ᵥ η) = 0 ↔ p ⬝ᵥ (d.U k *ᵥ c.first) = 0 := by
  have he : c.last ⬝ᵥ (d.U k *ᵥ c.first) ≠ 0 := by
    change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val k ≠ 0 at hk
    rw [Coefficients.alpha_hyperplaneInput_apply] at hk
    exact hk
  have hp : d.U k *ᵥ c.first ≠ 0 := fun h => he (by rw [h,dotProduct_zero])
  obtain ⟨x,y,hxy⟩ := exists_vecMulVec_of_rank_le_one _ hr
  rw [← hxy,vecMulVec_mulVec,op_smul_eq_smul] at hn hp
  rw [← hxy,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have h1 : y ⬝ᵥ η ≠ 0 := fun h => hn (by rw [h,zero_smul])
  have h2 : y ⬝ᵥ c.first ≠ 0 := fun h => hp (by rw [h,zero_smul])
  simp [mul_eq_zero,h1,h2]

theorem pin_exists [IsAlgClosed K] (c : PhysicalAtom d.rotate) (i k : Fin 21)
    (hi : i ∈ c.support) (hk : k ∈ c.support) (hne : k ≠ i)
    (hr : (d.U k).rank ≤ 1) (η : ProfileCol K) (h : DoubleZero c i η)
    (hs : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0) :
    ∃ (G : Set (Fin 21)) (a : ProfileCol K), Defines c i k G a ∧ Pinned d c i k a η := by
  obtain ⟨hn,hg,u,J,a,y,h,f,hsI,h0,hi0,hiy,hv,hj⟩ := h
  obtain ⟨core,b,z,A,B,hf,ht,ha,hy,hsemi,_,hpair,_,_,he,_,_,_,_,hli,_⟩ := hsI
  let e := d.rescale u
  let C := shifted c u
  have haxis : AxisForm e η J a y := fun T hT => (he T).mp hT
  have hlin (j : Fin 21) (p q : ProfileCol K) :
      p ⬝ᵥ (e.U j *ᵥ q) = (↑((u j)⁻¹) : K) * (p ⬝ᵥ (d.U j *ᵥ q)) := by
    simp only [e,ExactAlgorithm.rescale,Coefficients.rescale,Units.smul_def,
      smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hiff (j : Fin 21) (p q : ProfileCol K) :
      p ⬝ᵥ (e.U j *ᵥ q) = 0 ↔ p ⬝ᵥ (d.U j *ᵥ q) = 0 := by
    rw [hlin,mul_eq_zero]
    exact or_iff_right (Units.ne_zero _)
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨l,hl⟩ := e.exists_normalizing_row η hn h1
  have hkn : d.U k *ᵥ η ≠ 0 := by
    intro eq
    have h0 := (hiff k l η).mpr (by rw [eq,dotProduct_zero])
    exact one_ne_zero ((hl k).symm.trans h0)
  obtain ⟨w,hw⟩ := free_word e η hn core hf ht (b.rescale u)
  have hsup : C.support = c.support := shifted_support c u
  have hi' : i ∈ C.support := by rw [hsup];exact hi
  have hiy' : e.U i *ᵥ η ∈ Submodule.span K {y} := by
    change ((↑((u i)⁻¹) : K) • d.U i) *ᵥ η ∈ _
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ hiy
  have hs' : C.last ⬝ᵥ (e.U i *ᵥ η) ≠ 0 := mt (hiff _ _ _).mp hs
  have he0 : e.U i *ᵥ η ≠ 0 := fun h => hs' (by rw [h,dotProduct_zero])
  have he1 : a ⬝ᵥ (e.U i *ᵥ η) ≠ 0 := by
    obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp hiy'
    have hm0 : m ≠ 0 := fun h0 => he0 (by rw [← hm,h0,zero_smul])
    rw [← hm,dotProduct_smul,dotProduct_comm,smul_eq_mul]
    exact mul_ne_zero hm0 hsemi
  have hj' (j) (hm : j ∈ C.support) (hne : j ≠ i) : a ⬝ᵥ (e.U j *ᵥ η) = 0 :=
    (hiff _ _ _).mpr (hj j (hsup ▸ hm) hne)
  obtain ⟨hapi,hratio,hg0,hall⟩ := fixed_axis hn w hw a ha C i hi'
    (top_column hn w J a y hy haxis i hiy' he0) hj' hli hs'
  let G := {j | w.val j ≠ 0 ∧ j ≠ i}
  have hkr : a ⬝ᵥ (d.U k *ᵥ c.first) = 0 := (linear_read c k hk hr η hkn).mp (hj k hk hne)
  refine ⟨G,a,⟨hkr,mt (hiff _ _ _).mpr hapi,fun j h => (hiff _ _ _).mp (hg0 j h),
    fun r hh => hall r (fun j h => (hiff _ _ _).mpr (hh j h))⟩,u,J,a,y,h,f,z.val,hpair,h0,
    ⟨1,one_ne_zero,(one_smul K a).symm⟩,hi0,hiy,hv,?_,?_,mt (hiff _ _ _).mpr he1,?_⟩
  · intro b hb
    exact annihilate_pivot hn w hw J a y ha hy haxis C i hi' hiy' hj' hli hs' he1 b
      (by obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp hiy
          have hm0 : m ≠ 0 := fun e => hi0 (by rw [← hm,e,zero_smul])
          rw [← hm,dotProduct_smul,smul_eq_mul] at hb
          rw [dotProduct_comm];exact (mul_eq_zero.mp hb).resolve_left hm0)
  · intro b hb
    exact zero_read hn ((w72_generic_rescale d u η).mpr hg) core hf ht J a y ha hy haxis
      k ((hiff _ _ _).mpr (hj k hk hne)) b ((hiff _ _ _).mpr ((linear_read c k hk hr η hkn).mpr hb))
  · change (c.last ⬝ᵥ (e.U i *ᵥ η)) * (a ⬝ᵥ (e.U i *ᵥ c.first)) =
        (a ⬝ᵥ (e.U i *ᵥ η)) * (c.last ⬝ᵥ (e.U i *ᵥ c.first)) at hratio
    simp only [hlin] at hratio
    rw [mul_mul_mul_comm,mul_mul_mul_comm (↑((u i)⁻¹) : K) (a ⬝ᵥ (d.U i *ᵥ η))] at hratio
    exact mul_left_cancel₀ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hratio

#print axioms pin_exists
end R21.Pole
