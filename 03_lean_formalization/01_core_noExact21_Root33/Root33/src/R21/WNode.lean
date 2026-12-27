import R21.WRel
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {i : Fin 21}

def High (d : Full K) (η : Col K) (i : Fin 21) : Prop :=
  ∃ u y : Col K, d.toCoefficients.alpha (vecMulVec η u) i = 0 ∧
    d.toCoefficients.alpha (vecMulVec y u) i ≠ 0

theorem Five.escape (h : Five d η) (hr : Regular (M d η) (D d η))
    (hi : High d η i) (j : Fin 21) (hj : Active (D d η) j) (b : Word K)
    (hb : b ∈ D d η) (hi' : b i ≠ 0) (hz : b j = 0) :
    ∃ k ∈ Rel d η, k i ≠ 0 ∧ k j = 0 ∧ (∀ a, k a ≠ 0 → Active (D d η) a) := by
  obtain ⟨u,y,hu,hy⟩ := hi
  obtain ⟨c,hc,_,hci,hcj,hh⟩ := cross _ _ h.one h.dimD h.dimE hr i j hj b hb hi' hz
  obtain ⟨n,hn,he⟩ := hh _ (read_mem d η u) hu
  obtain ⟨v,rfl⟩ := read_exists h.good.1 hn
  refine ⟨_,h.relation ⟨b,hb⟩ ⟨c,hc⟩ u v y he,?_,?_,?_⟩
  · simp only [Pi.sub_apply,Pi.mul_apply,hci,zero_mul,sub_zero]
    exact mul_ne_zero hi' hy
  · simp [hz,hcj]
  · intro a ha
    by_cases hba : b a = 0
    · exact ⟨c,hc,fun hca => ha (by simp [hba,hca])⟩
    · exact ⟨b,hb,hba⟩

theorem Five.shared (h : Five d η) (hr : Regular (M d η) (D d η))
    (hi : High d η i) (hai : Active (D d η) i) (k : Word K) (hk : k ∈ Rel d η)
    (j : Fin 21) (hj : Active (D d η) j) (hj' : k j ≠ 0) :
    (∀ b ∈ D d η, b j = 0 ↔ b i = 0) := by
  have hw (b : Word K) (hb : b ∈ D d η) (hz : b j = 0) : b i = 0 := by
    by_contra hbi
    obtain ⟨w,hwm,hwi,hwj,_⟩ := h.escape hr hi j hj b hb hbi hz
    exact hwi (congrFun (h.rel_zero hk hwm j hj' hwj) i)
  intro b hb
  refine ⟨hw b hb,?_⟩
  intro hbi
  by_contra hbj
  obtain ⟨x,hx,hxi⟩ := hai
  have hh := hw (x - (x j / b j) • b) ((D d η).sub_mem hx ((D d η).smul_mem _ hb))
    (by simp [div_mul_cancel₀ _ hbj])
  exact hxi (by simpa [hbi] using hh)

theorem Five.pick (h : Five d η) (hi : Active (D d η) i) :
    ∃ j, Active (D d η) j ∧ ∃ b ∈ D d η, b i ≠ 0 ∧ b j = 0 := by
  obtain ⟨a,ha,hai⟩ := hi
  obtain ⟨c,hc,hcn,hci,_⟩ := vanish_two _ h.dimD.ge i i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hcn
  change c j ≠ 0 at hj
  exact ⟨j,⟨c,hc,hj⟩,a - (a j / c j) • c,(D d η).sub_mem ha ((D d η).smul_mem _ hc),
    by simpa [hci] using hai,by simp [div_mul_cancel₀ _ hj]⟩

theorem Five.concentrated (h : Five d η) (hr : Regular (M d η) (D d η))
    (hi : High d η i) (ha : Active (D d η) i) :
    ∃ k ∈ Rel d η, k i ≠ 0 ∧ ∀ a, k a ≠ 0 → d.U a *ᵥ η = d.U i *ᵥ η := by
  obtain ⟨j,hj,b,hb,hi',hz⟩ := h.pick ha
  obtain ⟨k,hk,hki,_,hka⟩ := h.escape hr hi j hj b hb hi' hz
  obtain ⟨c,hc,_,hci,_,hh⟩ := cross _ _ h.one h.dimD h.dimE hr i j hj b hb hi' hz
  refine ⟨k,hk,hki,?_⟩
  intro a hna
  have he := h.shared hr hi ha k hk a (hka a hna) hna
  have hca := (he c hc).mpr hci
  have hba := mt (he b hb).mp hi'
  have same (m : Word K) (hm : m ∈ M d η) : m a = m i := by
    obtain ⟨n,_,hn⟩ := hh (m - m i • 1)
      ((M d η).sub_mem hm ((M d η).smul_mem _ h.one)) (by simp)
    have hz' := congrFun hn a
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
      mul_one,hca,mul_zero] at hz'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hba)
  funext l
  have hm := same _ (read_mem d η (Pi.single l 1))
  change d.toCoefficients.alpha (hyperplaneInput η (Pi.single l 1)).val a =
    d.toCoefficients.alpha (hyperplaneInput η (Pi.single l 1)).val i at hm
  simpa only [Coefficients.alpha_hyperplaneInput_apply,single_dotProduct,one_mul] using hm

end R21.W
