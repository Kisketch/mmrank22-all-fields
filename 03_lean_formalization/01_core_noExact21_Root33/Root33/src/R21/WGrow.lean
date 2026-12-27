import R21.WFirst
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

noncomputable def grow (t : Word K) (B : Submodule K (Word K)) :=
  B ⊔ Part B t

variable {t : Word K} {B : Submodule K (Word K)}

theorem stay : B ≤ grow t B := le_sup_left
theorem shift {w : Word K} (hw : w ∈ B) : w * t ∈ grow t B :=
  Submodule.mem_sup_right ⟨_,hw,rfl⟩

theorem grow_le {P : Submodule K (Word K)} (hl : B ≤ P) (hh : ∀ w ∈ B, w*t ∈ P) :
    grow t B ≤ P := by
  refine sup_le hl ?_
  rintro _ ⟨w,hw,rfl⟩
  exact hh w hw

theorem grow_close (h : grow t B ≤ B) : grow t (grow t B) = B := by
  have he := le_antisymm h stay
  rw [he,he]

theorem grow_cover {C : Submodule K (Word K)} (hl : B < C)
    (hd : finrank K C ≤ finrank K B + 1) :
    ∃ w ∈ C, B ⊔ K ∙ w = C := by
  obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_lt hl
  have ht : B < B ⊔ K ∙ w := lt_of_le_not_ge le_sup_left
    (fun h => hn (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
  have hj := Submodule.finrank_lt_finrank_of_lt ht
  have hs := sup_le hl.le (show K ∙ w ≤ C by rw [Submodule.span_singleton_le_iff_mem];exact hw)
  exact ⟨w,hw,Submodule.eq_of_le_of_finrank_eq hs
    (le_antisymm (Submodule.finrank_mono hs) (by omega))⟩

theorem slow_grow (hd : finrank K (grow t B) ≤ finrank K B + 1) :
    finrank K (grow t (grow t B)) ≤ finrank K (grow t B) + 1 := by
  by_cases h : grow t B ≤ B
  · rw [le_antisymm h stay,le_antisymm h stay]
    omega
  obtain ⟨w,_,he⟩ := grow_cover (lt_of_le_not_ge stay h) hd
  have hl : grow t (grow t B) ≤ grow t B ⊔ K ∙ (w*t) := by
    apply grow_le le_sup_left
    intro v hv
    rw [← he] at hv
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [add_mul,smul_mul_assoc]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (shift ha))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩))
  have ht := Submodule.finrank_mono hl
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (grow t B) (K ∙ (w*t))
  have hle : finrank K (K ∙ (w*t)) ≤ 1 := by
    by_cases hz : w*t = 0
    · rw [Submodule.span_singleton_eq_bot.mpr hz,finrank_bot];decide
    · exact (finrank_span_singleton hz).le
  omega

end R21.W
