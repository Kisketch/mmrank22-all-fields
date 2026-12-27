import R21.SBase
import MMRank.RestrictedInputs

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2
variable {K : Type u} [Field K]

def allowed (H : Submodule K (Mat K)) : Submodule K (Vec K) where
  carrier := {f | ∀ y : Vec K, vecMulVec y f ∈ H}
  zero_mem' := by intro y; rw [vecMulVec_zero]; exact H.zero_mem
  add_mem' := by
    intro f g hf hg y
    change vecMulVecBilin K K y (f+g) ∈ H
    rw [map_add]
    exact H.add_mem (hf y) (hg y)
  smul_mem' := by
    intro a f hf y
    change vecMulVecBilin K K y (a • f) ∈ H
    rw [map_smul]
    exact H.smul_mem a (hf y)

theorem allowed_le (H : Submodule K (Mat K)) :
    matricesInto (S := Fin 3) (allowed H) ≤ H := by
  rintro _ ⟨v,rfl⟩
  have he : rowsInclusion (S := Fin 3) (allowed H) v =
      ∑ a, vecMulVec (Pi.single a 1) (v a).val := by
    ext i j
    change (v i).val j = (∑ a, vecMulVec (Pi.single a 1) (v a).val) i j
    simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => (v i).property _

theorem allowed_dim (H : Submodule K (Mat K)) :
    3 * finrank K (allowed H) ≤ finrank K H := by
  simpa only [finrank_matricesInto,Fintype.card_fin] using Submodule.finrank_mono (allowed_le H)

theorem allowed_mono {H L : Submodule K (Mat K)} (h : H ≤ L) : allowed H ≤ allowed L :=
  fun _ hf y => h (hf y)

theorem allowed_row {s : Vec K} (H : Submodule K (Mat K)) (hs : rowLine s ≤ H) :
    s ∈ allowed H := fun y => hs ⟨y,rfl⟩

theorem allowed_one {s : Vec K} (H : Submodule K (Mat K)) (hs : rowLine s ≤ H) (hn : s ≠ 0)
    (hh : finrank K H ≤ 5) : allowed H = K ∙ s := by
  have h := allowed_dim H
  have hl : (K ∙ s) ≤ allowed H := (Submodule.span_singleton_le_iff_mem _ _).mpr (allowed_row _ hs)
  exact (Submodule.eq_of_le_of_finrank_le hl (by rw [finrank_span_singleton hn]; omega)).symm

theorem sup_dim (H L : Submodule K (Mat K)) :
    finrank K (H ⊔ L : Submodule K (Mat K)) ≤ finrank K H + finrank K L := by
  have := Submodule.finrank_sup_add_finrank_inf_eq H L
  omega

def allRows (H : Submodule K (Mat K)) : Submodule K (Vec K) :=
  Submodule.span K {v | ∃ A ∈ H, ∃ i, A i = v}

theorem allRows_le {H : Submodule K (Mat K)} {F : Submodule K (Vec K)}
    (h : H ≤ matricesInto (S := Fin 3) F) : allRows H ≤ F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,hA,i,rfl⟩
  have hh := h hA
  rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le] at hh
  exact hh (Set.mem_range_self i)

theorem row_allRows {s : Vec K} (H : Submodule K (Mat K)) (hs : rowLine s ≤ H) :
    s ∈ allRows H := by
  have ha : vecMulVec (fun _ : Fin 3 => (1 : K)) s ∈ H := hs ⟨_,rfl⟩
  exact Submodule.subset_span ⟨_,ha,0,by ext; simp [vecMulVec]⟩

theorem allRows_dim (H : Submodule K (Mat K)) : finrank K H ≤ 3 * finrank K (allRows H) := by
  have hu : H ≤ matricesInto (S := Fin 3) (allRows H) := by
    intro A ha
    rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨A,ha,i,rfl⟩
  simpa only [finrank_matricesInto,Fintype.card_fin] using Submodule.finrank_mono hu

theorem weak_rows {s : Vec K} (H : Submodule K (Mat K)) (hs : rowLine s ≤ H) (hn : s ≠ 0)
    (hh : finrank K H ≤ 4) :
    ∃ F : Submodule K (Vec K), s ∈ F ∧ finrank K F ≤ 2 ∧
      ∀ L : Submodule K (Mat K), finrank K L ≤ 2 → allowed (H ⊔ L) ≤ F := by
  by_cases hF : finrank K (allRows H) ≤ 2
  · refine ⟨allRows H,row_allRows _ hs,hF,?_⟩
    intro L hL
    by_cases he : finrank K (H ⊔ L : Submodule K (Mat K)) ≤ 5
    · rw [allowed_one _ (hs.trans le_sup_left) hn he]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (row_allRows _ hs)
    have hd := allowed_dim (H ⊔ L)
    have hh' := sup_dim H L
    have hr := allRows_dim H
    have hx : 2 ≤ finrank K (allRows H) := by omega
    by_cases htwo : finrank K (allowed (H ⊔ L)) ≤ 1
    · have hl : (K ∙ s) ≤ allowed (H ⊔ L) :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (allowed_row _ (hs.trans le_sup_left))
      rw [← Submodule.eq_of_le_of_finrank_le hl (by rw [finrank_span_singleton hn]; exact htwo)]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (row_allRows _ hs)
    have eq := Submodule.eq_of_le_of_finrank_le (allowed_le (H ⊔ L))
      (by rw [finrank_matricesInto,Fintype.card_fin]; exact (show finrank K (H ⊔ L : Submodule K (Mat K)) ≤ 3 * finrank K (allowed (H ⊔ L)) by omega))
    have hle := allRows_le (show H ≤ matricesInto (S := Fin 3) (allowed (H ⊔ L))
      from le_sup_left.trans eq.ge)
    exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge
  · refine ⟨K ∙ s,Submodule.mem_span_singleton_self _,by rw [finrank_span_singleton hn];decide,?_⟩
    intro L hl
    have hd := allowed_dim (H ⊔ L)
    have hsum := sup_dim H L
    have hl' : (K ∙ s) ≤ allowed (H ⊔ L) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (allowed_row _ (hs.trans le_sup_left))
    apply (Submodule.eq_of_le_of_finrank_le hl' ?_).ge
    rw [finrank_span_singleton hn]
    by_contra! h2
    have eq := Submodule.eq_of_le_of_finrank_le (allowed_le (H ⊔ L))
      (by rw [finrank_matricesInto,Fintype.card_fin]; exact (show finrank K (H ⊔ L : Submodule K (Mat K)) ≤ 3 * finrank K (allowed (H ⊔ L)) by omega))
    have hle := allRows_le (show H ≤ matricesInto (S := Fin 3) (allowed (H ⊔ L))
      from le_sup_left.trans eq.ge)
    have := Submodule.finrank_mono hle
    omega

end R21.S2
