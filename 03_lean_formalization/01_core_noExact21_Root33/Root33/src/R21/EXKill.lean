import R21.EXAll
set_option autoImplicit false
set_option maxHeartbeats 150000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {S : Submodule K (Box K)}

noncomputable def sand (d : Full K) (i : Fin 21) : Box K →ₗ[K] Box K :=
  { toFun := fun T => d.V i * T * d.U i
    map_add' := by intros;rw [Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intros;rw [Matrix.mul_smul,Matrix.smul_mul];rfl }

theorem sandwich (d : Full K) (i : Fin 21) (T : Box K) (x : Col K) :
    sand d i T *ᵥ x = d.toCoefficients.physicalContraction x i T := by
  change (d.V i * T * d.U i) *ᵥ x = _
  rw [← mulVec_mulVec,← mulVec_mulVec]
  rfl

theorem parallel_of_zero {x y : Col K} (hx : x ≠ 0)
    (h : ∀ a, bracket x y a = 0) : y ∈ K ∙ x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  apply Submodule.mem_span_singleton.mpr
  refine ⟨y j / x j,?_⟩
  funext i
  change y j / x j * x i = y i
  rw [div_mul_eq_mul_div,div_eq_iff hj,mul_comm,mul_comm (y i)]
  exact sub_eq_zero.mp (h (i,j))

theorem avoid_many [Infinite K] {I : Type*} [Fintype I] (A : I → Submodule K (Col K))
    (h : ∀ i, finrank K (A i) ≤ 2) : ∃ x : Col K, ∀ i, x ∉ A i := by
  obtain ⟨p,hp,hh⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : Box K)) A
  obtain ⟨y,hy⟩ := exists_eval_all_ne_zero (fun _ : Unit => p) (fun _ => hp)
  refine ⟨y,?_⟩
  intro a ha
  have hm : (⊤ : Submodule K (Col K)) ≤ A a := by
    intro z _
    simpa using hh y (hy ()) a () (by simpa using ha) z
  have hu := h a
  rw [top_unique hm,finrank_top] at hu
  simp [Col] at hu

theorem sing_rank {A : Box K} (h : ¬ IsUnit A) : A.rank ≤ 2 := by
  have hh := A.rank_le_card_height
  have hne : A.rank ≠ Fintype.card (Fin 3) := fun he => h
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he))
  rw [Fintype.card_fin] at hh hne
  omega

theorem kill_singular [Infinite K] (ht : ∀ x, Tied d S x)
    (i : Fin 21) (hi : ¬ IsUnit (d.U i)) (Z : Box K) (hz : Z ∈ S) (hn : sand d i Z ≠ 0)
    (T : Box K) (hT : T ∈ S) (hs : ¬ IsUnit T) (h0 : sand d i T = 0) : T = 0 := by
  let A := sand d i Z
  let F : Option (Option (Fin 21)) → Submodule K (Col K)
    | none => A.mulVecLin.ker
    | some none => A.mulVecLin.range
    | some (some j) => (d.V j * T).mulVecLin.range
  have hd (k) : finrank K (F k) ≤ 2 := by
    rcases k with _|(_|j)
    · have hh := A.mulVecLin.finrank_range_add_finrank_ker
      rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi,Fintype.card_fin] at hh
      have he : A.rank ≠ 0 := fun h => hn ((matrix_rank_eq_zero_iff A).mp h)
      change finrank K A.mulVecLin.ker ≤ 2
      omega
    · change finrank K A.mulVecLin.range ≤ 2
      rw [Matrix.finrank_range_mulVecLin]
      exact (Matrix.rank_mul_le_right (d.V i * Z) (d.U i)).trans (sing_rank hi)
    · change finrank K (d.V j * T).mulVecLin.range ≤ 2
      rw [Matrix.finrank_range_mulVecLin]
      exact (Matrix.rank_mul_le_right (d.V j) T).trans (sing_rank hs)
  obtain ⟨x,hx⟩ := avoid_many F hd
  have hx0 : x ≠ 0 := by intro he;exact hx none (he ▸ (F none).zero_mem)
  have hnon : ∃ a, bracket x (d.toCoefficients.physicalContraction x i Z) a ≠ 0 := by
    by_contra! h
    have hm := parallel_of_zero hx0 h
    rw [← sandwich] at hm
    have hh := apart (hx (some none)) (show A *ᵥ x ∈ F (some none) from ⟨x,rfl⟩) hm
    exact hx none hh
  obtain ⟨a,ha⟩ := hnon
  have he (j : Fin 21) : d.toCoefficients.physicalContraction x j T = 0 := by
    apply apart (hx (some (some j)))
    · exact ⟨d.U j *ᵥ x,by rw [Matrix.mulVecLin_apply,← mulVec_mulVec];rfl⟩
    apply parallel_of_zero hx0
    intro b
    have hh := ht x i j Z hz T hT a b
    rw [← sandwich d i T,h0,zero_mulVec,
      show bracket x 0 b = 0 by simp [bracket],zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left ha
  obtain ⟨z,hz'⟩ := exists_dotProduct_eq_one x hx0
  have hh := d.physicalContraction_reconstruction x T z
  simp only [he,dotProduct_zero,zero_smul,Finset.sum_const_zero,hz',one_smul] at hh
  exact hh.symm

end R21.W
