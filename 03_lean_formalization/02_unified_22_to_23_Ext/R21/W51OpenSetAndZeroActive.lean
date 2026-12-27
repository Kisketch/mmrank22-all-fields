import R21.D4R21W72AllCharR6
import R21.SquareDifferentialSaturationGrowth21
import R21.SquareDifferentialGenericFullAvoid
set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

section PolynomialMatrixRank

/-- A nonzero `r × r` minor of an arbitrary finite matrix `A : Matrix R C D`. -/
def NonzeroMinorGen {D R C : Type*} [CommRing D] (A : Matrix R C D) (r : ℕ) : Prop :=
  ∃ rows : Fin r → R, ∃ cols : Fin r → C,
    Function.Injective rows ∧ Function.Injective cols ∧ (A.submatrix rows cols).det ≠ 0

private lemma exists_maximal_nonzero_minor_gen {D R C : Type*} [CommRing D] [Nontrivial D]
    [Fintype R] [Fintype C] (A : Matrix R C D) :
    ∃ r : ℕ, r ≤ min (Fintype.card R) (Fintype.card C) ∧ NonzeroMinorGen A r ∧
      ∀ s : ℕ, r < s → ¬ NonzeroMinorGen A s := by
  classical
  let m := min (Fintype.card R) (Fintype.card C)
  let candidates : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun r => NonzeroMinorGen A r.val)
  have h0 : NonzeroMinorGen A 0 := by
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
    · intro a; exact Fin.elim0 a
    · intro a; exact Fin.elim0 a
    · simp
  have hne : candidates.Nonempty := ⟨0, by simp [candidates, h0]⟩
  let r := candidates.max' hne
  have hr : NonzeroMinorGen A r.val := (Finset.mem_filter.mp (Finset.max'_mem candidates hne)).2
  refine ⟨r.val, Nat.lt_succ_iff.mp r.isLt, hr, ?_⟩
  intro s hrs hs
  by_cases hsm : s ≤ m
  · let s' : Fin (m + 1) := ⟨s, Nat.lt_succ_of_le hsm⟩
    have hs'_mem : s' ∈ candidates := by simp [candidates, s', hs]
    have hle : s' ≤ r := Finset.le_max' candidates s' hs'_mem
    exact (not_le_of_gt hrs) hle
  · obtain ⟨rows, cols, hrows, hcols, _⟩ := hs
    have hcard := Fintype.card_le_of_injective rows hrows
    rw [Fintype.card_fin] at hcard
    have hcardC := Fintype.card_le_of_injective cols hcols
    rw [Fintype.card_fin] at hcardC
    omega

private lemma rank_submatrix_le_w51 {K R C R' C' : Type*} [Field K]
    [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (M : Matrix R C K) (rows : R' → R) (cols : C' → C) :
    (M.submatrix rows cols).rank ≤ M.rank := by
  classical
  have hcol : (M.submatrix id cols).rank ≤ M.rank := by
    have hle : (M.submatrix id cols).mulVecLin.range ≤ M.mulVecLin.range := by
      rintro _ ⟨x, rfl⟩
      refine ⟨fun c => ∑ j : C', if cols j = c then x j else 0, ?_⟩
      ext r
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
      change (∑ c : C, M r c * (∑ j : C', if cols j = c then x j else 0)) =
        ∑ j : C', M r (cols j) * x j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [mul_ite]
    simpa only [Matrix.finrank_range_mulVecLin] using Submodule.finrank_mono hle
  have htr_sub : (M.submatrix rows cols).transpose = ((M.submatrix id cols).transpose).submatrix id rows := by
    ext j i; rfl
  calc (M.submatrix rows cols).rank
      = ((M.submatrix rows cols).transpose).rank := (Matrix.rank_transpose _).symm
    _ = (((M.submatrix id cols).transpose).submatrix id rows).rank := by rw [htr_sub]
    _ ≤ ((M.submatrix id cols).transpose).rank := by
          have hle : (((M.submatrix id cols).transpose).submatrix id rows).mulVecLin.range ≤
              ((M.submatrix id cols).transpose).mulVecLin.range := by
            rintro _ ⟨x, rfl⟩
            refine ⟨fun r => ∑ i : R', if rows i = r then x i else 0, ?_⟩
            ext j
            rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
            change (∑ r : R, (M.submatrix id cols).transpose j r *
                (∑ i : R', if rows i = r then x i else 0)) =
              ∑ i : R', (M.submatrix id cols).transpose j (rows i) * x i
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp [mul_ite]
          simpa only [Matrix.finrank_range_mulVecLin] using Submodule.finrank_mono hle
    _ = (M.submatrix id cols).rank := Matrix.rank_transpose _
    _ ≤ M.rank := hcol

private lemma exists_nonzero_minor_of_rank_le {K R C : Type*} [Field K]
    [Fintype R] [Fintype C] (M : Matrix R C K) (s : ℕ) (hs : s ≤ M.rank) :
    NonzeroMinorGen M s := by
  classical
  let rangeM := M.mulVecLin.range
  have hfinM : finrank K rangeM = M.rank := Matrix.finrank_range_mulVecLin M
  let colVecs : C → rangeM := fun c => ⟨M.col c, ⟨Pi.single c 1, by
    ext r
    rw [Matrix.mulVecLin_apply]
    change (M *ᵥ Pi.single c (1 : K)) r = M r c
    simp [mulVec, dotProduct, Pi.single_apply]⟩⟩
  have hspanC : Submodule.span K (Set.range colVecs) = ⊤ := by
    apply top_unique
    rintro ⟨y, ⟨x, rfl⟩⟩ _
    have hsum : (∑ c : C, x c • colVecs c) = ⟨M.mulVecLin x, ⟨x, rfl⟩⟩ := by
      apply Subtype.ext
      ext r
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      change (∑ c : C, x c * M r c) = ∑ c : C, M r c * x c
      refine Finset.sum_congr rfl (fun c _ => mul_comm _ _)
    have hmem : (∑ c : C, x c • colVecs c) ∈ Submodule.span K (Set.range colVecs) :=
      Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))
    rwa [hsum] at hmem
  let b0 := (Module.finBasisOfFinrankEq K rangeM hfinM)
  obtain ⟨bC, hbC⟩ := MMRank.exists_basis_in_spanning_set b0 (Set.range colVecs) hspanC
  have hcol_ex (k : Fin M.rank) : ∃ c : C, colVecs c = bC k := hbC k
  choose cols0 hcols0 using hcol_ex
  let cols : Fin s → C := fun k => cols0 (Fin.castLE hs k)
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    have h1 : bC (Fin.castLE hs a) = bC (Fin.castLE hs b) := by
      rw [← hcols0, ← hcols0]
      exact congrArg colVecs hab
    have h2 : Fin.castLE hs a = Fin.castLE hs b := bC.injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  let Mc : Matrix R (Fin s) K := M.submatrix id cols
  have hMc_li : LinearIndependent K (fun k : Fin s => Mc.col k) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf k
    have hf' : (∑ i : Fin s, f i • bC (Fin.castLE hs i)) = 0 := by
      apply Subtype.ext
      ext r
      have hr := congrFun hf r
      rw [Submodule.coe_zero, ← hr]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hcols0 (Fin.castLE hs i)]
      rfl
    have hzero := bC.linearIndependent
    rw [Fintype.linearIndependent_iff] at hzero
    let g : Fin M.rank → K := fun j => if hj : j.val < s then f ⟨j.val, hj⟩ else 0
    have hsumg : (∑ j : Fin M.rank, g j • bC j) = 0 := by
      rw [← hf']
      have hinj : Function.Injective (Fin.castLE hs) := fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin M.rank => j.val < s)]
      have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin M.rank => ¬ j.val < s), g j • bC j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hnot : ¬ j.val < s := (Finset.mem_filter.mp hj).2
        simp [g, hnot]
      rw [htail, add_zero]
      symm
      refine Finset.sum_bij (fun a _ => Fin.castLE hs a)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun a _ b _ h => hinj h)
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun a _ => by simp [g, a.isLt])
    have hg0 := hzero g hsumg (Fin.castLE hs k)
    simpa [g, k.isLt] using hg0
  have hMc_rk : Mc.rank = s := by
    have hinj : Function.Injective Mc.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hsum : (∑ k : Fin s, x k • Mc.col k) = 0 := by
        ext r
        have hr := congrFun hx r
        rw [Matrix.mulVecLin_apply] at hr
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
          Matrix.col_apply, Pi.zero_apply, mul_comm] using hr
      ext k
      exact (Fintype.linearIndependent_iff.mp hMc_li) x hsum k
    rw [← Matrix.finrank_range_mulVecLin]
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hMct_rk : finrank K Mc.transpose.mulVecLin.range = s := by
    rw [Matrix.finrank_range_mulVecLin]
    rw [Matrix.rank_transpose, hMc_rk]
  let rowVecs : R → Mc.transpose.mulVecLin.range := fun r => ⟨Mc.transpose.col r, ⟨Pi.single r 1, by
    ext k
    rw [Matrix.mulVecLin_apply]
    change (Mc.transpose *ᵥ Pi.single r (1 : K)) k = Mc.transpose k r
    simp [mulVec, dotProduct, Pi.single_apply]⟩⟩
  have hspanR : Submodule.span K (Set.range rowVecs) = ⊤ := by
    apply top_unique
    rintro ⟨y, ⟨x, rfl⟩⟩ _
    have hsum : (∑ r : R, x r • rowVecs r) = ⟨Mc.transpose.mulVecLin x, ⟨x, rfl⟩⟩ := by
      apply Subtype.ext
      ext k
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      change (∑ r : R, x r * Mc.transpose k r) = ∑ r : R, Mc.transpose k r * x r
      refine Finset.sum_congr rfl (fun r _ => mul_comm _ _)
    have hmem : (∑ r : R, x r • rowVecs r) ∈ Submodule.span K (Set.range rowVecs) :=
      Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
    rwa [hsum] at hmem
  obtain ⟨bR, hbR⟩ := MMRank.exists_basis_in_spanning_set
    (Module.finBasisOfFinrankEq K Mc.transpose.mulVecLin.range hMct_rk) (Set.range rowVecs) hspanR
  have hrow_ex (k : Fin s) : ∃ r : R, rowVecs r = bR k := hbR k
  choose rows hrows using hrow_ex
  have hrows_inj : Function.Injective rows := by
    intro a b hab
    have h1 : bR a = bR b := by rw [← hrows, ← hrows, hab]
    exact bR.injective h1
  let subM : Matrix (Fin s) (Fin s) K := M.submatrix rows cols
  have hsub_t_li : LinearIndependent K (fun k : Fin s => subM.transpose.col k) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf k
    have hf' : (∑ i : Fin s, f i • bR i) = 0 := by
      apply Subtype.ext
      ext j
      have hj := congrFun hf j
      rw [Submodule.coe_zero, ← hj]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hrows i]
      rfl
    exact (Fintype.linearIndependent_iff.mp bR.linearIndependent) f hf' k
  have hsub_t_inj : Function.Injective subM.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hsum : (∑ k : Fin s, x k • subM.transpose.col k) = 0 := by
      ext j
      have hj := congrFun hx j
      rw [Matrix.mulVecLin_apply] at hj
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
        Matrix.col_apply, Pi.zero_apply, mul_comm] using hj
    ext k
    exact (Fintype.linearIndependent_iff.mp hsub_t_li) x hsum k
  have hsub_rk : subM.rank = s := by
    rw [← Matrix.rank_transpose]
    rw [← Matrix.finrank_range_mulVecLin]
    rw [LinearMap.finrank_range_of_inj hsub_t_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hunit : IsUnit subM := by
    apply (Matrix.mulVec_surjective_iff_isUnit).mp
    change Function.Surjective subM.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Matrix.finrank_range_mulVecLin]; exact hsub_rk
  have hdet0 : subM.det ≠ 0 := by
    intro hd
    have hdet_u : IsUnit subM.det := (Matrix.isUnit_iff_isUnit_det subM).mp hunit
    rw [hd] at hdet_u
    exact not_isUnit_zero hdet_u
  exact ⟨rows, cols, hrows_inj, hcols_inj, hdet0⟩

/-- Any finite matrix over `MvPolynomial (Fin 3) K` attains constant maximal rank `r`
    on the Zariski-open set where its chosen maximal `r × r` minor evaluates nonzero. -/
theorem polynomial_matrix_rank_constant_of_nonzero_minor {K R C : Type*} [Field K]
    [Fintype R] [Fintype C] (A : Matrix R C (MvPolynomial (Fin 3) K)) :
    ∃ (r : ℕ) (rows : Fin r → R) (cols : Fin r → C),
      Function.Injective rows ∧ Function.Injective cols ∧
      (A.submatrix rows cols).det ≠ 0 ∧
      ∀ η : Fin 3 → K, MvPolynomial.eval η (A.submatrix rows cols).det ≠ 0 →
        (A.map (MvPolynomial.eval η)).rank = r := by
  classical
  obtain ⟨r, _, ⟨rows, cols, hrows, hcols, hdet⟩, hmax⟩ := exists_maximal_nonzero_minor_gen A
  refine ⟨r, rows, cols, hrows, hcols, hdet, fun η hη => ?_⟩
  let ev : MvPolynomial (Fin 3) K →+* K := MvPolynomial.eval₂Hom (RingHom.id K) η
  have hev (p : MvPolynomial (Fin 3) K) : ev p = MvPolynomial.eval η p := rfl
  let M := A.map (MvPolynomial.eval η)
  have hMsub_det : (M.submatrix rows cols).det ≠ 0 := by
    have heq : (M.submatrix rows cols).det = MvPolynomial.eval η (A.submatrix rows cols).det := by
      have hring := (RingHom.map_det ev (A.submatrix rows cols)).symm
      rw [← hev]
      exact hring
    rw [heq]
    exact hη
  have hMsub_unit : IsUnit (M.submatrix rows cols) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hMsub_det)
  have hMsub_rk : (M.submatrix rows cols).rank = r := by
    simpa using Matrix.rank_of_isUnit _ hMsub_unit
  have hle : r ≤ M.rank := by
    rw [← hMsub_rk]
    exact rank_submatrix_le_w51 M rows cols
  have hge : M.rank ≤ r := by
    by_contra! hlt
    have hs : r + 1 ≤ M.rank := hlt
    obtain ⟨rows', cols', hrows', hcols', hdet'⟩ := exists_nonzero_minor_of_rank_le M (r + 1) hs
    have hpoly0 : (A.submatrix rows' cols').det = 0 := by
      by_contra hne
      exact hmax (r + 1) (Nat.lt_succ_self r) ⟨rows', cols', hrows', hcols', hne⟩
    have heval0 : (M.submatrix rows' cols').det = 0 := by
      have heq : (M.submatrix rows' cols').det = MvPolynomial.eval η (A.submatrix rows' cols').det := by
        have hring := (RingHom.map_det ev (A.submatrix rows' cols')).symm
        rw [← hev]
        exact hring
      rw [heq, hpoly0, map_zero]
    exact hdet' heval0
  exact Nat.le_antisymm hge hle

private lemma cramer_polynomial_ker_basis {K R C : Type*} [Field K]
    [Fintype R] [Fintype C] [DecidableEq C]
    (A : Matrix R C (MvPolynomial (Fin 3) K))
    (r : ℕ) (rows : Fin r → R) (cols : Fin r → C)
    (hcols : Function.Injective cols)
    (hmax : ∀ η : Fin 3 → K, MvPolynomial.eval η (A.submatrix rows cols).det ≠ 0 →
      (A.map (MvPolynomial.eval η)).rank = r) :
    let FreeCol := {c : C // c ∉ Set.range cols}
    let P := A.submatrix rows cols
    let wPoly : FreeCol → C → MvPolynomial (Fin 3) K := fun c x =>
      if h : ∃ k : Fin r, cols k = x then
        -(P.adjugate *ᵥ (fun r' => A (rows r') c.val)) (Classical.choose h)
      else if x = c.val then P.det else 0
    ∀ η : Fin 3 → K, MvPolynomial.eval η P.det ≠ 0 →
      Submodule.span K (Set.range (fun c : FreeCol => fun x : C => MvPolynomial.eval η (wPoly c x))) =
        (A.map (MvPolynomial.eval η)).mulVecLin.ker := by
  classical
  intro FreeCol P wPoly η hη
  let ev : MvPolynomial (Fin 3) K →+* K := MvPolynomial.eval₂Hom (RingHom.id K) η
  have hev (p : MvPolynomial (Fin 3) K) : ev p = MvPolynomial.eval η p := rfl
  let M := A.map (MvPolynomial.eval η)
  let Pη : Matrix (Fin r) (Fin r) K := M.submatrix rows cols
  have hPη_det : Pη.det = MvPolynomial.eval η P.det := by
    have hr := (RingHom.map_det ev P).symm
    rw [← hev]
    exact hr
  have hdet0 : Pη.det ≠ 0 := by rw [hPη_det]; exact hη
  have hMrk : M.rank = r := hmax η hη
  have hrow_span : Submodule.span K (Set.range (fun r' : Fin r => M.row (rows r'))) =
      M.vecMulLinear.range := by
    have hle : Submodule.span K (Set.range (fun r' : Fin r => M.row (rows r'))) ≤
        M.vecMulLinear.range := by
      rw [Submodule.span_le]
      rintro _ ⟨r', rfl⟩
      refine ⟨Pi.single (rows r') 1, ?_⟩
      ext c
      simp [vecMul, dotProduct, Pi.single_apply, Matrix.row]
    have hli : LinearIndependent K (fun r' : Fin r => M.row (rows r')) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hP_vec : f ᵥ* Pη = 0 := by
        ext k
        have hk := congrFun hf (cols k)
        simpa only [vecMul, dotProduct, Pη, Matrix.submatrix_apply, Matrix.row_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
      have hP_unit : IsUnit Pη := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet0)
      have hP_inj : Function.Injective Pη.vecMulLinear := by
        intro x y hxy
        have hm := congrArg (fun v => v ᵥ* Pη⁻¹) hxy
        change (x ᵥ* Pη) ᵥ* Pη⁻¹ = (y ᵥ* Pη) ᵥ* Pη⁻¹ at hm
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_unit),
          Matrix.vecMul_one, Matrix.vecMul_one] at hm
        exact hm
      have hz := hP_inj (show Pη.vecMulLinear f = Pη.vecMulLinear 0 by simpa using hP_vec)
      exact congrFun hz
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, Fintype.card_fin, ← MMRank.matrix_rank_eq_finrank_rowRange, hMrk]
  let wVec : FreeCol → C → K := fun c x => MvPolynomial.eval η (wPoly c x)
  have hw_ker : ∀ c : FreeCol, wVec c ∈ M.mulVecLin.ker := by
    intro c
    have hpiv : ∀ r' : Fin r, (M *ᵥ wVec c) (rows r') = 0 := by
      intro r'
      have hw_split : (M *ᵥ wVec c) (rows r') =
          (∑ k : Fin r, M (rows r') (cols k) * wVec c (cols k)) +
            M (rows r') c.val * wVec c c.val := by
        let S : Finset C := insert c.val (Finset.image cols Finset.univ)
        have hsum_all : (∑ x : C, M (rows r') x * wVec c x) =
            ∑ x ∈ S, M (rows r') x * wVec c x := by
          refine (Finset.sum_subset (Finset.subset_univ S) (fun x _ hxS => ?_)).symm
          have hnot_col : ¬ ∃ k : Fin r, cols k = x := by
            rintro ⟨k, rfl⟩
            exact hxS (Finset.mem_insert_of_mem (Finset.mem_image_of_mem cols (Finset.mem_univ k)))
          have hnot_c : x ≠ c.val := fun hc => hxS (hc ▸ Finset.mem_insert_self _ _)
          simp [wVec, wPoly, hnot_col, hnot_c]
        have hc_not_img : c.val ∉ Finset.image cols Finset.univ := by
          intro hm
          rw [Finset.mem_image] at hm
          obtain ⟨k, _, hk⟩ := hm
          exact c.property ⟨k, hk⟩
        rw [show (M *ᵥ wVec c) (rows r') = ∑ x : C, M (rows r') x * wVec c x by rfl,
          hsum_all, Finset.sum_insert hc_not_img,
          Finset.sum_image (fun a _ b _ h => hcols h), add_comm]
      rw [hw_split]
      have hcol_val : ∀ k : Fin r, wVec c (cols k) =
          -((Pη.adjugate *ᵥ (fun s => M (rows s) c.val)) k) := by
        intro k
        have hex : ∃ k' : Fin r, cols k' = cols k := ⟨k, rfl⟩
        have hch : Classical.choose hex = k := hcols (Classical.choose_spec hex)
        simp only [wVec, wPoly, hex, ↓reduceDIte, hch, map_neg]
        have hadj : Pη.adjugate = P.adjugate.map (MvPolynomial.eval η) := by
          exact (RingHom.map_adjugate ev P).symm
        rw [hadj]
        simp [mulVec, dotProduct, M]
      have hc_val : wVec c c.val = Pη.det := by
        have hnot : ¬ ∃ k : Fin r, cols k = c.val := c.property
        simp [wVec, wPoly, hnot, hPη_det]
      have hsum_k : (∑ k : Fin r, M (rows r') (cols k) * wVec c (cols k)) =
          -((Pη * Pη.adjugate) *ᵥ (fun s => M (rows s) c.val)) r' := by
        simp only [hcol_val, mul_neg, Finset.sum_neg_distrib]
        congr 1
        simp only [Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun s _ => ?_))
        simp only [Pη, Matrix.submatrix_apply]
        ring
      rw [hsum_k, hc_val, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm (M (rows r') c.val) Pη.det,
        neg_add_cancel]
    ext r0
    have hr0_mem : M.row r0 ∈ Submodule.span K (Set.range (fun r' : Fin r => M.row (rows r'))) := by
      rw [hrow_span]
      refine ⟨Pi.single r0 1, ?_⟩
      ext c
      simp [vecMul, dotProduct, Pi.single_apply, Matrix.row]
    let f : (C → K) →ₗ[K] K := {
      toFun := fun u => u ⬝ᵥ wVec c
      map_add' := fun u v => add_dotProduct u v (wVec c)
      map_smul' := fun a u => smul_dotProduct a u (wVec c) }
    have hkerf : Submodule.span K (Set.range (fun r' : Fin r => M.row (rows r'))) ≤ f.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨r', rfl⟩
      exact hpiv r'
    exact hkerf hr0_mem
  have hw_li : LinearIndependent K wVec := by
    rw [Fintype.linearIndependent_iff]
    intro a ha c
    have hc_val := congrFun ha c.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_val
    have hsum : (∑ c' : FreeCol, a c' * wVec c' c.val) = a c * Pη.det := by
      rw [Finset.sum_eq_single c]
      · have hnot : ¬ ∃ k : Fin r, cols k = c.val := c.property
        simp [wVec, wPoly, hnot, hPη_det]
      · intro c' _ hc'
        have hnot : ¬ ∃ k : Fin r, cols k = c.val := c.property
        have hne : c.val ≠ c'.val := fun h => hc' (Subtype.ext h.symm)
        simp [wVec, wPoly, hnot, hne]
      · intro hm
        exact (hm (Finset.mem_univ _)).elim
    rw [hsum] at hc_val
    exact (mul_eq_zero.mp hc_val).resolve_right hdet0
  have hle_span : Submodule.span K (Set.range wVec) ≤ M.mulVecLin.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact hw_ker c
  apply Submodule.eq_of_le_of_finrank_eq hle_span
  have hdim_ker : finrank K M.mulVecLin.ker = Fintype.card C - r := by
    have hd := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hd
    rw [Matrix.finrank_range_mulVecLin] at hd
    rw [hMrk] at hd
    omega
  have hdim_free : Fintype.card FreeCol = Fintype.card C - r := by
    let e : C ≃ Fin r ⊕ FreeCol :=
      (Equiv.sumCompl fun j => j ∈ Set.range cols).symm.trans
        (Equiv.sumCongr (Equiv.ofInjective cols hcols).symm (Equiv.refl _))
    have heq := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_fin] at heq
    omega
  rw [finrank_span_eq_card hw_li, hdim_free, hdim_ker]

end PolynomialMatrixRank

section RescalingInvariance

variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-- Rescaling `alg` by invertible scalars `u : I → Kˣ` preserves the dimensions of
    `D`, `M * D`, `Z`, and every `coordinateSection K Z J`. -/
theorem normalized_conductor_finrank_rescale_invariant
    (alg : ExactAlgorithm K P Q S I) (F : Submodule K (Q → K)) (u : I → Kˣ) :
    finrank K (conductor (alg.rescale u).toCoefficients.gamma.range
        ((alg.rescale u).toCoefficients.alphaOn F)) =
      finrank K (conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn F)) ∧
    finrank K (((alg.rescale u).toCoefficients.alphaOn F) *
        conductor (alg.rescale u).toCoefficients.gamma.range
          ((alg.rescale u).toCoefficients.alphaOn F)) =
      finrank K ((alg.toCoefficients.alphaOn F) *
        conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn F)) ∧
    finrank K (conductor ((alg.rescale u).toCoefficients.betaInto F)
        ((alg.rescale u).toCoefficients.alphaOn F)) =
      finrank K (conductor (alg.toCoefficients.betaInto F) (alg.toCoefficients.alphaOn F)) ∧
    ∀ J : Set I,
      finrank K (coordinateSection K
          (conductor ((alg.rescale u).toCoefficients.betaInto F)
            ((alg.rescale u).toCoefficients.alphaOn F)) J) =
        finrank K (coordinateSection K
          (conductor (alg.toCoefficients.betaInto F) (alg.toCoefficients.alphaOn F)) J) := by
  let M := alg.toCoefficients.alphaOn F
  let N := alg.toCoefficients.gamma.range
  let B := alg.toCoefficients.betaInto F
  let M' := (alg.rescale u).toCoefficients.alphaOn F
  let N' := (alg.rescale u).toCoefficients.gamma.range
  let B' := (alg.rescale u).toCoefficients.betaInto F
  have hM' : M' = M.map (coordinateScale (fun i => (u i)⁻¹)).toLinearMap :=
    alg.toCoefficients.alphaOn_rescale u F
  have hN' : N' = N.map (coordinateScale u).toLinearMap :=
    alg.toCoefficients.range_gamma_rescale u
  have hB' : B' = B := rfl
  let su2 : (I → K) ≃ₗ[K] (I → K) := coordinateScale (fun i => u i * u i)
  let su : (I → K) ≃ₗ[K] (I → K) := coordinateScale u
  have hD_map : (conductor N M).map su2.toLinearMap = conductor N' M' := by
    ext d
    constructor
    · rintro ⟨w, hw, rfl⟩
      apply MMRank.mem_conductor.mpr
      intro m' hm'
      rw [hM'] at hm'
      obtain ⟨m, hm, rfl⟩ := hm'
      have hm_w := MMRank.mem_conductor.mp hw m hm
      rw [hN']
      refine ⟨m * w, hm_w, ?_⟩
      ext i
      have hu0 : (u i : K) ≠ 0 := Units.ne_zero (u i)
      dsimp only [su2]
      simp only [LinearEquiv.coe_coe, Pi.mul_apply, coordinateScale_apply, Units.val_mul,
        Units.val_inv_eq_inv_val]
      field_simp [hu0]
      try ring
    · intro hd
      refine ⟨su2.symm d, ?_, su2.apply_symm_apply d⟩
      apply MMRank.mem_conductor.mpr
      intro m hm
      have hm' : (coordinateScale (fun i => (u i)⁻¹)) m ∈ M' := by
        rw [hM']; exact ⟨m, hm, rfl⟩
      have hd' := MMRank.mem_conductor.mp hd _ hm'
      rw [hN'] at hd'
      obtain ⟨n, hn, hnd⟩ := hd'
      have heq : m * su2.symm d = n := by
        ext i
        have hi := congrFun hnd i
        have hu0 : (u i : K) ≠ 0 := Units.ne_zero (u i)
        dsimp only [su2] at hi ⊢
        simp only [LinearEquiv.coe_coe, Pi.mul_apply, coordinateScale_apply,
          coordinateScale_symm_apply, Units.val_mul, Units.val_inv_eq_inv_val] at hi ⊢
        have hni : (u i : K) * n i = (u i : K)⁻¹ * m i * d i := hi
        apply mul_left_cancel₀ hu0
        rw [hni]
        field_simp [hu0]
      rwa [heq]
  have hE_map : (M * conductor N M).map su.toLinearMap = M' * conductor N' M' := by
    rw [← hD_map]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
      intro m hm w hw
      change su (m * w) ∈ M' * (conductor N M).map su2.toLinearMap
      have hm' : coordinateScale (fun i => (u i)⁻¹) m ∈ M' := by
        rw [hM']; exact ⟨m, hm, rfl⟩
      have hw' : su2 w ∈ (conductor N M).map su2.toLinearMap := ⟨w, hw, rfl⟩
      have heq : su (m * w) = coordinateScale (fun i => (u i)⁻¹) m * su2 w := by
        ext i
        have hu0 : (u i : K) ≠ 0 := Units.ne_zero (u i)
        dsimp only [su, su2]
        simp only [Pi.mul_apply, coordinateScale_apply, Units.val_mul,
          Units.val_inv_eq_inv_val]
        field_simp [hu0]
        try ring
      rw [heq]
      exact Submodule.mul_mem_mul hm' hw'
    · rw [Submodule.mul_le]
      rintro m' hm' d' ⟨w, hw, rfl⟩
      rw [hM'] at hm'
      obtain ⟨m, hm, rfl⟩ := hm'
      refine ⟨m * w, Submodule.mul_mem_mul hm hw, ?_⟩
      ext i
      have hu0 : (u i : K) ≠ 0 := Units.ne_zero (u i)
      dsimp only [su, su2]
      simp only [LinearEquiv.coe_coe, Pi.mul_apply, coordinateScale_apply, Units.val_mul,
        Units.val_inv_eq_inv_val]
      field_simp [hu0]
      try ring
  have hZ_map : (conductor B M).map su.toLinearMap = conductor B' M' := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      apply MMRank.mem_conductor.mpr
      intro m' hm'
      rw [hM'] at hm'
      obtain ⟨m, hm, rfl⟩ := hm'
      have heq : (coordinateScale (fun i => (u i)⁻¹)).toLinearMap m * su.toLinearMap w = m * w := by
        ext i
        have hu0 : (u i : K) ≠ 0 := Units.ne_zero (u i)
        dsimp only [su]
        simp only [LinearEquiv.coe_coe, Pi.mul_apply, coordinateScale_apply, Units.val_inv_eq_inv_val]
        calc ((u i : K)⁻¹ * m i) * ((u i : K) * w i)
            = ((u i : K)⁻¹ * (u i : K)) * (m i * w i) := by ring
          _ = m i * w i := by rw [inv_mul_cancel₀ hu0, one_mul]
      rw [hB']
      change (coordinateScale (fun i => (u i)⁻¹)).toLinearMap m * su.toLinearMap w ∈ B
      rw [heq]
      exact MMRank.mem_conductor.mp hw m hm
    · intro hz
      refine ⟨su.symm z, ?_, su.apply_symm_apply z⟩
      apply MMRank.mem_conductor.mpr
      intro m hm
      have hm' : coordinateScale (fun i => (u i)⁻¹) m ∈ M' := by
        rw [hM']; exact ⟨m, hm, rfl⟩
      have hz' := MMRank.mem_conductor.mp hz _ hm'
      have heq : m * su.symm z = coordinateScale (fun i => (u i)⁻¹) m * z := by
        ext i
        simp only [Pi.mul_apply, coordinateScale_apply, coordinateScale_symm_apply, su,
          Units.val_inv_eq_inv_val]
        ring
      rwa [heq]
  have hZJ_map (J : Set I) :
      (coordinateSection K (conductor B M) J).map su.toLinearMap =
        coordinateSection K (conductor B' M') J := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp only [SetLike.mem_coe, mem_coordinateSection] at hw ⊢
      refine ⟨hZ_map ▸ ⟨w, hw.1, rfl⟩, fun i hi => ?_⟩
      simp [su, coordinateScale, hw.2 i hi]
    · intro hz
      rw [mem_coordinateSection] at hz
      have hwZ : su.symm z ∈ conductor B M := by
        have hmem : z ∈ (conductor B M).map su.toLinearMap := hZ_map ▸ hz.1
        obtain ⟨w, hw, hzw⟩ := hmem
        simpa [← hzw] using hw
      refine ⟨su.symm z, mem_coordinateSection.mpr ⟨hwZ, fun i hi => ?_⟩, su.apply_symm_apply z⟩
      simp [su, coordinateScale, hz.2 i hi]
  refine ⟨?_, ?_, ?_, fun J => ?_⟩
  · rw [← hD_map, LinearEquiv.finrank_map_eq]
  · rw [← hE_map, LinearEquiv.finrank_map_eq]
  · rw [← hZ_map, LinearEquiv.finrank_map_eq]
  · rw [← hZJ_map J, LinearEquiv.finrank_map_eq]

end RescalingInvariance

section CommonOpenSet

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

private lemma exists_u0_all_dot_U_ne_zero
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hn : alg.toCoefficients.NonzeroTerms) :
    ∃ u₀ : Fin 3 → K, ∀ i : I, u₀ ᵥ* alg.U i ≠ 0 := by
  classical
  let f : I → MvPolynomial (Fin 3) K := fun i =>
    let q₀ : Fin 3 := Classical.choose (show ∃ q : Fin 3, alg.U i *ᵥ Pi.single q 1 ≠ 0 by
      by_contra! h0
      apply (hn i).1
      ext p q
      have hp := congrFun (h0 q) p
      simpa [mulVec, dotProduct, Pi.single_apply] using hp)
    ∑ p : Fin 3, MvPolynomial.C (alg.U i p q₀) * MvPolynomial.X p
  have hf : ∀ i, f i ≠ 0 := by
    intro i hz
    let q₀ := Classical.choose (show ∃ q : Fin 3, alg.U i *ᵥ Pi.single q 1 ≠ 0 by
      by_contra! h0
      apply (hn i).1
      ext p q
      have hp := congrFun (h0 q) p
      simpa [mulVec, dotProduct, Pi.single_apply] using hp)
    have hspec := Classical.choose_spec (show ∃ q : Fin 3, alg.U i *ᵥ Pi.single q 1 ≠ 0 by
      by_contra! h0
      apply (hn i).1
      ext p q
      have hp := congrFun (h0 q) p
      simpa [mulVec, dotProduct, Pi.single_apply] using hp)
    apply hspec
    ext p
    have hp := congrArg (MvPolynomial.eval (Pi.single p (1 : K))) hz
    simp only [f, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, map_zero] at hp
    simpa [mulVec, dotProduct, Pi.single_apply] using hp
  obtain ⟨u₀, hu₀⟩ := MMRank.exists_eval_all_ne_zero f hf
  refine ⟨u₀, fun i hz => hu₀ i ?_⟩
  simp only [f, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hcol := congrFun hz (Classical.choose (show ∃ q : Fin 3, alg.U i *ᵥ Pi.single q 1 ≠ 0 by
    by_contra! h0
    apply (hn i).1
    ext p q
    have hp := congrFun (h0 q) p
    simpa [mulVec, dotProduct, Pi.single_apply] using hp))
  simpa [vecMul, dotProduct, mul_comm] using hcol

/-- Common Zariski-open observation set theorem on any exact length-21 algorithm
    over `[Field K] [Infinite K]` (`: (2 : K) ≠ 0`):
    produces ONE nonzero polynomial `P : MvPolynomial (Fin 3) K` (`∃ η₀, P.eval η₀ ≠ 0`)
    such that for EVERY `η` with `P.eval η ≠ 0`, the canonical `η`-normalized algorithm
    `alg.rescale (u_η)` satisfies `NormalizedHyperplaneCore`, `SquareFullOnEachSupport`,
    constant conductor triple `(d_gen, e_gen, z_gen)` with `e_gen ≤ 5`, and constant
    section dimensions `zJ_gen J` across the entire open set `{η | P.eval η ≠ 0}`. -/
private noncomputable def mPolyW51 {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (v : Fin 3 → K) (i : I) : MvPolynomial (Fin 3) K :=
  ∑ q : Fin 3, MvPolynomial.C ((v ᵥ* alg.U i) q) * MvPolynomial.X q

private lemma mPolyW51_eval {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (v : Fin 3 → K) (i : I) (η : Fin 3 → K) :
    MvPolynomial.eval η (mPolyW51 alg v i) = v ⬝ᵥ (alg.U i *ᵥ η) := by
  simp only [mPolyW51, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.dotProduct_mulVec]
  rfl

private noncomputable def v1PolyW51 (K : Type*) [Field K] : Fin 3 → MvPolynomial (Fin 3) K :=
  ![-(MvPolynomial.X 1), MvPolynomial.X 0, 0]

private noncomputable def v2PolyW51 (K : Type*) [Field K] : Fin 3 → MvPolynomial (Fin 3) K :=
  ![-(MvPolynomial.X 2), 0, MvPolynomial.X 0]

private noncomputable def bPolyW51 {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (p : Fin 3) (s : Fin 2) (i : I) : MvPolynomial (Fin 3) K :=
  if s = 0 then ∑ q : Fin 3, MvPolynomial.C (alg.V i q p) * v1PolyW51 K q
  else ∑ q : Fin 3, MvPolynomial.C (alg.V i q p) * v2PolyW51 K q

private noncomputable def matZW51 {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) :
    Matrix (Fin 3 × I) (I ⊕ (Fin 3 × Fin 3 × Fin 2)) (MvPolynomial (Fin 3) K) :=
  fun ai col => match col with
  | Sum.inl j => if ai.2 = j then mPolyW51 alg (Pi.single ai.1 1) ai.2 else 0
  | Sum.inr (a, p, s) => if ai.1 = a then -(bPolyW51 alg p s ai.2) else 0

private noncomputable def matZJW51 {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (J : Finset I) :
    Matrix ((Fin 3 × I) ⊕ I) (I ⊕ (Fin 3 × Fin 3 × Fin 2)) (MvPolynomial (Fin 3) K) :=
  fun row col => match row with
  | Sum.inl ai => matZW51 alg ai col
  | Sum.inr k => match col with
    | Sum.inl j => if k ∉ J ∧ j = k then 1 else 0
    | Sum.inr _ => 0

private lemma raw_M_span_w51 {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Fin 3 → K) (hη : η ≠ 0) :
    let F := coordinateHyperplane η
    (∀ a : Fin 3, (fun i => (Pi.single a 1) ⬝ᵥ (alg.U i *ᵥ η)) ∈ alg.toCoefficients.alphaOn F) ∧
    (∀ m ∈ alg.toCoefficients.alphaOn F,
      ∃ c : Fin 3 → K, m = ∑ a : Fin 3, c a • (fun i => (Pi.single a 1) ⬝ᵥ (alg.U i *ᵥ η))) := by
  intro F
  refine ⟨fun a => ?_, fun m ⟨A, hA, hm⟩ => ?_⟩
  · refine ⟨(hyperplaneInput η (Pi.single a 1)).val, (hyperplaneInput η (Pi.single a 1)).property, ?_⟩
    ext i
    exact Coefficients.alpha_hyperplaneInput_apply alg.toCoefficients η (Pi.single a 1) i
  · obtain ⟨uA, huA⟩ := hyperplaneInput_surjective η hη ⟨A, hA⟩
    refine ⟨uA, ?_⟩
    have huA' : A = (hyperplaneInput η uA).val := congrArg Subtype.val huA.symm
    ext i
    rw [← hm, huA', Coefficients.alpha_hyperplaneInput_apply]
    have hu_exp : uA = ∑ a : Fin 3, uA a • Pi.single a (1 : K) := by
      ext p; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu_exp, sum_dotProduct]
    simp [smul_dotProduct, Finset.sum_apply]

private lemma raw_D_E_dim_w51 {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (bNorth : Basis (Fin (finrank K (coordinateOrthogonal alg.toCoefficients.gamma.range)))
      K (coordinateOrthogonal alg.toCoefficients.gamma.range))
    (MatD : Matrix (Fin 3 × Fin (finrank K (coordinateOrthogonal alg.toCoefficients.gamma.range)))
      I (MvPolynomial (Fin 3) K))
    (hMatD : MatD = fun ak i => MvPolynomial.C ((bNorth ak.2).val i) * mPolyW51 alg (Pi.single ak.1 1) i)
    (rD : ℕ) (rowsD : Fin rD → Fin 3 × Fin (finrank K (coordinateOrthogonal alg.toCoefficients.gamma.range)))
    (colsD : Fin rD → I) (hcolsD : Function.Injective colsD)
    (hrankD : ∀ η : Fin 3 → K, MvPolynomial.eval η (MatD.submatrix rowsD colsD).det ≠ 0 →
      (MatD.map (MvPolynomial.eval η)).rank = rD)
    (wDPoly : {c : I // c ∉ Set.range colsD} → I → MvPolynomial (Fin 3) K)
    (hwDPoly : wDPoly = fun c i =>
      if h : ∃ k : Fin rD, colsD k = i then
        -((MatD.submatrix rowsD colsD).adjugate *ᵥ (fun r' => MatD (rowsD r') c.val)) (Classical.choose h)
      else if i = c.val then (MatD.submatrix rowsD colsD).det else 0)
    (MatE : Matrix (Fin 3 × {c : I // c ∉ Set.range colsD}) I (MvPolynomial (Fin 3) K))
    (hMatE : MatE = fun ac i => mPolyW51 alg (Pi.single ac.1 1) i * wDPoly ac.2 i)
    (rE : ℕ) (rowsE : Fin rE → Fin 3 × {c : I // c ∉ Set.range colsD}) (colsE : Fin rE → I)
    (hrankE : ∀ η : Fin 3 → K, MvPolynomial.eval η (MatE.submatrix rowsE colsE).det ≠ 0 →
      (MatE.map (MvPolynomial.eval η)).rank = rE)
    (η : Fin 3 → K) (hη : η ≠ 0)
    (hD_det_ne : MvPolynomial.eval η (MatD.submatrix rowsD colsD).det ≠ 0)
    (hE_det_ne : MvPolynomial.eval η (MatE.submatrix rowsE colsE).det ≠ 0) :
    let F := coordinateHyperplane η
    let N := alg.toCoefficients.gamma.range
    let M := alg.toCoefficients.alphaOn F
    finrank K (conductor N M) = Fintype.card I - rD ∧ finrank K (M * conductor N M) = rE := by
  classical
  intro F N M
  obtain ⟨hMraw_mem, hMraw_span⟩ := raw_M_span_w51 alg η hη
  let North := coordinateOrthogonal N
  let M_D := MatD.map (MvPolynomial.eval η)
  have hMD_entry (a : Fin 3) (k : Fin (finrank K North)) (i : I) :
      M_D (a, k) i = (bNorth k).val i * (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) := by
    dsimp only [M_D]
    rw [Matrix.map_apply, hMatD, map_mul, MvPolynomial.eval_C, mPolyW51_eval]
  have hD_ker : conductor N M = M_D.mulVecLin.ker := by
    ext w
    constructor
    · intro hw
      ext ak
      have hmem := MMRank.mem_conductor.mp hw _ (hMraw_mem ak.1)
      have horth := (bNorth ak.2).property
      have heq : (M_D *ᵥ w) ak =
          (bNorth ak.2).val ⬝ᵥ ((fun i => Pi.single ak.1 1 ⬝ᵥ (alg.U i *ᵥ η)) * w) := by
        simp only [mulVec, dotProduct, hMD_entry ak.1 ak.2, Pi.mul_apply]
        refine Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
      rw [Matrix.mulVecLin_apply, heq, dotProduct_comm]
      exact horth _ hmem
    · intro hw
      apply MMRank.mem_conductor.mpr
      intro m hm
      obtain ⟨c, rfl⟩ := hMraw_span m hm
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ (fun a _ => ?_)
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      have hmem_orth : (fun i => Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * w ∈
          coordinateOrthogonal North := by
        intro x hx
        have hx_span : x ∈ Submodule.span K (Set.range (fun k => (bNorth k).val)) := by
          let x' : North := ⟨x, hx⟩
          have hsum : (∑ k, bNorth.repr x' k • (bNorth k).val) = x := by
            have hr := congrArg Subtype.val (bNorth.sum_repr x')
            simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hr
          rw [← hsum]
          exact Submodule.sum_mem _ (fun k _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
        let fx : (I → K) →ₗ[K] K := {
          toFun := fun y => y ⬝ᵥ ((fun i => Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * w)
          map_add' := fun u v => add_dotProduct u v _
          map_smul' := fun r u => smul_dotProduct r u _ }
        have hker_le : Submodule.span K (Set.range (fun k => (bNorth k).val)) ≤ fx.ker := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          change (bNorth k).val ⬝ᵥ ((fun i => Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * w) = 0
          have hk := congrFun hw (a, k)
          rw [Matrix.mulVecLin_apply] at hk
          change (∑ i : I, M_D (a, k) i * w i) = 0 at hk
          simp only [hMD_entry a k] at hk
          rw [← hk]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Pi.mul_apply]
          ring
        exact hker_le hx_span
      rwa [coordinateOrthogonal_involutive] at hmem_orth
  have hD_rk : M_D.rank = rD := hrankD η hD_det_ne
  have hD_dim : finrank K (conductor N M) = Fintype.card I - rD := by
    rw [hD_ker]
    have hd := M_D.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hd
    rw [Matrix.finrank_range_mulVecLin] at hd
    rw [hD_rk] at hd
    omega
  let FreeD := {c : I // c ∉ Set.range colsD}
  let M_E := MatE.map (MvPolynomial.eval η)
  have hME_entry (a : Fin 3) (c : FreeD) (i : I) :
      M_E (a, c) i = (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * MvPolynomial.eval η (wDPoly c i) := by
    dsimp only [M_E]
    rw [Matrix.map_apply, hMatE, map_mul, mPolyW51_eval]
  have hD_cramer := cramer_polynomial_ker_basis MatD rD rowsD colsD hcolsD hrankD η hD_det_ne
  have hE_eq : M * conductor N M = M_E.vecMulLinear.range := by
    have hD_eq' : conductor N M =
        Submodule.span K (Set.range (fun c : FreeD => fun i : I =>
          MvPolynomial.eval η (wDPoly c i))) := by
      rw [hD_ker, ← hD_cramer, hwDPoly]
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm w hw
      obtain ⟨a_c, rfl⟩ := hMraw_span m hm
      rw [hD_eq'] at hw
      have hmem_gen : ∀ a : Fin 3, ∀ c : FreeD,
          (fun i => (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * MvPolynomial.eval η (wDPoly c i)) ∈
            M_E.vecMulLinear.range := by
        intro a c
        refine ⟨Pi.single (a, c) 1, ?_⟩
        ext i
        simp [vecMul, dotProduct, Pi.single_apply, hME_entry]
      have hw_comb : ∀ w' ∈ Submodule.span K (Set.range (fun c : FreeD => fun i : I =>
            MvPolynomial.eval η (wDPoly c i))),
          ∀ a : Fin 3,
            ((fun i => Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * w') ∈ M_E.vecMulLinear.range := by
        intro w' hw' a
        induction hw' using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨c, rfl⟩ := hx
          exact hmem_gen a c
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
        | smul k x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ (fun a _ => ?_)
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (hw_comb w hw a)
    · rintro _ ⟨v, rfl⟩
      have hsum : M_E.vecMulLinear v = ∑ ac : Fin 3 × FreeD, v ac •
          ((fun i => Pi.single ac.1 1 ⬝ᵥ (alg.U i *ᵥ η)) *
            (fun i => MvPolynomial.eval η (wDPoly ac.2 i))) := by
        ext i
        change (∑ ac : Fin 3 × FreeD, v ac * M_E ac i) =
          (∑ ac : Fin 3 × FreeD, v ac • ((fun i => Pi.single ac.1 1 ⬝ᵥ (alg.U i *ᵥ η)) *
            (fun i => MvPolynomial.eval η (wDPoly ac.2 i)))) i
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl (fun ac _ => ?_)
        rw [hME_entry ac.1 ac.2 i]
      rw [hsum]
      refine Submodule.sum_mem _ (fun ac _ => Submodule.smul_mem _ _ ?_)
      refine Submodule.mul_mem_mul (hMraw_mem ac.1) ?_
      rw [hD_eq']
      exact Submodule.subset_span ⟨ac.2, rfl⟩
  have hE_dim : finrank K (M * conductor N M) = rE := by
    rw [hE_eq]
    rw [← MMRank.matrix_rank_eq_finrank_rowRange]
    exact hrankE η hE_det_ne
  exact ⟨hD_dim, hE_dim⟩

private lemma raw_Z_ZJ_dim_w51 {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (rZ : ℕ) (rowsZ : Fin rZ → Fin 3 × I) (colsZ : Fin rZ → I ⊕ (Fin 3 × Fin 3 × Fin 2))
    (hrankZ : ∀ η : Fin 3 → K, MvPolynomial.eval η ((matZW51 alg).submatrix rowsZ colsZ).det ≠ 0 →
      ((matZW51 alg).map (MvPolynomial.eval η)).rank = rZ)
    (rZJ : Finset I → ℕ)
    (rowsZJ : ∀ J : Finset I, Fin (rZJ J) → (Fin 3 × I) ⊕ I)
    (colsZJ : ∀ J : Finset I, Fin (rZJ J) → I ⊕ (Fin 3 × Fin 3 × Fin 2))
    (hrankZJ : ∀ J : Finset I, ∀ η : Fin 3 → K,
      MvPolynomial.eval η ((matZJW51 alg J).submatrix (rowsZJ J) (colsZJ J)).det ≠ 0 →
      ((matZJW51 alg J).map (MvPolynomial.eval η)).rank = rZJ J)
    (η : Fin 3 → K) (hη : η ≠ 0) (hη0_ne : η 0 ≠ 0)
    (hZ_det_ne : MvPolynomial.eval η ((matZW51 alg).submatrix rowsZ colsZ).det ≠ 0)
    (hZJ_det_ne : ∀ J : Finset I,
      MvPolynomial.eval η ((matZJW51 alg J).submatrix (rowsZJ J) (colsZJ J)).det ≠ 0) :
    let F := coordinateHyperplane η
    let Z := conductor (alg.toCoefficients.betaInto F) (alg.toCoefficients.alphaOn F)
    finrank K Z = Fintype.card I + 18 - rZ ∧
      ∀ J : Set I, finrank K (coordinateSection K Z J) = Fintype.card I + 18 - rZJ J.toFinset := by
  classical
  intro F Z
  obtain ⟨hMraw_mem, hMraw_span⟩ := raw_M_span_w51 alg η hη
  let v1 : Fin 3 → K := ![-(η 1), η 0, 0]
  let v2 : Fin 3 → K := ![-(η 2), 0, η 0]
  have hv1_mem : v1 ∈ F := by
    change η ⬝ᵥ v1 = 0
    simp [v1, dotProduct, Fin.sum_univ_three]
    ring
  have hv2_mem : v2 ∈ F := by
    change η ⬝ᵥ v2 = 0
    simp [v2, dotProduct, Fin.sum_univ_three]
    ring
  have hv12_li : LinearIndependent K ![v1, v2] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have h1 := congrFun hf 1
    have h2 := congrFun hf 2
    simp [v1, v2] at h1 h2
    fin_cases i
    · exact h1.resolve_right hη0_ne
    · exact h2.resolve_right hη0_ne
  let Bmat (p : Fin 3) (s : Fin 2) : Matrix (Fin 3) (Fin 3) K :=
    fun p' q => if p' = p then (if s = 0 then v1 q else v2 q) else 0
  have hBmat_mem (p : Fin 3) (s : Fin 2) : Bmat p s ∈ matricesInto (S := Fin 3) F := by
    rw [mem_matricesInto, range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨p', rfl⟩
    change Bmat p s p' ∈ F
    by_cases hp' : p' = p
    · by_cases hs : s = 0
      · have hrow_eq : Bmat p s p' = v1 := by ext q; simp [Bmat, hp', hs]
        rw [hrow_eq]; exact hv1_mem
      · have hrow_eq : Bmat p s p' = v2 := by ext q; simp [Bmat, hp', hs]
        rw [hrow_eq]; exact hv2_mem
    · have hrow_eq : Bmat p s p' = 0 := by ext q; simp [Bmat, hp']
      rw [hrow_eq]; exact F.zero_mem
  have hBmat_li : LinearIndependent K (fun ps : Fin 3 × Fin 2 =>
      alg.toCoefficients.beta (Bmat ps.1 ps.2)) := by
    have hB_li : LinearIndependent K (fun ps : Fin 3 × Fin 2 => Bmat ps.1 ps.2) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf ps
      have hrow : (f (ps.1, 0) • v1 + f (ps.1, 1) • v2) = 0 := by
        ext q
        have hq := congrFun (congrFun hf ps.1) q
        have hsum : (∑ ps' : Fin 3 × Fin 2, f ps' * Bmat ps'.1 ps'.2 ps.1 q) =
            f (ps.1, 0) * v1 q + f (ps.1, 1) * v2 q := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single ps.1]
          · simp [Bmat]
          · intro p' _ hp'; simp [Bmat, hp'.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp only [Matrix.sum_apply, smul_eq_mul,
          Matrix.smul_apply, Matrix.zero_apply, hsum] at hq
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hq
      have hli := (Fintype.linearIndependent_iff.mp hv12_li) ![f (ps.1, 0), f (ps.1, 1)]
        (by simpa [Fin.sum_univ_two] using hrow)
      rcases ps with ⟨p0, s0⟩
      fin_cases s0
      · exact hli 0
      · exact hli 1
    exact hB_li.map' alg.toCoefficients.beta (LinearMap.ker_eq_bot.mpr alg.beta_injective)
  have hF_dim2 : finrank K F = 2 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    change finrank K F + 1 = Fintype.card (Fin 3) at hh
    rw [Fintype.card_fin] at hh
    omega
  have hbeta_span : Submodule.span K (Set.range (fun ps : Fin 3 × Fin 2 =>
      alg.toCoefficients.beta (Bmat ps.1 ps.2))) = alg.toCoefficients.betaInto F := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨ps, rfl⟩
      exact ⟨Bmat ps.1 ps.2, hBmat_mem ps.1 ps.2, rfl⟩
    · rw [finrank_span_eq_card hBmat_li, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        alg.finrank_betaInto F, Fintype.card_fin, hF_dim2]
  have hbPoly_eval (p : Fin 3) (s : Fin 2) (i : I) :
      MvPolynomial.eval η (bPolyW51 alg p s i) = alg.toCoefficients.beta (Bmat p s) i := by
    change MvPolynomial.eval η (bPolyW51 alg p s i) = Matrix.trace (alg.V i * Bmat p s)
    have htr : Matrix.trace (alg.V i * Bmat p s) =
        ∑ q : Fin 3, alg.V i q p * (if s = 0 then v1 q else v2 q) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_eq_single p]
      · simp [Bmat]
      · intro p' _ hp'; simp [Bmat, hp']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [htr]
    fin_cases s
    · simp [bPolyW51, v1PolyW51, v1, Fin.sum_univ_three]
    · simp [bPolyW51, v2PolyW51, v2, Fin.sum_univ_three]
  let M_Z := (matZW51 alg).map (MvPolynomial.eval η)
  have hMZ_ker_iff (x : I ⊕ (Fin 3 × Fin 3 × Fin 2) → K) :
      x ∈ M_Z.mulVecLin.ker ↔
        ∀ a : Fin 3, (fun i => (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * x (Sum.inl i)) =
          ∑ ps : Fin 3 × Fin 2, x (Sum.inr (a, ps)) • alg.toCoefficients.beta (Bmat ps.1 ps.2) := by
    have hlhs_eq (a : Fin 3) (i : I) : (M_Z *ᵥ x) (a, i) =
        (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * x (Sum.inl i) -
          ∑ ps : Fin 3 × Fin 2, x (Sum.inr (a, ps)) * alg.toCoefficients.beta (Bmat ps.1 ps.2) i := by
      simp only [M_Z, Matrix.map_apply, mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, matZW51]
      have hL : (∑ j : I, MvPolynomial.eval η (if i = j then mPolyW51 alg (Pi.single a 1) i else 0) *
          x (Sum.inl j)) = (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * x (Sum.inl i) := by
        rw [Finset.sum_eq_single i]
        · simp [mPolyW51_eval]
        · intro j _ hj; simp [hj.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hR : (∑ a' : Fin 3, ∑ p : Fin 3, ∑ s : Fin 2,
          MvPolynomial.eval η (if a = a' then -(bPolyW51 alg p s i) else 0) *
            x (Sum.inr (a', p, s))) =
          -(∑ ps : Fin 3 × Fin 2,
            x (Sum.inr (a, ps)) * alg.toCoefficients.beta (Bmat ps.1 ps.2) i) := by
        rw [Finset.sum_eq_single a]
        · simp only [ite_true, map_neg, hbPoly_eval, neg_mul, Finset.sum_neg_distrib,
            Fintype.sum_prod_type]
          congr 1
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun s _ => mul_comm _ _))
        · intro a' _ ha'
          simp [ha'.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hL, hR, Fintype.sum_prod_type]
      simp only [dotProduct, mulVec]
      ring
    constructor
    · intro hx a
      ext i
      rw [LinearMap.mem_ker] at hx
      have hai := congrFun hx (a, i)
      simp only [Matrix.mulVecLin_apply, hlhs_eq, Pi.zero_apply, sub_eq_zero] at hai
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hai
    · intro h
      ext a_i
      rcases a_i with ⟨a, i⟩
      have hai := congrFun (h a) i
      simp only [Matrix.mulVecLin_apply, hlhs_eq, Pi.zero_apply, sub_eq_zero]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hai
  let projZ : M_Z.mulVecLin.ker →ₗ[K] (I → K) := {
    toFun := fun x i => x.val (Sum.inl i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hprojZ_inj : Function.Injective projZ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ hzx
    apply Subtype.ext
    ext col
    rcases col with i | ⟨a, p, s⟩
    · exact congrFun hzx i
    · have hzero := (hMZ_ker_iff x).mp hx a
      have hlhs0 : (fun i => (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * x (Sum.inl i)) = 0 := by
        ext i
        have hzi : x (Sum.inl i) = 0 := congrFun hzx i
        simp [hzi]
      rw [hlhs0] at hzero
      exact ((Fintype.linearIndependent_iff.mp hBmat_li)
        (fun ps => x (Sum.inr (a, ps))) hzero.symm (p, s))
  have hprojZ_range : projZ.range = Z := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      apply MMRank.mem_conductor.mpr
      intro m hm
      obtain ⟨c, rfl⟩ := hMraw_span m hm
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ (fun a _ => ?_)
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      have hx' : (fun i => (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * projZ ⟨x, hx⟩ i) =
          ∑ ps : Fin 3 × Fin 2, x (Sum.inr (a, ps)) • alg.toCoefficients.beta (Bmat ps.1 ps.2) :=
        (hMZ_ker_iff x).mp hx a
      have hprod : (fun i => Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * projZ ⟨x, hx⟩ =
          fun i => (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * projZ ⟨x, hx⟩ i := rfl
      rw [hprod, hx', ← hbeta_span]
      exact Submodule.sum_mem _ (fun ps _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨ps, rfl⟩))
    · intro z hz
      have hex : ∀ a : Fin 3, ∃ c : Fin 3 × Fin 2 → K,
          (fun i => (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * z i) =
            ∑ ps : Fin 3 × Fin 2, c ps • alg.toCoefficients.beta (Bmat ps.1 ps.2) := by
        intro a
        have hmem : (fun i => (Pi.single a 1 ⬝ᵥ (alg.U i *ᵥ η)) * z i) ∈
            Submodule.span K (Set.range (fun ps : Fin 3 × Fin 2 =>
              alg.toCoefficients.beta (Bmat ps.1 ps.2))) := by
          rw [hbeta_span]
          exact MMRank.mem_conductor.mp hz _ (hMraw_mem a)
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        exact ⟨c, hc.symm⟩
      choose c hc using hex
      let x : I ⊕ (Fin 3 × Fin 3 × Fin 2) → K := Sum.elim z (fun aps => c aps.1 aps.2)
      have hx : x ∈ M_Z.mulVecLin.ker := (hMZ_ker_iff x).mpr (fun a => hc a)
      exact ⟨⟨x, hx⟩, rfl⟩
  have hZ_dim : finrank K Z = Fintype.card I + 18 - rZ := by
    rw [← hprojZ_range, LinearMap.finrank_range_of_inj hprojZ_inj]
    have hd := M_Z.mulVecLin.finrank_range_add_finrank_ker
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin] at hd
    rw [Matrix.finrank_range_mulVecLin] at hd
    rw [hrankZ η hZ_det_ne] at hd
    omega
  refine ⟨hZ_dim, fun J => ?_⟩
  let Jf := J.toFinset
  let M_ZJ := (matZJW51 alg Jf).map (MvPolynomial.eval η)
  have hMZJ_ker_iff (x : I ⊕ (Fin 3 × Fin 3 × Fin 2) → K) :
      x ∈ M_ZJ.mulVecLin.ker ↔ x ∈ M_Z.mulVecLin.ker ∧ ∀ k ∉ Jf, x (Sum.inl k) = 0 := by
    constructor
    · intro hx
      refine ⟨?_, fun k hk => ?_⟩
      · ext ai
        have hai := congrFun hx (Sum.inl ai)
        simpa [M_ZJ, M_Z, matZJW51, Matrix.mulVecLin_apply, mulVec, dotProduct] using hai
      · have hk0 := congrFun hx (Sum.inr k)
        rw [Matrix.mulVecLin_apply] at hk0
        change (∑ col : I ⊕ (Fin 3 × Fin 3 × Fin 2), M_ZJ (Sum.inr k) col * x col) = 0 at hk0
        rw [Fintype.sum_sum_type] at hk0
        have hsumR : (∑ aps : Fin 3 × Fin 3 × Fin 2, M_ZJ (Sum.inr k) (Sum.inr aps) *
            x (Sum.inr aps)) = 0 := by
          simp [M_ZJ, matZJW51]
        have hsumL : (∑ j : I, M_ZJ (Sum.inr k) (Sum.inl j) * x (Sum.inl j)) =
            x (Sum.inl k) := by
          rw [Finset.sum_eq_single k]
          · simp [M_ZJ, matZJW51, hk]
          · intro j _ hj; simp [M_ZJ, matZJW51, hj]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsumL, hsumR, add_zero] at hk0
        exact hk0
    · rintro ⟨hxZ, hxk⟩
      ext row
      rw [Matrix.mulVecLin_apply]
      rcases row with ai | k
      · have hai := congrFun hxZ ai
        simpa [M_ZJ, M_Z, matZJW51, Matrix.mulVecLin_apply, mulVec, dotProduct] using hai
      · change (∑ col : I ⊕ (Fin 3 × Fin 3 × Fin 2), M_ZJ (Sum.inr k) col * x col) = 0
        rw [Fintype.sum_sum_type]
        have hsumR : (∑ aps : Fin 3 × Fin 3 × Fin 2, M_ZJ (Sum.inr k) (Sum.inr aps) *
            x (Sum.inr aps)) = 0 := by
          simp [M_ZJ, matZJW51]
        have hsumL : (∑ j : I, M_ZJ (Sum.inr k) (Sum.inl j) * x (Sum.inl j)) =
            if k ∈ Jf then 0 else x (Sum.inl k) := by
          by_cases hk : k ∈ Jf
          · simp [M_ZJ, matZJW51, hk]
          · rw [ite_eq_right_iff.mpr (fun h => (hk h).elim), Finset.sum_eq_single k]
            · simp [M_ZJ, matZJW51, hk]
            · intro j _ hj; simp [M_ZJ, matZJW51, hj]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsumL, hsumR, add_zero]
        by_cases hk : k ∈ Jf
        · simp [hk]
        · simp [hk, hxk k hk]
  let projZJ : M_ZJ.mulVecLin.ker →ₗ[K] (I → K) := {
    toFun := fun x i => x.val (Sum.inl i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hprojZJ_inj : Function.Injective projZJ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ hzx
    apply Subtype.ext
    have hzx' : projZ ⟨x, (hMZJ_ker_iff x).mp hx |>.1⟩ = projZ 0 := by
      ext i; exact congrFun hzx i
    exact congrArg (fun u : M_Z.mulVecLin.ker => u.val) (hprojZ_inj hzx')
  have hprojZJ_range : projZJ.range = coordinateSection K Z J := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨hxZ, hxk⟩ := (hMZJ_ker_iff x).mp hx
      refine mem_coordinateSection.mpr ⟨?_, fun k hk => hxk k (by simpa [Jf] using hk)⟩
      rw [← hprojZ_range]
      exact ⟨⟨x, hxZ⟩, rfl⟩
    · intro z hz
      rw [mem_coordinateSection] at hz
      have hz1 : z ∈ Z := hz.1
      rw [← hprojZ_range] at hz1
      obtain ⟨⟨x, hxZ⟩, hxz⟩ := hz1
      have hxZJ : x ∈ M_ZJ.mulVecLin.ker := (hMZJ_ker_iff x).mpr ⟨hxZ, fun k hk => by
        have hkn : k ∉ J := by simpa [Jf] using hk
        have hzk : z k = 0 := hz.2 k hkn
        have hxz' : x (Sum.inl k) = z k := congrFun hxz k
        exact hxz'.trans hzk⟩
      exact ⟨⟨x, hxZJ⟩, hxz⟩
  rw [← hprojZJ_range, LinearMap.finrank_range_of_inj hprojZJ_inj]
  have hd := M_ZJ.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin] at hd
  rw [Matrix.finrank_range_mulVecLin] at hd
  rw [hrankZJ Jf η (hZJ_det_ne Jf)] at hd
  change finrank K M_ZJ.mulVecLin.ker = Fintype.card I + 18 - rZJ Jf
  omega

private lemma square_full_from_selection_w51 {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K]
    [Fintype I] [DecidableEq I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (u : I → Kˣ) (η : Fin 3 → K) (hη : η ≠ 0)
    (hcore : (alg.rescale u).NormalizedHyperplaneCore) (hF : hcore.F = coordinateHyperplane η)
    (r_sq : Finset I → Fin 7) (rows_sq : (J : Finset I) → Fin (r_sq J).val → I)
    (cols_sq : (J : Finset I) → Fin (r_sq J).val → Fin 6)
    (hinj_sq : ∀ J, Function.Injective (rows_sq J) ∧ Function.Injective (cols_sq J))
    (hrow_sq : ∀ J a, rows_sq J a ∈ J)
    (hminor_sq : ∀ J : Finset I,
      MvPolynomial.eval η ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix
        (rows_sq J) (cols_sq J)).det ≠ 0)
    (hmax_sq : ∀ J (s : Fin 7), r_sq J < s → ∀ (rr : Fin s.val → I) (cc : Fin s.val → Fin 6),
      Function.Injective rr → Function.Injective cc →
      ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix rr cc).det = 0) :
    SquareDifferentialLength21.SquareFullOnEachSupport (alg.rescale u) hcore := by
  classical
  intro z hz z_nonzero
  let J := SquareDifferentialGenericFull.conductorSupport z
  let piv : Fin (r_sq J).val → ↥J := fun a => ⟨rows_sq J a, hrow_sq J a⟩
  let label : ↥J → I := Subtype.val
  let split := SquareDifferentialSelectedMinor.columnSplit (cols_sq J) (hinj_sq J).2
  have hpiv : Function.Injective piv := fun a b hab =>
    (hinj_sq J).1 (congrArg Subtype.val hab)
  have hselected : MvPolynomial.eval η
      ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix
        piv (cols_sq J)).det ≠ 0 := by
    have heq : ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix
          piv (cols_sq J)) =
        ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix
          (rows_sq J) (cols_sq J)) := by
      apply Matrix.ext
      intro a b
      simp [SquareDifferentialActualSubsetSelection.actualSubsetPolynomial,
        SquareDifferentialSubsetSelection.maskedRows,
        SquareDifferentialLineSubstitution.actualPolynomial, piv, label, hrow_sq J a]
    rw [heq]
    exact hminor_sq J
  have hlarger : ∀ s : Fin 7, r_sq J < s → ∀ (rr : Fin s.val → ↥J) (cc : Fin s.val → Fin 6),
      Function.Injective rr → Function.Injective cc →
      ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix rr cc).det = 0 := by
    intro s hlt rr cc hrr hcc
    have hrr' : Function.Injective (fun a => (rr a).val) := Subtype.val_injective.comp hrr
    have heq : ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix rr cc) =
        ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix
          (fun a => (rr a).val) cc) := by
      apply Matrix.ext
      intro a b
      simp [SquareDifferentialActualSubsetSelection.actualSubsetPolynomial,
        SquareDifferentialSubsetSelection.maskedRows,
        SquareDifferentialLineSubstitution.actualPolynomial, label, (rr a).property]
    rw [heq]
    exact hmax_sq J s hlt (fun a => (rr a).val) cc hrr' hcc
  let δ : K := (∏ a : Fin (r_sq J).val,
      SquareDifferentialLineSubstitution.squareScale u (label (piv a))) *
      MvPolynomial.eval η
        ((SquareDifferentialLineSubstitution.actualPolynomial alg label).submatrix
          piv (cols_sq J)).det
  have hδ : δ ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun a _ =>
      SquareDifferentialLineSubstitution.squareScale_ne_zero u _)) hselected
  have hdet : ∀ ξ, Polynomial.eval 0 (Matrix.of fun a b =>
      SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
        (piv a) (Sum.inl b)).det = δ := fun ξ =>
    SquareDifferentialSelectedMinor.actual_selected_minor_basepoint alg u η label
      (r_sq J) piv (cols_sq J) (hinj_sq J).2 ξ
  have hborder : ∀ ξ (t : ↥J) s,
      (Matrix.fromBlocks
        (Matrix.of fun a b => SquareDifferentialSixCoordinates.actualEval
          (alg.rescale u) η label split ξ (piv a) (Sum.inl b))
        (show Matrix (Fin (r_sq J).val) Unit (Polynomial K) from fun a _ =>
          SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
            (piv a) (Sum.inr s))
        (show Matrix Unit (Fin (r_sq J).val) (Polynomial K) from fun _ a =>
          SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
            t (Sum.inl a))
        (show Matrix Unit Unit (Polynomial K) from fun _ _ =>
          SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
            t (Sum.inr s))).det = 0 := fun ξ t s =>
    SquareDifferentialSelectedMinor.actual_single_border_of_maximal alg u η label
      (r_sq J) piv (cols_sq J) hpiv (hinj_sq J).2 hlarger ξ t s
  have hdim := SquareDifferentialMinorAggregation.actual_support_square_finrank_from_single_minors
    (alg.rescale u) hcore η hη hF z hz z_nonzero J
    (SquareDifferentialGenericFull.mem_conductorSupport z) split piv δ hδ hdet hborder
  rw [SquareDifferentialAlphaOn.actualRestrictedRead_range_eq_alphaOn_map
    (alg.rescale u) η hη hcore.F hF] at hdim
  exact hdim

private lemma sat_e_le_five_w51 {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (u : I → Kˣ) (η : Fin 3 → K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (hFdim : finrank K (coordinateHyperplane η) + 1 = Fintype.card (Fin 3))
    (hShrink : ∀ i : I, finrank K (coordinateHyperplane η ⊓ (alg.V i).vecMulLinear.ker :
      Submodule K (Fin 3 → K)) = finrank K (alg.V i).vecMulLinear.ker - 1)
    (hnz' : ∀ a ∈ (alg.rescale u).toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ (alg.rescale u).toCoefficients.beta.range,
      a * b = 0 → a = 0 ∨ b = 0) :
    finrank K ((alg.rescale u).toCoefficients.alphaOn (coordinateHyperplane η) *
      conductor (alg.rescale u).toCoefficients.gamma.range
        ((alg.rescale u).toCoefficients.alphaOn (coordinateHyperplane η))) ≤ 5 := by
  let F := coordinateHyperplane η
  let R (i : I) := (alg.V i).vecMulLinear.ker
  have hGeneric (i : I) : 2 ≤ finrank K ((alg.V i).vecMulLinear.domRestrict F).range ∨
      Disjoint ((alg.V i).mulVecLin.range) (Submodule.span K {η}) := by
    by_cases hSmall : finrank K (R i) ≤ 1
    · left
      have hdim := ((alg.V i).vecMulLinear.domRestrict F).finrank_range_add_finrank_ker
      rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq F,
        Submodule.map_comap_subtype] at hdim
      change finrank K ((alg.V i).vecMulLinear.domRestrict F).range +
        finrank K (F ⊓ R i : Submodule K (Fin 3 → K)) = finrank K F at hdim
      rw [show finrank K (F ⊓ R i : Submodule K (Fin 3 → K)) = finrank K (R i) - 1
        from hShrink i] at hdim
      change finrank K F + 1 = Fintype.card (Fin 3) at hFdim
      rw [Fintype.card_fin] at hFdim
      omega
    · right
      have hAvoid : η ∉ (alg.V i).mulVecLin.range := by
        rintro ⟨x, hx⟩
        have hle : R i ≤ F := by
          intro f hf
          change f ᵥ* alg.V i = 0 at hf
          change η ⬝ᵥ f = 0
          change alg.V i *ᵥ x = η at hx
          rw [dotProduct_comm η, ← hx, dotProduct_mulVec, hf, zero_dotProduct]
        have hh := hShrink i
        change finrank K (F ⊓ R i : Submodule K (Fin 3 → K)) = finrank K (R i) - 1 at hh
        rw [inf_eq_right.mpr hle] at hh
        have hpos : 0 < finrank K (R i) := lt_trans (by decide : 0 < 1) (Nat.lt_of_not_ge hSmall)
        exact (Nat.sub_lt hpos (by decide)).ne hh.symm
      apply Submodule.disjoint_def.mpr
      intro y hy hLine
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hLine
      by_cases hc : c = 0
      · rw [hc, zero_smul]
      · exfalso
        apply hAvoid
        simpa only [inv_smul_smul₀ hc] using (alg.V i).mulVecLin.range.smul_mem c⁻¹ hy
  exact (alg.rescale u).saturated_conductor_finrank_le_five_at_column η hη hl hnz' hGeneric

/-- Common Zariski-open observation set theorem on any exact length-21 algorithm
    over `[Field K] [Infinite K]` (`: (2 : K) ≠ 0`):
    produces ONE nonzero polynomial `P : MvPolynomial (Fin 3) K` (`∃ η₀, P.eval η₀ ≠ 0`)
    such that for EVERY `η` with `P.eval η ≠ 0`, the canonical `η`-normalized algorithm
    `alg.rescale (u_η)` satisfies `NormalizedHyperplaneCore`, `SquareFullOnEachSupport`,
    constant conductor triple `(d_gen, e_gen, z_gen)` with `e_gen ≤ 5`, and constant
    section dimensions `zJ_gen J` across the entire open set `{η | P.eval η ≠ 0}`. -/
theorem open_set_generic_conductor_and_square_of_alg [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hn : alg.toCoefficients.NonzeroTerms) (hl : Fintype.card I = 21)
 :
    ∃ (d_gen e_gen z_gen : ℕ) (zJ_gen : Set I → ℕ)
      (P : MvPolynomial (Fin 3) K) (u₀ : Fin 3 → K),
      P ≠ 0 ∧ (∃ η₀ : Fin 3 → K, MvPolynomial.eval η₀ P ≠ 0) ∧
      e_gen ≤ 5 ∧
      ∀ η : Fin 3 → K, MvPolynomial.eval η P ≠ 0 →
        η ≠ 0 ∧ MatrixColumnGeneric alg.U η ∧
        (∀ i : I, u₀ ⬝ᵥ (alg.U i *ᵥ η) ≠ 0) ∧
        ∀ (u : I → Kˣ), (∀ i : I, (u i : K) = u₀ ⬝ᵥ (alg.U i *ᵥ η)) →
          ∃ h : (alg.rescale u).NormalizedHyperplaneCore,
            h.F = coordinateHyperplane η ∧
            MatrixColumnGeneric (alg.rescale u).U η ∧
            SquareDifferentialLength21.SquareFullOnEachSupport (alg.rescale u) h ∧
            (let M := (alg.rescale u).toCoefficients.alphaOn h.F
             let D := conductor (alg.rescale u).toCoefficients.gamma.range M
             let Z := conductor ((alg.rescale u).toCoefficients.betaInto h.F) M
             finrank K D = d_gen ∧ finrank K (M * D) = e_gen ∧ finrank K Z = z_gen ∧
             ∀ J : Set I, finrank K (coordinateSection K Z J) = zJ_gen J) := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_u0_all_dot_U_ne_zero alg hn
  have hm_u0_ne : ∀ i : I, mPolyW51 alg u₀ i ≠ 0 := by
    intro i hz
    apply hu₀ i
    ext q
    have hq := congrArg (MvPolynomial.eval (Pi.single q (1 : K))) hz
    simp only [mPolyW51, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, map_zero] at hq
    exact hq
  let R (i : I) := (alg.V i).vecMulLinear.ker
  obtain ⟨p_sat, hp_sat, hp_sat_good⟩ := polynomial_open_hyperplane_constraints R
    (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
  obtain ⟨r_sq, rows_sq, cols_sq, hinj_sq, hrow_sq, ⟨η_sq, _, hminor_sq, _⟩, hmax_sq⟩ :=
    SquareDifferentialActualSubsetSelection.normalized_actual_square_selection alg hn (by decide)
  have hdet_sq (J : Finset I) : ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix
      (rows_sq J) (cols_sq J)).det ≠ 0 := by
    intro hz
    have hv := hminor_sq J
    rw [hz, map_zero] at hv
    exact hv rfl
  let N := alg.toCoefficients.gamma.range
  let North := coordinateOrthogonal N
  let bNorth := Module.finBasis K North
  let MatD : Matrix (Fin 3 × Fin (finrank K North)) I (MvPolynomial (Fin 3) K) :=
    fun ak i => MvPolynomial.C ((bNorth ak.2).val i) * mPolyW51 alg (Pi.single ak.1 1) i
  obtain ⟨rD, rowsD, colsD, hrowsD, hcolsD, hdetD, hrankD⟩ :=
    polynomial_matrix_rank_constant_of_nonzero_minor MatD
  let FreeD := {c : I // c ∉ Set.range colsD}
  let P_D := MatD.submatrix rowsD colsD
  let wDPoly : FreeD → I → MvPolynomial (Fin 3) K := fun c i =>
    if h : ∃ k : Fin rD, colsD k = i then
      -(P_D.adjugate *ᵥ (fun r' => MatD (rowsD r') c.val)) (Classical.choose h)
    else if i = c.val then P_D.det else 0
  let MatE : Matrix (Fin 3 × FreeD) I (MvPolynomial (Fin 3) K) :=
    fun ac i => mPolyW51 alg (Pi.single ac.1 1) i * wDPoly ac.2 i
  obtain ⟨rE, rowsE, colsE, hrowsE, hcolsE, hdetE, hrankE⟩ :=
    polynomial_matrix_rank_constant_of_nonzero_minor MatE
  obtain ⟨rZ, rowsZ, colsZ, hrowsZ, hcolsZ, hdetZ, hrankZ⟩ :=
    polynomial_matrix_rank_constant_of_nonzero_minor (matZW51 alg)
  choose rZJ rowsZJ colsZJ hrowsZJ hcolsZJ hdetZJ hrankZJ using fun J : Finset I =>
    polynomial_matrix_rank_constant_of_nonzero_minor (matZJW51 alg J)
  let PolyTag :=
    Unit ⊕ Unit ⊕ I ⊕ Finset I ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Finset I
  let avoidPolys : PolyTag → MvPolynomial (Fin 3) K := fun tag => match tag with
    | Sum.inl _ => p_sat
    | Sum.inr (Sum.inl _) => MvPolynomial.X 0
    | Sum.inr (Sum.inr (Sum.inl i)) => mPolyW51 alg u₀ i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl J))) =>
        ((SquareDifferentialActualSubsetSelection.actualSubsetPolynomial alg J).submatrix
          (rows_sq J) (cols_sq J)).det
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => (MatD.submatrix rowsD colsD).det
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => (MatE.submatrix rowsE colsE).det
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) =>
        ((matZW51 alg).submatrix rowsZ colsZ).det
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr J)))))) =>
        ((matZJW51 alg J).submatrix (rowsZJ J) (colsZJ J)).det
  have havoid_ne : ∀ t, avoidPolys t ≠ 0 := by
    intro t
    rcases t with _ | _ | i | J | _ | _ | _ | J
    · exact hp_sat
    · exact MvPolynomial.X_ne_zero 0
    · exact hm_u0_ne i
    · exact hdet_sq J
    · exact hdetD
    · exact hdetE
    · exact hdetZ
    · exact hdetZJ J
  obtain ⟨P, hP, hPgood⟩ := alg.polynomial_open_supported_columns_with hn (by decide) avoidPolys havoid_ne
  obtain ⟨η₀, hη₀⟩ := MMRank.exists_eval_all_ne_zero (fun _ : Unit => P) (fun _ => hP)
  let d_gen := Fintype.card I - rD
  let e_gen := rE
  let z_gen := Fintype.card I + 18 - rZ
  let zJ_gen : Set I → ℕ := fun J => Fintype.card I + 18 - rZJ J.toFinset
  have hpoint_all : ∀ η : Fin 3 → K, MvPolynomial.eval η P ≠ 0 →
      η ≠ 0 ∧ MatrixColumnGeneric alg.U η ∧
      (∀ i : I, u₀ ⬝ᵥ (alg.U i *ᵥ η) ≠ 0) ∧
      ∀ (u : I → Kˣ), (∀ i : I, (u i : K) = u₀ ⬝ᵥ (alg.U i *ᵥ η)) →
        ∃ h : (alg.rescale u).NormalizedHyperplaneCore,
          h.F = coordinateHyperplane η ∧
          MatrixColumnGeneric (alg.rescale u).U η ∧
          SquareDifferentialLength21.SquareFullOnEachSupport (alg.rescale u) h ∧
          (let M := (alg.rescale u).toCoefficients.alphaOn h.F
           let D := conductor (alg.rescale u).toCoefficients.gamma.range M
           let Z := conductor ((alg.rescale u).toCoefficients.betaInto h.F) M
           finrank K D = d_gen ∧ finrank K (M * D) = e_gen ∧ finrank K Z = z_gen ∧
           ∀ J : Set I, finrank K (coordinateSection K Z J) = zJ_gen J) ∧
          finrank K ((alg.rescale u).toCoefficients.alphaOn h.F *
            conductor (alg.rescale u).toCoefficients.gamma.range
              ((alg.rescale u).toCoefficients.alphaOn h.F)) ≤ 5 := by
    intro η hηP
    obtain ⟨hη, hcol, ha, hb, hnz, hall⟩ := hPgood η hηP
    have hu0_ne : ∀ i : I, u₀ ⬝ᵥ (alg.U i *ᵥ η) ≠ 0 := by
      intro i
      have hv := hall (Sum.inr (Sum.inr (Sum.inl i)))
      change MvPolynomial.eval η (mPolyW51 alg u₀ i) ≠ 0 at hv
      rwa [mPolyW51_eval] at hv
    refine ⟨hη, hcol, hu0_ne, fun u hu_eq => ?_⟩
    let F := coordinateHyperplane η
    have h1_raw : (fun i : I => (u i : K)) ∈ alg.toCoefficients.alphaOn F := by
      refine ⟨(hyperplaneInput η u₀).val, (hyperplaneInput η u₀).property, ?_⟩
      ext i
      rw [Coefficients.alpha_hyperplaneInput_apply, hu_eq i]
    have h1_scaled : (1 : I → K) ∈ (alg.rescale u).toCoefficients.alphaOn F :=
      alg.toCoefficients.one_mem_alphaOn_rescale u F h1_raw
    have hα : (alg.rescale u).toCoefficients.alphaOn F = (alg.toCoefficients.alphaOn F).map
        (coordinateScale (fun i => (u i)⁻¹)).toLinearMap :=
      alg.toCoefficients.alphaOn_rescale u F
    have hγ : (alg.rescale u).toCoefficients.gamma.range =
        alg.toCoefficients.gamma.range.map (coordinateScale u).toLinearMap :=
      alg.toCoefficients.range_gamma_rescale u
    let hcore : (alg.rescale u).NormalizedHyperplaneCore := {
      F := F
      codim_one := finrank_coordinateHyperplane_add_one η hη
      nonzero_terms := alg.nonzeroTerms_rescale u hn
      one_mem := h1_scaled
      alpha_support := fun i => by
        rw [hα]
        exact (coordinateScale_support_iff _ _ i).mpr (ha i)
      beta_support := hb
      gamma_support := fun i => by
        rw [hγ]
        exact (coordinateScale_support_iff _ _ i).mpr
          ((traceCoordinates_coord_nonzero_iff alg.W i).mpr (hn i).2.2)
      full_nz := fun a ha' b hb' hab => by
        rw [hα] at ha'
        exact ((coordinateScale_no_zero_divisors_iff _ _ _).mpr hnz) a ha' b hb' hab
      generic_column := ⟨η, hη, rfl,
        (matrixColumnGeneric_smul_iff alg.U (fun i => ((u i)⁻¹ : Kˣ).val)
          (fun i => Units.ne_zero _) η).mpr hcol⟩ }
    have hcol_u : MatrixColumnGeneric (alg.rescale u).U η :=
      (matrixColumnGeneric_smul_iff alg.U (fun i => ((u i)⁻¹ : Kˣ).val)
        (fun i => Units.ne_zero _) η).mpr hcol
    have hsq := square_full_from_selection_w51 alg u η hη hcore rfl
      r_sq rows_sq cols_sq hinj_sq hrow_sq
      (fun J => hall (Sum.inr (Sum.inr (Sum.inr (Sum.inl J))))) hmax_sq
    obtain ⟨hD_inv, hE_inv, hZ_inv, hZJ_inv⟩ := normalized_conductor_finrank_rescale_invariant alg F u
    obtain ⟨hD_dim, hE_dim⟩ := raw_D_E_dim_w51 alg bNorth MatD rfl rD rowsD colsD hcolsD hrankD
      wDPoly rfl MatE rfl rE rowsE colsE hrankE η hη
      (hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
      (hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
    have hη0_ne : η 0 ≠ 0 := by
      have hv := hall (Sum.inr (Sum.inl ()))
      dsimp only [avoidPolys] at hv
      simpa using hv
    obtain ⟨hZ_dim, hZJ_dim⟩ := raw_Z_ZJ_dim_w51 alg rZ rowsZ colsZ hrankZ
      rZJ rowsZJ colsZJ hrankZJ η hη hη0_ne
      (hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))
      (fun J => hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr J))))))))
    obtain ⟨_, hFdim, hShrink, _⟩ := hp_sat_good η (hall (Sum.inl ()))
    have he_le_five := sat_e_le_five_w51 alg u η hη hl hFdim hShrink hcore.full_nz
    refine ⟨hcore, rfl, hcol_u, hsq, ⟨?_, ?_, ?_, fun J => ?_⟩, he_le_five⟩
    · rw [hD_inv, hD_dim]
    · rw [hE_inv, hE_dim]
    · rw [hZ_inv, hZ_dim]
    · rw [hZJ_inv J, hZJ_dim J]
  have he_gen_le_five : e_gen ≤ 5 := by
    obtain ⟨_, _, hu0_ne₀, hrest₀⟩ := hpoint_all η₀ (hη₀ ())
    let u_witness : I → Kˣ := fun i => Units.mk0 (u₀ ⬝ᵥ (alg.U i *ᵥ η₀)) (hu0_ne₀ i)
    obtain ⟨hcore₀, _, _, _, ⟨_, he_eq₀, _, _⟩, he_le₀⟩ := hrest₀ u_witness (fun _ => rfl)
    omega
  refine ⟨d_gen, e_gen, z_gen, zJ_gen, P, u₀, hP, ⟨η₀, hη₀ ()⟩, he_gen_le_five, ?_⟩
  intro η hηP
  obtain ⟨hη, hcol, hu0_ne, hrest⟩ := hpoint_all η hηP
  refine ⟨hη, hcol, hu0_ne, fun u hu_eq => ?_⟩
  obtain ⟨hcore, hF, hcol_u, hsq, hdims, _⟩ := hrest u hu_eq
  exact ⟨hcore, hF, hcol_u, hsq, hdims⟩

end CommonOpenSet
end MMRank.ExactAlgorithm

