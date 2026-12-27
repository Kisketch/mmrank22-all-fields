import MMRank.RankOneMatrixSpaces
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
set_option autoImplicit false


set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators Kronecker

namespace MMRank.W70
private abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev Vec (K : Type*) := Fin 3 → K
private abbrev Mat2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
private abbrev BigMat (K : Type*) := Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) K
private abbrev Blocks (K : Type*) := Fin 2 → Fin 2 → Mat K

def big {K : Type*} (B : Blocks K) : BigMat K :=
  fun i j => B i.1 j.1 i.2 j.2

def partialTranspose {K : Type*} (B : Blocks K) : Blocks K :=
  fun i j => (B i j)ᵀ

def changeBlocks {K : Type*} [Field K] (L R : Mat2 K) (B : Blocks K) : Blocks K :=
  fun i j => ∑ a, ∑ b, (L i a * R b j) • B a b

def nonzeroFamily {K : Type*} [Field K] (B : Blocks K) : Prop :=
  ∀ (a : Vec K) (z : Fin 2 → K),
    (∀ i, ∑ j, z j • (B i j *ᵥ a) = 0) → a = 0 ∨ z = 0

def scalarBlock {K : Type*} [Field K] (L : Mat2 K) : BigMat K :=
  kronecker L (1 : Mat K)

def scalarBlockUnit {K : Type*} [Field K] (L : (Mat2 K)ˣ) : (BigMat K)ˣ where
  val := scalarBlock (↑L : Mat2 K)
  inv := scalarBlock (↑(L⁻¹) : Mat2 K)
  val_inv := by
    unfold scalarBlock Matrix.kronecker
    rw [← mul_kronecker_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      one_kronecker_one]
  inv_val := by
    unfold scalarBlock Matrix.kronecker
    rw [← mul_kronecker_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      one_kronecker_one]

set_option maxHeartbeats 1200000 in
theorem big_changeBlocks {K : Type*} [Field K] (L R : Mat2 K) (B : Blocks K) :
    big (changeBlocks L R B) = scalarBlock L * big B * scalarBlock R := by
  ext i j
  rcases i with ⟨i,p⟩
  rcases j with ⟨j,q⟩
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [big,changeBlocks,scalarBlock,Matrix.mul_apply,kronecker_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three,Matrix.one_apply] <;> ring

theorem partialTranspose_change {K : Type*} [Field K] (L R : Mat2 K) (B : Blocks K) :
    partialTranspose (changeBlocks L R B) = changeBlocks L R (partialTranspose B) := by
  funext i j
  ext p q
  simp [partialTranspose,changeBlocks,Matrix.sum_apply]

theorem rank_changeBlocks {K : Type*} [Field K] (L R : (Mat2 K)ˣ) (B : Blocks K) :
    (big (changeBlocks (↑L : Mat2 K) (↑R : Mat2 K) B)).rank = (big B).rank := by
  rw [big_changeBlocks]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det
    (scalarBlock (↑R : Mat2 K)) _
    ((Matrix.isUnit_iff_isUnit_det _).mp (scalarBlockUnit R).isUnit)]
  rw [Matrix.rank_mul_eq_right_of_isUnit_det
    (scalarBlock (↑L : Mat2 K)) _
    ((Matrix.isUnit_iff_isUnit_det _).mp (scalarBlockUnit L).isUnit)]

theorem exists_unit_row_one {K : Type*} [Field K] (u : Fin 2 → K) (hu : u ≠ 0) :
    ∃ L : (Mat2 K)ˣ, ∀ j, (↑L : Mat2 K) 1 j = u j := by
  classical
  by_cases h : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro hh
      apply hu
      ext j
      fin_cases j <;> assumption
    let A : Mat2 K := !![1,0; u 0,u 1]
    have hd : A.det ≠ 0 := by simpa [A,Matrix.det_fin_two] using h1
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hd)
    refine ⟨hA.unit, ?_⟩
    intro j
    rw [hA.unit_spec]
    fin_cases j <;> rfl
  · let A : Mat2 K := !![0,1; u 0,u 1]
    have hd : A.det ≠ 0 := by simpa [A,Matrix.det_fin_two] using h
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hd)
    refine ⟨hA.unit, ?_⟩
    intro j
    rw [hA.unit_spec]
    fin_cases j <;> rfl

theorem exists_unit_col_zero {K : Type*} [Field K] (u : Fin 2 → K) (hu : u ≠ 0) :
    ∃ L : (Mat2 K)ˣ, ∀ j, (↑L : Mat2 K) j 0 = u j := by
  classical
  by_cases h : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro hh
      apply hu
      ext j
      fin_cases j <;> assumption
    let A : Mat2 K := !![u 0,1;u 1,0]
    have hd : A.det ≠ 0 := by simpa [A,Matrix.det_fin_two] using h1
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hd)
    refine ⟨hA.unit, ?_⟩
    intro j
    rw [hA.unit_spec]
    fin_cases j <;> rfl
  · let A : Mat2 K := !![u 0,0;u 1,1]
    have hd : A.det ≠ 0 := by simpa [A,Matrix.det_fin_two] using h
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hd)
    refine ⟨hA.unit, ?_⟩
    intro j
    rw [hA.unit_spec]
    fin_cases j <;> rfl

/-- Normalize an actual nontrivial relation among the four blocks, with
    two independent changes of outer coordinates. -/
theorem normalize_relation {K : Type*} [Field K] (B : Blocks K)
    (C : Mat2 K) (hC : C ≠ 0)
    (hrel : ∑ i : Fin 2, ∑ j : Fin 2, C i j • B i j = 0) :
    ∃ L R : (Mat2 K)ˣ,
      let T := changeBlocks (↑L : Mat2 K) (↑R : Mat2 K) B
      T 0 1 = T 1 0 ∨ T 1 0 = 0 := by
  classical
  by_cases hdet : C.det = 0
  · have hnot : ¬ Function.Injective C.mulVecLin := by
      intro hi
      exact not_isUnit_zero (hdet ▸
        (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi))
    have hk : C.mulVecLin.ker ≠ ⊥ := fun hh => hnot (LinearMap.ker_eq_bot.mp hh)
    have hd := C.mulVecLin.finrank_range_add_finrank_ker
    have hpos : 0 < finrank K C.mulVecLin.ker := by
      by_contra! hz
      exact hk (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz))
    have hdom : finrank K (Fin 2 → K) = 2 := by simp [Module.finrank_pi]
    rw [hdom] at hd
    have hr : C.rank ≤ 1 := by
      rw [← Matrix.finrank_range_mulVecLin]
      omega
    obtain ⟨u,v,huv⟩ := MMRank.exists_vecMulVec_of_rank_le_one C hr
    have hu : u ≠ 0 := by intro h; exact hC (huv ▸ (outerProduct_eq_zero_iff u v).mpr (Or.inl h))
    have hv : v ≠ 0 := by intro h; exact hC (huv ▸ (outerProduct_eq_zero_iff u v).mpr (Or.inr h))
    obtain ⟨L,hL⟩ := exists_unit_row_one u hu
    obtain ⟨R,hR⟩ := exists_unit_col_zero v hv
    refine ⟨L,R,Or.inr ?_⟩
    change ∑ i : Fin 2, ∑ j : Fin 2, ((↑L : Mat2 K) 1 i * (↑R : Mat2 K) j 0) • B i j = 0
    simp_rw [hL,hR]
    have hh : ∀ i j, u i * v j = C i j := fun i j =>
      congrArg (fun A : Mat2 K => A i j) huv
    simpa only [hh] using hrel
  · let A : Mat2 K := !![C 0 1,C 1 1;-C 0 0,-C 1 0]
    have hd : A.det = C.det := by simp [A,Matrix.det_fin_two]; ring
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hd ▸ hdet))
    refine ⟨hA.unit,1,Or.inl ?_⟩
    change changeBlocks (↑hA.unit : Mat2 K) (1 : Mat2 K) B 0 1 =
      changeBlocks (↑hA.unit : Mat2 K) (1 : Mat2 K) B 1 0
    rw [hA.unit_spec]
    ext p q
    have hh := congrArg (fun M : Mat K => M p q) hrel
    simp [changeBlocks,A,Fin.sum_univ_two,Matrix.one_apply,Matrix.sum_apply] at hh ⊢
    linear_combination hh

theorem nonzeroFamily_change {K : Type*} [Field K] (B : Blocks K)
    (L R : (Mat2 K)ˣ) (hnz : nonzeroFamily B) :
    nonzeroFamily (changeBlocks (↑L : Mat2 K) (↑R : Mat2 K) B) := by
  classical
  intro a z hzero
  let Rz := (↑R : Mat2 K) *ᵥ z
  have hOriginal (i : Fin 2) : ∑ j, Rz j • (B i j *ᵥ a) = 0 := by
    funext p
    let w : Fin 2 → K := fun i => (∑ j, Rz j • (B i j *ᵥ a)) p
    have hw : (↑L : Mat2 K) *ᵥ w = 0 := by
      funext i
      have hh := congrFun (hzero i) p
      simp [changeBlocks,Rz,w,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Fin.sum_univ_three,Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,
        Pi.smul_apply,smul_eq_mul] at hh ⊢
      linear_combination hh
    have hw' : w = 0 := by
      apply (Matrix.mulVec_injective_iff_isUnit.mpr L.isUnit)
      rw [mulVec_zero]
      exact hw
    simpa [w] using congrFun hw' i
  rcases hnz a Rz hOriginal with ha | hz
  · exact Or.inl ha
  · right
    apply (Matrix.mulVec_injective_iff_isUnit.mpr R.isUnit)
    rw [mulVec_zero]
    exact hz

theorem big_mulVec_row {K : Type*} [Field K] (B : Blocks K)
    (x : Fin 2 × Fin 3 → K) (i : Fin 2) (p : Fin 3) :
    (big B *ᵥ x) (i,p) = (B i 0 *ᵥ (fun q => x (0,q))) p +
      (B i 1 *ᵥ (fun q => x (1,q))) p := by
  simp [big,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem rank_triangular_blocks {K : Type*} [Field K] (B : Blocks K)
    (h10 : B 1 0 = 0) (hA : IsUnit (B 0 0)) :
    (big B).rank = 3 + (B 1 1).rank := by
  classical
  let G := (big B).mulVecLin
  let D := (B 1 1).mulVecLin
  let proj : G.ker →ₗ[K] D.ker :=
    { toFun x := ⟨fun q => x.val (1,q), by
        apply LinearMap.mem_ker.mpr
        funext q
        have hh := congrFun (LinearMap.mem_ker.mp x.property) (1,q)
        change (big B *ᵥ x.val) (1,q) = 0 at hh
        simp only [big_mulVec_row,h10,zero_mulVec,Pi.zero_apply,zero_add] at hh
        exact hh⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro r x; apply Subtype.ext; rfl }
  have hproj : Function.Injective proj := by
    apply (injective_iff_map_eq_zero proj).mpr
    intro x hx
    have h1 : (fun q => x.val (1,q)) = 0 := congrArg Subtype.val hx
    have h0 : (fun q => x.val (0,q)) = 0 := by
      apply (Matrix.mulVec_injective_iff_isUnit.mpr hA)
      rw [mulVec_zero]
      funext q
      have hh := congrFun (LinearMap.mem_ker.mp x.property) (0,q)
      change (big B *ᵥ x.val) (0,q) = 0 at hh
      simp only [big_mulVec_row,h1,mulVec_zero,Pi.zero_apply,add_zero] at hh
      exact hh
    apply Subtype.ext
    funext i
    rcases i with ⟨j,q⟩
    fin_cases j
    · exact congrFun h0 q
    · exact congrFun h1 q
  have hsurj : Function.Surjective proj := by
    intro y
    obtain ⟨z,hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hA)
      (-(B 0 1 *ᵥ y.val))
    let x : Fin 2 × Fin 3 → K := fun p => if p.1 = 0 then z p.2 else y.val p.2
    have hx0 : (fun q => x (0,q)) = z := by funext q; simp [x]
    have hx1 : (fun q => x (1,q)) = y.val := by funext q; simp [x]
    have hx : x ∈ G.ker := by
      apply LinearMap.mem_ker.mpr
      funext p
      rcases p with ⟨i,q⟩
      change (big B *ᵥ x) (i,q) = 0
      rw [big_mulVec_row,hx0,hx1]
      fin_cases i
      · change (B 0 0 *ᵥ z) q + (B 0 1 *ᵥ y.val) q = 0
        change B 0 0 *ᵥ z = -(B 0 1 *ᵥ y.val) at hz
        rw [hz,Pi.neg_apply,neg_add_cancel]
      · change (B 1 0 *ᵥ z) q + (B 1 1 *ᵥ y.val) q = 0
        simp only [h10,zero_mulVec,Pi.zero_apply,zero_add]
        exact congrFun (LinearMap.mem_ker.mp y.property) q
    refine ⟨⟨x,hx⟩, ?_⟩
    apply Subtype.ext
    exact hx1
  have hker := (LinearEquiv.ofBijective proj ⟨hproj,hsurj⟩).finrank_eq
  have hG := G.finrank_range_add_finrank_ker
  have hD := D.finrank_range_add_finrank_ker
  have hGdom : finrank K (Fin 2 × Fin 3 → K) = 6 := by simp [Module.finrank_pi]
  have hDdom : finrank K (Vec K) = 3 := by simp [Module.finrank_pi]
  change finrank K G.range + finrank K G.ker = finrank K (Fin 2 × Fin 3 → K) at hG
  change finrank K D.range + finrank K D.ker = finrank K (Vec K) at hD
  rw [hGdom] at hG
  rw [hDdom] at hD
  rw [← Matrix.finrank_range_mulVecLin,← Matrix.finrank_range_mulVecLin]
  change finrank K G.range = 3 + finrank K D.range
  omega

/-- W70 Sec.3.1: if the four blocks are dependent then partial transpose
    preserves rank in the nonzero-product family, in all characteristics. -/
theorem rank_partialTranspose_of_relation {K : Type*} [Field K] (B : Blocks K)
    (C : Mat2 K) (hC : C ≠ 0)
    (hrel : ∑ i : Fin 2, ∑ j : Fin 2, C i j • B i j = 0)
    (hnz : nonzeroFamily B) :
    (big (partialTranspose B)).rank = (big B).rank := by
  classical
  obtain ⟨L,R,hrel'⟩ := normalize_relation B C hC hrel
  let T := changeBlocks (↑L : Mat2 K) (↑R : Mat2 K) B
  have hT : nonzeroFamily T := nonzeroFamily_change B L R hnz
  rw [← rank_changeBlocks L R B, ← rank_changeBlocks L R (partialTranspose B),
    ← partialTranspose_change]
  change (big (partialTranspose T)).rank = (big T).rank
  rcases hrel' with hsymm | h10
  · have htrans : big (partialTranspose T) = (big T)ᵀ := by
      ext i j
      rcases i with ⟨i,p⟩
      rcases j with ⟨j,q⟩
      fin_cases i <;> fin_cases j
      · rfl
      · exact congrArg (fun M : Mat K => M q p) hsymm
      · exact congrArg (fun M : Mat K => M q p) hsymm.symm
      · rfl
    rw [htrans,Matrix.rank_transpose]
  · have hA : IsUnit (T 0 0) := Matrix.mulVec_injective_iff_isUnit.mp (by
      intro a b hab
      let d := a-b
      have hd : T 0 0 *ᵥ d = 0 := by
        dsimp only [d]
        rw [mulVec_sub,hab,sub_self]
      have hh : ∀ i, ∑ j : Fin 2,
          (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) j • (T i j *ᵥ d) = 0 := by
        intro i
        fin_cases i
        · change ∑ j : Fin 2,
              (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) j • (T 0 j *ᵥ d) = 0
          simp [Fin.sum_univ_two, hd]
        · change ∑ j : Fin 2,
              (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) j • (T 1 j *ᵥ d) = 0
          simp [Fin.sum_univ_two, T, h10]
      have hz : (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) ≠ 0 := by
        intro h
        have hh := congrFun h 0
        simp at hh
      exact sub_eq_zero.mp
        ((hT d (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) hh).resolve_right hz))
    rw [rank_triangular_blocks T h10 hA,
      rank_triangular_blocks (partialTranspose T)
        (by simp [partialTranspose]; exact h10)
        ((Matrix.isUnit_iff_isUnit_det (partialTranspose T 0 0)).mpr
          (by
            change IsUnit (T 0 0)ᵀ.det
            rw [Matrix.det_transpose]
            exact (Matrix.isUnit_iff_isUnit_det (T 0 0)).mp hA))]
    simp [partialTranspose,Matrix.rank_transpose]

end MMRank.W70

