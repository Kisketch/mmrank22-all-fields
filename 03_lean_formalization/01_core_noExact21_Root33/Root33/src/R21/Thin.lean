import R21.MixedLift
import R21.Stage

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

def ThinAxis {K : Type*} [Field K] (U V W : Terms K) (J : Finset (Fin 21)) (c : Chart K)
    (j l : Fin 2) : Prop :=
  ∀ C : Mat K, ∃ p : Vec K, ∀ y : Vec K, ∃ (A : Mat K) (b : K),
    (∀ a, A *ᵥ c.e a = if a = j then y else 0) ∧
      inside U V W J A C *ᵥ c.t l = b • p

def ClearAxis {K : Type*} [Field K] (U V W : Terms K) (J : Finset (Fin 21)) (c : Chart K)
    (j l : Fin 2) : Prop :=
  ∀ C : Mat K, ∀ y : Vec K, ∃ A : Mat K,
    (∀ a, A *ᵥ c.e a = if a = j then y else 0) ∧
      inside U V W J A C *ᵥ c.t l = 0

theorem clear_thin {K : Type*} [Field K] (U V W : Terms K) (J : Finset (Fin 21))
    (c : Chart K) (j l : Fin 2) (h : ClearAxis U V W J c j l) :
    ThinAxis U V W J c j l := by
  intro C
  refine ⟨0,fun y => ?_⟩
  obtain ⟨A,ha,he⟩ := h C y
  exact ⟨A,0,ha,by rw [he,zero_smul]⟩

theorem block_at_zero {K : Type*} [Field K] (U V W : Terms K) (J : Finset (Fin 21))
    (c : Chart K) (hg : ∀ j ∉ J, V j *ᵥ c.z = 0)
    (C : Mat K) (hz : C *ᵥ c.z = 0) (A : Mat K) :
    (A * C - inside U V W J A C) *ᵥ c.z = 0 := by
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
  unfold inside
  rw [Matrix.sum_mulVec,Finset.sum_eq_zero,sub_zero]
  intro j hj
  rw [Matrix.smul_mulVec,hg j (Finset.mem_compl.mp hj),smul_zero]

theorem thin_read {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c : Chart K)
    (y₀ : Vec K) (hon : ∀ j : J, form c.x (U j) y₀ ≠ 0) (i : J)
    (hg : ∀ j ∉ J, V j *ᵥ c.z = 0)
    (C : Mat K) (hs : readout J U W c.x y₀ C ∈ supportedOn (stableGroup (alpha J U c.x y₀) i))
    (hz : C *ᵥ c.z = 0)
    (j l : Fin 2) (hthin : ThinAxis U V W J c j l) (m : K) (hm : m ≠ 0)
    (hcoef : ∀ A : Mat K, ∀ y, (∀ b, A *ᵥ c.e b = if b = j then y else 0) →
        A *ᵥ (C *ᵥ c.t l) = m • y) :
    ∃ p : Vec K, ∀ w : Vec K, ∃ (ξ : (axisEv U V J c.x y₀ i c.z).ker) (b : K),
      w = axisTest U V J c.x y₀ i c.z (c.t l) ξ + b • p := by
  obtain ⟨p,hp⟩ := hthin C
  refine ⟨p,fun w => ?_⟩
  obtain ⟨A,b,ha,hb⟩ := hp (m⁻¹ • w)
  refine ⟨⟨⟨_, localized_difference U V W h J c.x y₀ hon i C hs A⟩,
    block_at_zero U V W J c hg C hz A⟩,b,?_⟩
  change w = (A * C - inside U V W J A C) *ᵥ c.t l + b • p
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,hb,sub_add_cancel,hcoef A _ ha,smul_inv_smul₀ hm]

theorem clear_off {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c : Chart K)
    (y₀ : Vec K) (hon : ∀ j : J, form c.x (U j) y₀ ≠ 0) (i : J)
    (hg : ∀ j ∉ J, V j *ᵥ c.z = 0)
    (j l : Fin 2) (hclear : ClearAxis U V W J c j l)
    (hs : readout J U W c.x y₀ (vecMulVec (c.e j) (c.s l)) ∈
      supportedOn (stableGroup (alpha J U c.x y₀) i)) :
    OffDiagonal (K := K) (E := (axisEv U V J c.x y₀ i c.z).ker) := by
  let C := vecMulVec (c.e j) (c.s l)
  have hz : C *ᵥ c.z = 0 := by unfold C; rw [outer_at,c.killed,zero_smul]
  refine Or.inl ⟨axisTest U V J c.x y₀ i c.z (c.t l),fun y => ?_⟩
  obtain ⟨A,ha,hb⟩ := hclear C y
  refine ⟨⟨⟨_,localized_difference U V W h J c.x y₀ hon i C hs A⟩,
    block_at_zero U V W J c hg C hz A⟩,?_⟩
  change (A * C - inside U V W J A C) *ᵥ c.t l = y
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,hb,sub_zero]
  unfold C
  rw [outer_at,c.right,ite_eq_left rfl,one_smul,ha,ite_eq_left rfl]
theorem thin_lift_data {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (c : Chart K) (y₀ : Vec K)
    (hon : ∀ j : J, form c.x (U j) y₀ ≠ 0) (i : J)
    (ht01 : ThinAxis U V W J c 0 1) (ht10 : ThinAxis U V W J c 1 0)
    (hclear : ClearAxis U V W J c 0 1 ∨ ClearAxis U V W J c 1 0)
    (hg : ∀ j ∉ J, V j *ᵥ c.z = 0) (hout : ∀ j : J, V j *ᵥ c.z ≠ 0)
    (hd : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0) :
    let a := alpha J U c.x y₀
    let L := (readout J U W c.x y₀).comp (rows c.x).ker.subtype
    let D := L.range ⊓ supportedOn (stableGroup a i)
    LiftData (K := K) (D := D) (E := axisBlock U V J c.x y₀ i)
      (stableGroup a i).card := by
  intro a L D
  let B := readout J U W c.x y₀
  obtain ⟨C,hC⟩ := lift_section c.x B D inf_le_left
  let z := (c.coord.comp (evAt c.z)).comp C
  let o := (crossCoords c).comp C
  let ev := axisEv U V J c.x y₀ i c.z
  let S := supportedOn (K := K) (stableGroup a i)
  have hdiag (b : Fin 2) : B (vecMulVec (c.e b) (c.s b)) = 0 := by
    funext j
    change form c.x (U j) y₀ * Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0
    rw [hd,mul_zero]
  have hcs (d : D) : B (C d) ∈ S := by rw [(hC d).1]; exact d.property.2
  have hcols (d : D) : C d *ᵥ c.z = (z d).1 • c.e 0 + (z d).2 • c.e 1 :=
    in_columns c (C d) (hC d).2 c.z
  have hzero (d : D) (hz : z d = 0) : C d *ᵥ c.z = 0 := by
    rw [hcols,hz]; simp
  have hcross (d : D) (hz : z d = 0) :
      d.val = (o d).1 • B (vecMulVec (c.e 0) (c.s 1)) +
        (o d).2 • B (vecMulVec (c.e 1) (c.s 0)) :=
    (hC d).1.symm.trans (read_two_off c B hdiag (C d) (hC d).2 (hzero d hz))
  have hv : V i ∈ axisBlock U V J c.x y₀ i := by
    refine ⟨Pi.single i 1,?_⟩
    have he : block a i (Pi.single i 1) = Pi.single i 1 := by
      ext j
      change cut a ⊤ i (Pi.single i 1) j = _
      rw [stable_cut_apply]
      by_cases hj : j = i
      · subst j; simp [mem_stableGroup]
      · simp [hj]
    rw [LinearMap.comp_apply,he,synth_single]
  refine ⟨z,o,ev,?_,?_,?_,?_,?_⟩
  · intro h0
    apply hout i
    exact DFunLike.congr_fun h0 (⟨V i,hv⟩ : axisBlock U V J c.x y₀ i)
  · intro d hn
    apply localized_surjective U V W h J c.x y₀ hon i (C d) (hcs d) c.z hg
    intro h0
    apply hn
    change c.coord (C d *ᵥ c.z) = 0
    rw [h0,map_zero]
  · intro d hne hz
    have hno : o d ≠ 0 := by
      intro he
      apply hne
      apply Subtype.ext
      have hx := hcross d hz
      rw [he] at hx
      simpa using hx
    refine ⟨hno,?_⟩
    by_cases hm : (o d).1 = 0
    · have hm' : (o d).2 ≠ 0 := fun he => hno (Prod.ext hm he)
      refine ⟨axisTest U V J c.x y₀ i c.z (c.t 0),?_⟩
      apply thin_read U V W h J c y₀ hon i hg (C d) (hcs d) (hzero d hz) 1 0 ht10 (o d).2 hm'
      intro A y ha
      rw [in_columns c (C d) (hC d).2,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,ha,ha]
      simp
      <;> rfl
    · refine ⟨axisTest U V J c.x y₀ i c.z (c.t 1),?_⟩
      apply thin_read U V W h J c y₀ hon i hg (C d) (hcs d) (hzero d hz) 0 1 ht01 (o d).1 hm
      intro A y ha
      rw [in_columns c (C d) (hC d).2,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,ha,ha]
      simp
      <;> rfl
  · exact lifted_pair_reads U V W h J c.x y₀ hon i c.z hg z C hcs
      (c.e 0) (c.e 1) hcols c.pair
  · intro he ho
    rcases hclear with h01 | h10
    · apply clear_off U V W h J c y₀ hon i hg 0 1 h01
      obtain ⟨d,hd'⟩ := ho (1,0)
      have hh := hcross d (by rw [he]; rfl)
      rw [hd'] at hh
      have hmem : d.val ∈ S := d.property.2
      rw [hh] at hmem
      simpa using hmem
    · apply clear_off U V W h J c y₀ hon i hg 1 0 h10
      obtain ⟨d,hd'⟩ := ho (0,1)
      have hh := hcross d (by rw [he]; rfl)
      rw [hd'] at hh
      have hmem : d.val ∈ S := d.property.2
      rw [hh] at hmem
      simpa using hmem

#print axioms thin_lift_data
end R21.Outside
