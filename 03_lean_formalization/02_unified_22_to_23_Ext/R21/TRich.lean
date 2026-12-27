import R21.TTwoColumns
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem exact_space (d : Alg21 K) (η : ProfileCol K) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y) :
    ∀ C : Mat K, C ∈ envelope d η ↔
      (C * J.val).IsSymm ∧ (C * J.val) *ᵥ a ∈ Submodule.span K {y} := by
  let x := J.val *ᵥ a
  let R := vecMulVec x y
  let H := matrixJointSymmetrizer ![J.val,R]
  have hsym (C : Mat K) (h1 : (C * J.val).IsSymm)
      (h2 : (C * J.val) *ᵥ a ∈ Submodule.span K {y}) : C ∈ H := by
    intro i
    fin_cases i
    · exact h1
    change (C * vecMulVec (J.val *ᵥ a) y).IsSymm
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp h2
    rw [mul_vecMulVec,mulVec_mulVec,← hk,smul_vecMulVec]
    exact Matrix.IsSymm.smul (by rw [Matrix.IsSymm,transpose_vecMulVec]) k
  have hle : envelope d η ≤ H := fun C hC => hsym C (h _ hC).1 (h _ hC).2
  have hx : x ≠ 0 := fun e => ha
    ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (e.trans (mulVec_zero _).symm))
  have hr := finrank_add_five_le_of_two_jointSymmetrizers J.val R
    (fun v hv _ => (Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (hv.trans (mulVec_zero _).symm))
    (LinearIndependent.pair_iff.mp (independent_rank_one J x y hx hy))
    H (fun _ hC => hC 0) (fun _ hC => hC 1)
  rw [Fintype.card_fin] at hr
  have hd : finrank K (envelope d η) = 4 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans
      (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) ht)
  have hu : finrank K H ≤ 4 := by omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (hu.trans hd.ge))
  intro C
  exact ⟨h C,fun hc => heq.symm ▸ hsym C hc.1 hc.2⟩

def Rich (d : Alg21 K) (η : ProfileCol K) : Prop :=
  ∃ (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (b : PhysicalAtom d)
    (z : second (d.rescale u) η) (A B : Module.End K (PlaneV y)),
    let e := d.rescale u
    c.F = coordinateHyperplane η ∧ profile e η = (2,4,1) ∧
    a ≠ 0 ∧ y ≠ 0 ∧ y ⬝ᵥ a ≠ 0 ∧ z ≠ 0 ∧
    PairEq e η J a y h f z.val ∧ B ≠ 0 ∧
    (∀ v, OneRead e η J a h f v.val (A v).val (B v).val) ∧
    (∀ C : Mat K, C ∈ envelope e η ↔
      (C * J.val).IsSymm ∧ (C * J.val) *ᵥ a ∈ Submodule.span K {y}) ∧
    a ⬝ᵥ b.first = 0 ∧ b.last ⬝ᵥ (J.val *ᵥ a) = 0 ∧
    b.support = {i | e.U i *ᵥ η ∈ Submodule.span K {b.first}} ∧
    b.support = {i | e.U i ∈ fixedColumnSpace (Q := Fin 3) b.first} ∧
    LinearIndependent K (e.toCoefficients.physicalContraction η) ∧
    e.toCoefficients.alphaOn c.F * e.toCoefficients.betaInto c.F =
      coordinateOrthogonal e.toCoefficients.gamma.range

theorem enrich [IsAlgClosed K] {d : Alg21 K} {η : ProfileCol K} (hn : η ≠ 0)
    (hc : Chart d η) : Rich d η := by
  obtain ⟨u,c,J,a,y,b,hf,ht,ha,hy,hs,hj,hr,he,rest⟩ := hc
  obtain ⟨h,f,z,A,B,hz,hp,hB,hread⟩ := two_columns _ η hn c hf ht J a y ha hy hj hr
  exact ⟨u,c,J,a,y,h,f,b,z,A,B,hf,ht,ha,hy,hs,hz,hp,hB,hread,
    exact_space _ η ht J a y ha hy he,rest⟩

#print axioms exact_space
#print axioms enrich
end R21.Joint
