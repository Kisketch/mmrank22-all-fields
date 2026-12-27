import R21.TAllSquares
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem narrow_at (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hs : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y)
    (u : ProfileCol K) (hu : u ≠ 0) (hyu : y ⬝ᵥ u = 0)
    (θ : Fin 21 → K) (hw : θ ∈ perp d η) (ξ : ProfileCol K)
    (hξ : ξ ⬝ᵥ u = 0) (l : Fin 21 → K) (hl : LiftAlong d η θ ξ l) :
    input d η u * l ∈ (narrow (J.val *ᵥ u) η).map d.toCoefficients.beta := by
  let g := (dotProductBilin K K u).prod (dotProductBilin K K a)
  have hk : g.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp [Module.finrank_prod,Module.finrank_fintype_fun_eq_card])
  obtain ⟨q,hq,hq0⟩ := g.ker.ne_bot_iff.mp hk
  have hqu : u ⬝ᵥ q = 0 := congrArg Prod.fst (show g q = 0 from hq)
  have hqa : a ⬝ᵥ q = 0 := congrArg Prod.snd (show g q = 0 from hq)
  have hi : LinearIndependent K ![y,q] := by
    rw [linearIndependent_fin2]
    refine ⟨hq0,fun k he => ?_⟩
    change k • q = y at he
    exact hs (by rw [← he,smul_dotProduct,dotProduct_comm,hqa,smul_zero])
  have hmem := hl u
  rw [hξ,zero_smul,sub_zero] at hmem
  obtain ⟨B,hB,hb⟩ := hmem
  have hη : B *ᵥ η = 0 := by
    funext j
    have hr := (mem_matricesInto _ _).mp hB (show B j ∈ B.vecMulLinear.range from
      ⟨Pi.single j 1,by simp;rfl⟩)
    change B j ⬝ᵥ η = 0
    rw [dotProduct_comm];exact hr
  refine ⟨B,narrow_mem _ _ _ hη ?_,hb⟩
  intro v
  have kill (r : ProfileCol K) (hr : r ≠ 0) (hru : r ⬝ᵥ u = 0) (hr' : r = y ∨ r ⬝ᵥ a = 0) :
      ((↑(J⁻¹) : Mat K) *ᵥ (B *ᵥ v)) ⬝ᵥ r = 0 := by
    obtain ⟨w,hh⟩ := exists_dotProduct_eq_one r hr
    rw [dotProduct_comm] at hh
    have hz := all_squares hn c hf ht θ hw u r hu hru J
      (square_mem J a y ha hy ht h r hr') w hh ξ l hξ hl B hb
    rw [dotProduct_comm,dotProduct_mulVec,dotProduct_mulVec,hz,zero_dotProduct]
  have hy' := kill y hy hyu (Or.inl rfl)
  have hq' := kill q hq0 (by rw [dotProduct_comm,hqu]) (Or.inr (by rw [dotProduct_comm,hqa]))
  obtain ⟨k,hk⟩ := two_q_annihilators_detect_line u y q _ hu
    (by rw [dotProduct_comm,hyu]) hqu hi hy' hq'
  refine Submodule.mem_span_singleton.mpr ⟨k,?_⟩
  rw [← mulVec_smul,← hk,mulVec_mulVec,Units.mul_inv,one_mulVec]

theorem add_lift {θ l m : Fin 21 → K} {y q : ProfileCol K}
    (hl : LiftAlong d η θ y l) (hm : LiftAlong d η θ q m) (a b : K) :
    LiftAlong d η θ (a • y + b • q) (a • l + b • m) := by
  intro v
  rw [mul_add,mul_smul_comm,mul_smul_comm,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,add_smul,mul_smul,mul_smul,add_sub_add_comm,← smul_sub,← smul_sub]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a (hl v)) (Submodule.smul_mem _ b (hm v))

#print axioms narrow_at
#print axioms add_lift
end R21.Joint
