import R21.Rectangle
set_option autoImplicit false
set_option maxHeartbeats 550000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem avoid_single (d : Alg21 K) (η : ProfileCol K)
    (hg : W72Generic d η) (i : Fin 21) (y : ProfileCol K)
    (h : ∀ x : ProfileCol K, d.V i *ᵥ x ∈ Submodule.span K {η,y}) :
    η ∉ (d.V i).mulVecLin.range := by
  let S := w72ImageSpan d {i}
  have hle : S ≤ Submodule.span K (Set.range (![η,y] : Fin 2 → ProfileCol K)) := by
    apply iSup_le
    rintro ⟨j,hj⟩
    change j = i at hj
    subst j
    rintro _ ⟨x,rfl⟩
    have he : Set.range (![η,y] : Fin 2 → ProfileCol K) = {η,y} := by
      ext z; simp [eq_comm,or_comm]
    rw [he]
    exact h x
  have hn : S ≠ ⊤ := by
    have hl := (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := K) _)
    intro he
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_fin] at hl
    omega
  intro hm
  apply hg.1 {i} hn
  exact (le_iSup (fun j : ({i} : Set (Fin 21)) => (d.V j.val).mulVecLin.range)
    ⟨i,rfl⟩) hm

theorem axis_compress_read (d : Alg21 K) (η : ProfileCol K)
    (hg : W72Generic d η) (i : Fin 21) (J : (Mat K)ˣ)
    (p t : ProfileCol K) (ht : t ⬝ᵥ p = 1)
    (h : ∀ z : ProfileCol K, z ⬝ᵥ p = 0 →
      d.V i *ᵥ (J.val *ᵥ z) ∈ Submodule.span K {η}) :
    ∀ x : ProfileCol K, d.V i *ᵥ x =
      (((↑(J⁻¹) : Mat K) *ᵥ x) ⬝ᵥ p) • (d.V i *ᵥ (J.val *ᵥ t)) := by
  let y := d.V i *ᵥ (J.val *ᵥ t)
  let f := fun x => ((↑(J⁻¹) : Mat K) *ᵥ x) ⬝ᵥ p
  have hs (x : ProfileCol K) : d.V i *ᵥ x - f x • y ∈ Submodule.span K {η} := by
    have hz : ((↑(J⁻¹) : Mat K) *ᵥ x - f x • t) ⬝ᵥ p = 0 := by
      rw [sub_dotProduct,smul_dotProduct,ht,smul_eq_mul,mul_one,sub_self]
    have hh := h _ hz
    rwa [mulVec_sub,mulVec_mulVec,Units.mul_inv,one_mulVec,mulVec_smul,
      mulVec_sub,mulVec_smul] at hh
  have hne : η ∉ (d.V i).mulVecLin.range := by
    apply avoid_single d η hg i y
    intro x
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hs x)
    exact Submodule.mem_span_pair.mpr ⟨k,f x,by rw [hk,sub_add_cancel]⟩
  intro x
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hs x)
  have hmem : k • η ∈ (d.V i).mulVecLin.range := by
    rw [hk]
    exact Submodule.sub_mem _ ⟨x,rfl⟩ (Submodule.smul_mem _ _ ⟨J.val *ᵥ t,rfl⟩)
  have hk0 : k = 0 := by
    by_contra hn
    apply hne
    simpa only [inv_smul_smul₀ hn] using (d.V i).mulVecLin.range.smul_mem k⁻¹ hmem
  rw [hk0,zero_smul] at hk
  exact sub_eq_zero.mp hk.symm

#print axioms avoid_single
#print axioms axis_compress_read
end R21.Pure
