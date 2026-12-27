import R21.TLive
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem live_pair (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hya : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y) (b : PhysicalAtom d)
    (c : PhysicalAtom d.rotate) (hp : a ⬝ᵥ b.first = 0)
    {k i j : Fin 21} (hk : k ∈ c.support) (hb : k ∈ b.support)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j)
    (hiy : d.U i *ᵥ η ∈ Submodule.span K {y}) (hsi : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0)
    (hvi : d.V i *ᵥ (J.val *ᵥ a) ≠ 0)
    (hW : ∃ r : K, r ≠ 0 ∧ d.W i = vecMulVec (r • (J.val *ᵥ a)) c.last)
    (w : firstD d η) (hw : w.val k = 0)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0) :
    w.val i ≠ 0 ∧ w.val j ≠ 0 ∧ LinearIndependent K ![d.U j *ᵥ η,d.U i *ᵥ η] := by
  have hne : c.last ⬝ᵥ b.first ≠ 0 := (b.inter_nonempty_iff c).mp (adjacent b c)
  have aux : ¬ ∀ q : ProfileCol K, q ⬝ᵥ a = 0 → trace (d.W j * square J q) = 0 := by
    intro hall
    obtain ⟨v,hv,hv'⟩ := next_row c j hj
    obtain ⟨r,hr⟩ := parallel_from_squares J a b.first c.last v ha hp hne
      (fun q hq => by rw [← hv'];exact hall q hq)
    have hr0 : r ≠ 0 := fun h0 => hv (by rw [hr,h0,zero_smul])
    rw [hr] at hv'
    exact hij (unique_read d c _ j hj r hr0 hv' i hi hvi)
  have hy0 : c.last ⬝ᵥ y ≠ 0 := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hiy
    intro he
    exact hsi (by rw [← hr,dotProduct_smul,he,smul_zero])
  refine ⟨?_,?_,?_⟩
  · intro h0
    have hz := blind hn core hf ht b k hb w hw hfree i
      (fun hbi => hik (adjacent_unique b c ⟨hbi,hi⟩ ⟨hb,hk⟩)) h0 _
      (square_mem J a y ha hy ht h y (Or.inl rfl))
    obtain ⟨r,hr,he⟩ := hW
    change trace (d.W i * square J y) = 0 at hz
    rw [he,square,mul_vecMulVec,trace_vecMulVec,vecMulVec_mulVec,op_smul_eq_smul,
      smul_dotProduct,smul_dotProduct,dotProduct_comm (J.val *ᵥ a),← dotProduct_mulVec,
      mulVec_mulVec,Units.inv_mul,one_mulVec,smul_eq_mul,smul_eq_mul] at hz
    exact mul_ne_zero hy0 (mul_ne_zero hr hya) hz
  · intro h0
    apply aux
    intro q hq
    exact blind hn core hf ht b k hb w hw hfree j
      (fun hbj => hjk (adjacent_unique b c ⟨hbj,hj⟩ ⟨hb,hk⟩)) h0 _
      (square_mem J a y ha hy ht h q (Or.inr hq))
  · rw [linearIndependent_fin2]
    refine ⟨fun (he : d.U i *ᵥ η = 0) => hsi (by rw [he,dotProduct_zero]),?_⟩
    intro r hr
    change r • (d.U i *ᵥ η) = d.U j *ᵥ η at hr
    exact aux (kill_block hn ht J a y ha hy hya h j
      (by rw [← hr];exact Submodule.smul_mem _ _ hiy))

#print axioms live_pair
end R21.Pole
