import R21.TBlind
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem blind_row (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (ht : profile d η = (2,4,1)) (h : AxisForm d η J a y)
    (b : PhysicalAtom d) (e : PhysicalAtom d.rotate.rotate)
    (hx : b.last ⬝ᵥ (J.val *ᵥ a) = 0)
    (n : ProfileCol K)
    (hz : ∀ C ∈ envelope d η, trace (vecMulVec e.first n * C) = 0) :
    ∃ r : K, n = r • a := by
  have hall (p : ProfileCol K) (hp : a ⬝ᵥ p = 0) : n ⬝ᵥ p = 0 := by
    by_contra hne
    obtain ⟨r,hr⟩ := parallel_from_squares J a p n e.first ha hp hne
      (fun q hq => hz _ (square_mem J a y ha hy ht h q (Or.inr hq)))
    have hnt : b.last ⬝ᵥ e.first ≠ 0 := (e.inter_nonempty_iff b).mp (adjacent e b)
    exact hnt (by rw [hr,dotProduct_smul,hx,smul_zero])
  have hd := finrank_coordinateHyperplane_add_one a ha
  rw [Fintype.card_fin] at hd
  have h2 : finrank K (coordinateHyperplane a) = 2 := Nat.add_right_cancel hd
  obtain ⟨u,hu,v,hv,hi⟩ := independent_in_plane _ h2.ge
  exact two_q_annihilators_detect_line a u v n ha hu hv hi (hall u hu) (hall v hv)

theorem live (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y) (b : PhysicalAtom d) (e : PhysicalAtom d.rotate.rotate)
    (hx : b.last ⬝ᵥ (J.val *ᵥ a) = 0)
    (k : Fin 21) (hk : k ∈ b.support) (he : k ∈ e.support)
    (w : firstD d η) (hw : w.val k = 0)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0) :
    ∃ i ∈ e.support, i ≠ k ∧ w.val i ≠ 0 := by
  by_contra! hall
  obtain ⟨v,hv⟩ := e.exists_basis
  have aux (i : e.support) (hi : i.val ≠ k) : ∃ r : K, r ≠ 0 ∧ v i = r • a := by
    have hn' : i.val ∉ b.support := fun hb =>
      hi (adjacent_unique e b ⟨i.property,hb⟩ ⟨he,hk⟩)
    have hh : d.W i.val = vecMulVec e.first (v i) := hv i
    obtain ⟨r,hr⟩ := blind_row J a y ha hy ht h b e hx (v i) (by
      intro C hC
      rw [← hh]
      exact blind hn c hf ht b k hk w hw hfree i.val hn' (hall _ i.property hi) C hC)
    exact ⟨r,fun h0 => v.ne_zero i (by rw [hr,h0,zero_smul]),hr⟩
  obtain ⟨i,hi,hik⟩ : ∃ i ∈ e.support, i ≠ k := by
    by_contra! hh
    have hl : e.support ⊆ {k} := fun i h => hh i h
    have hc := Set.ncard_le_ncard hl (Set.toFinite _)
    rw [show e.support.ncard = 3 from e.card_support,Set.ncard_singleton] at hc
    omega
  have hle : e.support ⊆ {k,i} := by
    intro j hj
    by_cases hjk : j = k
    · exact Or.inl hjk
    right
    change j = i
    by_contra hne
    let x : e.support := ⟨i,hi⟩
    let z : e.support := ⟨j,hj⟩
    have hzx : z ≠ x := fun eq => hne (congrArg Subtype.val eq)
    obtain ⟨r,_,hr⟩ := aux x hik
    obtain ⟨t,ht0,ht'⟩ := aux z hjk
    have heq : t • v x = r • v z := by rw [hr,ht',smul_comm]
    have ht'' := congrArg (v.coord x) heq
    simp only [map_smul,Basis.coord_apply,v.repr_self_apply,ite_true,if_neg hzx,
      if_neg hzx.symm,smul_eq_mul,mul_one,mul_zero] at ht''
    exact ht0 ht''
  have hc := Set.ncard_le_ncard hle (Set.toFinite _)
  rw [show e.support.ncard = 3 from e.card_support,Set.ncard_pair hik.symm] at hc
  omega

#print axioms blind_row
#print axioms live
end R21.Pole
