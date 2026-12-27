import R21.MixedSpan
set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem star_entry {K : Type*} [Field K] (e s : Fin 2 → Vec K)
    (p q r t : Vec K) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (ht : t ≠ 0)
    (a b c d : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ f g : Fin 2 → Vec K, (∀ i, f i ≠ 0) ∧ (∀ i, g i ≠ 0) ∧
      Stage.extra e f = a • vecMulVec (e 0) p + b • vecMulVec (e 1) q ∧
      (Stage.extra s g)ᵀ = c • vecMulVec r (s 0) + d • vecMulVec t (s 1) := by
  refine ⟨![a • p,b • q],![c • r,d • t],?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact smul_ne_zero ha hp
    · exact smul_ne_zero hb hq
  · intro i; fin_cases i
    · exact smul_ne_zero hc hr
    · exact smul_ne_zero hd ht
  · rw [smul_right_outer,smul_right_outer]; rfl
  · rw [Stage.extra_flip,smul_left_outer,smul_left_outer]; rfl

theorem choose_star {K : Type*} [Field K] (M : Finset (Fin 21)) (hm : M.card = 3)
    (V : Terms K) (l : M → K) (hl : ∀ i, l i ≠ 0)
    (hrel : ∀ c : M → K, (∑ i : M, c i • V i) = 0 ↔ ∃ k : K, k • l = c)
    (X Y : Mat K)
    (hspan : Submodule.span K (Set.range fun i : M => V i) = Submodule.span K {X,Y}) :
    ∃ i : M, ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ V i = a • X + b • Y := by
  have he : (fun i : M => V i) '' (↑(Finset.univ : Finset M) : Set M) =
      Set.range (fun i : M => V i) := by simp
  obtain ⟨i,_,h⟩ := mixed_complement_choice (Finset.univ : Finset M)
    (by rw [Finset.card_univ,Fintype.card_coe,hm]) (fun i : M => V i) l
    (fun i => iff_of_true (hl i) (Finset.mem_univ _)) hrel X Y (by rw [he,hspan])
  exact ⟨i,h⟩

theorem mixed_shape {K : Type*} [Field K] (U V W : Terms K)
    (J M : Finset (Fin 21)) (hm : M.card = 3)
    (e s : Fin 2 → Vec K) (u v : Fin 2 → Fin 3 → Vec K)
    (hpure : ∀ i ∉ J, i ∉ M → ∃ j k, U i = vecMulVec (e j) (u j k) ∧
      V i = vecMulVec (v j k) (s j))
    (a b l : M → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hl : ∀ i, l i ≠ 0)
    (hrel : ∀ c : M → K, (∑ i : M, c i • V i) = 0 ↔ ∃ k : K, k • l = c)
    (hcover : ∀ r s : K, ∃ i, a i / b i ≠ r ∧ a i / b i ≠ s)
    (hu : ∀ i : M, U i = (l i / b i) • vecMulVec (e 0) (u 0 2) +
      (l i / a i) • vecMulVec (e 1) (u 1 2))
    (hX : (∑ j : M, (l j * (a j / b j)) • V j) = vecMulVec (v 0 2) (s 0))
    (hY : (∑ j : M, (l j * (b j / a j)) • V j) = vecMulVec (v 1 2) (s 1))
    (hspan : Submodule.span K (Set.range fun i : M => V i) =
      Submodule.span K {vecMulVec (v 0 2) (s 0),vecMulVec (v 1 2) (s 1)})
    (hunu : ∀ j, u j 2 ≠ 0) (hvnu : ∀ j, v j 2 ≠ 0) : Shape U V W J e s := by
  obtain ⟨k,c,d,hc,hd,hk⟩ := choose_star M hm V l hl hrel _ _ hspan
  obtain ⟨f,g,hf,hg,hf',hg'⟩ := star_entry e s _ _ _ _ (hunu 0) (hunu 1) (hvnu 0) (hvnu 1)
    (l k / b k) (l k / a k) c d (div_ne_zero (hl k) (hb k)) (div_ne_zero (hl k) (ha k)) hc hd
  let P := paired e u (Stage.extra e f)
  let Q := fun i => (paired s v (Stage.extra s g) i)ᵀ
  let S := Submodule.span K (Set.range fun j => atom (P j) (Q j))
  have axis (j : Fin 2) (t : Fin 3) : atom (vecMulVec (e j) (u j t))
      (vecMulVec (v j t) (s j)) ∈ S := by
    apply Submodule.subset_span
    exact ⟨.inl (j,t),by simp [P,Q,paired,transpose_outer]⟩
  have star : atom (U k) (V k) ∈ S := by
    apply Submodule.subset_span
    exact ⟨.inr (),by
      change atom (Stage.extra e f) (Stage.extra s g)ᵀ = _
      rw [hf',hg',hu,hk]⟩
  have hsum : (∑ i : M, l i • V i) = 0 := (hrel l).mpr ⟨1,one_smul _ _⟩
  have hinside (i : Fin 21) (hi : i ∉ J) : atom (U i) (V i) ∈ S := by
    by_cases him : i ∈ M
    · have ht := mixed_triple_reduce (by rw [Fintype.card_coe,hm])
        (vecMulVec (e 0) (u 0 2)) (vecMulVec (e 1) (u 1 2))
        (fun j : M => U j) (fun j : M => V j) a b l ha hb hsum hu hcover k ⟨i,him⟩
      rw [hX,hY] at ht
      refine Submodule.span_le.mpr ?_ ht
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl|rfl|rfl
      · exact axis 0 2
      · exact axis 1 2
      · exact star
    · obtain ⟨j,t,hp,hq⟩ := hpure i hi him
      rw [hp,hq]; exact axis j t
  obtain ⟨R,T,hr⟩ := span_rewrite U V W J P Q hinside
  exact ⟨u,v,R,T,Or.inl ⟨f,g,hf,hg,hr⟩⟩

#print axioms mixed_shape
end R21.Outside
