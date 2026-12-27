import R21.TJoint
set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]
abbrev FourScalars (K : Type*) := (K × K) × (K × K)

theorem four_coeff {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] FourScalars K) (q : V →ₗ[K] K)
    (hk : ∀ v, f v = 0 → q v = 0) :
    ∃ a b c e : K, ∀ v, a*(f v).1.1 + b*(f v).1.2 + c*(f v).2.1 + e*(f v).2.2 + q v = 0 := by
  let l := f.ker.liftQ q (show f.ker ≤ q.ker from fun v hv => hk v hv)
  let g := l.comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨h,hh⟩ := g.exists_extend
  have ht (v : V) : h (f v) = q v := by
    change h (f.rangeRestrict v).val = q v
    have he : h (f.rangeRestrict v).val = g (f.rangeRestrict v) := DFunLike.congr_fun hh (f.rangeRestrict v)
    rw [he]
    change l (f.quotKerEquivRange.symm (f.quotKerEquivRange (f.ker.mkQ v))) = q v
    rw [LinearEquiv.symm_apply_apply]
    rfl
  let a : FourScalars K := ((1,0),(0,0))
  let b : FourScalars K := ((0,1),(0,0))
  let c : FourScalars K := ((0,0),(1,0))
  let e : FourScalars K := ((0,0),(0,1))
  refine ⟨-h a,-h b,-h c,-h e,fun v => ?_⟩
  have he : (f v).1.1 • a + (f v).1.2 • b + (f v).2.1 • c + (f v).2.2 • e = f v := by
    ext <;> simp [a,b,c,e]
  have hw := congrArg h he
  simp only [map_add,map_smul,smul_eq_mul,ht] at hw
  rw [← hw]
  ring

theorem observe {V : Type*} [AddCommGroup V] [Module K V]
    (l m n : V →ₗ[K] ProfileCol K) (η h f : ProfileCol K)
    (hn : η ≠ 0) (hh : η ⬝ᵥ h = 0) (hf : η ⬝ᵥ f = 0)
    (hi : LinearIndependent K ![h,f])
    (hk : ∀ v, l v ∈ Submodule.span K {η} → m v ∈ Submodule.span K {η} →
       n v ∈ Submodule.span K {η}) :
    ∃ a b c e : K, ∀ v,
      a * (h ⬝ᵥ l v) + b * (h ⬝ᵥ m v) +
      c * (f ⬝ᵥ l v) + e * (f ⬝ᵥ m v) + f ⬝ᵥ n v = 0 := by
  let H := dotProductBilin K K h
  let F := dotProductBilin K K f
  let L := ((H.comp l).prod (H.comp m)).prod ((F.comp l).prod (F.comp m))
  apply four_coeff L (F.comp n)
  intro v hv
  have h0 (x : ProfileCol K) (h1 : h ⬝ᵥ x = 0) (h2 : f ⬝ᵥ x = 0) :
      x ∈ Submodule.span K {η} := by
    rw [dotProduct_comm] at h1 h2
    obtain ⟨k,hk⟩ := two_q_annihilators_detect_line η h f x hn hh hf hi h1 h2
    exact Submodule.mem_span_singleton.mpr ⟨k,hk.symm⟩
  have hl := h0 (l v) (congrArg (fun t => t.1.1) hv) (congrArg (fun t => t.2.1) hv)
  have hm := h0 (m v) (congrArg (fun t => t.1.2) hv) (congrArg (fun t => t.2.2) hv)
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hk v hl hm)
  change f ⬝ᵥ n v = 0
  rw [← hk,dotProduct_smul,dotProduct_comm,hf,smul_zero]

theorem band_observe (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (he : (profile d η).2.1 = 4) (a x y : ProfileCol K)
    (ha : a ≠ 0) (hxy : LinearIndependent K ![x,y])
    (hx : vecMulVec x a ∈ traceComplement (envelope d η))
    (hy : vecMulVec y a ∈ traceComplement (envelope d η))
    (h f : ProfileCol K) (hh : η ⬝ᵥ h = 0) (hf' : η ⬝ᵥ f = 0)
    (hi : LinearIndependent K ![h,f]) (T : Mat K) (ht : T ∈ traceComplement (envelope d η)) :
    ∃ b e g l : K, ∀ i : Fin 21,
      let Q := d.toCoefficients.physicalContraction η i
      b * (h ⬝ᵥ Q (vecMulVec x a)) + e * (h ⬝ᵥ Q (vecMulVec y a)) +
      g * (f ⬝ᵥ Q (vecMulVec x a)) + l * (f ⬝ᵥ Q (vecMulVec y a)) + f ⬝ᵥ Q T = 0 := by
  let W := sand d η
  let eval (A : Mat K) : W →ₗ[K] ProfileCol K := (LinearMap.applyₗ A).comp W.subtype
  have hband := (tight_band d η hn c hf he a x y ha hxy hx hy).2
  obtain ⟨b,e,g,l,hok⟩ := observe (K := K) (V := ↥W) (eval (vecMulVec x a)) (eval (vecMulVec y a)) (eval T)
    η h f hn hh hf' hi (fun (w : W) hw hw' => hband _ w.property hw hw' T ht)
  exact ⟨b,e,g,l,fun i => hok ⟨_,mem_sand d η i⟩⟩

#print axioms band_observe
#print axioms four_coeff
#print axioms observe
end R21.Joint
