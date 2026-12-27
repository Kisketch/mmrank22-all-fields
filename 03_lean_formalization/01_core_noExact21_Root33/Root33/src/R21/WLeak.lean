import R21.WKSize
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

noncomputable abbrev vs (d : Full K) (O : Set (Fin 21)) := Submodule.span K (d.V '' O)

namespace Frame
variable (f : Frame d η)

def O (w : f.S₁) := {i | w.val i ≠ 0}

theorem inside (w : f.S₁) : f.O w ⊆ f.J :=
  fun i hi => by by_contra hn; exact hi (f.onS₁ w.val w.property i hn)

theorem feed_support (w : f.S₁) (v : (f.feed w).range) :
    v.val.val ∈ sel (f.O w) := by
  intro j hj
  obtain ⟨y,hy⟩ := v.property
  rw [← hy]
  change w.val j * f.x j * f.r y j = 0
  have hz : w.val j = 0 := by simpa [O] using hj
  rw [hz,zero_mul,zero_mul]

theorem feed_rel (w : f.S₁) (hw : w ∈ f.pair.ker) (v : (f.feed w).range) :
    readV d v.val.val = 0 ∧ readV d (v.val.val*f.t) = 0 := by
  have h := LinearMap.mem_ker.mp (f.null_feed w hw v.property)
  constructor
  · exact funext fun i => congrArg Prod.fst (congrFun h i)
  · exact funext fun i => congrArg Prod.snd (congrFun h i)

noncomputable def leak (w : f.S₁) :
    ((f.feed w).range × (f.feed w).range) →ₗ[K] sel (K := K) (f.O w) where
  toFun p := ⟨p.1.val.val + p.2.val.val * f.t, by
    intro j hj
    rw [Pi.add_apply,Pi.mul_apply,f.feed_support w p.1 j hj,f.feed_support w p.2 j hj,
      zero_mul,zero_add]⟩
  map_add' := by intros;apply Subtype.ext;simp [add_mul,add_add_add_comm]
  map_smul' := by intros;apply Subtype.ext;simp [smul_add,smul_mul_assoc]

theorem leak_inj [IsAlgClosed K] (w : f.S₁) (hw : w ∈ f.pair.ker) :
    Function.Injective (f.leak w) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ he
  have hh : a.val.val + b.val.val*f.t = 0 := congrArg Subtype.val he
  have hn : b.val.val * f.t = -a.val.val := eq_neg_of_add_eq_zero_right hh
  obtain ⟨hb,hb'⟩ := f.feed_rel w hw b
  have hz := f.triple_zero _ b.val.property hb hb' (by
    rw [hn,neg_mul,map_neg,(f.feed_rel w hw a).2,neg_zero])
  rw [hz,zero_mul,add_zero] at hh
  exact Prod.ext (Subtype.ext (Subtype.ext hh)) (Subtype.ext (Subtype.ext hz))

private theorem pairRank (k X : Type*) [Field k] [AddCommGroup X] [Module k X] [FiniteDimensional k X] :
    finrank k (X × X) = 2 * finrank k X := by rw [Module.finrank_prod,two_mul]

theorem leak_cost [IsAlgClosed K] (w : f.S₁) (hw : w ∈ f.pair.ker) :
    finrank K (vs d (f.O w)) + 2 * finrank K (f.feed w).range ≤ (f.O w).ncard := by
  let g := (readV d).domRestrict (sel (K := K) (f.O w))
  have hle : vs d (f.O w) ≤ g.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hs : (Pi.single i 1 : Word K) ∈ sel (f.O w) := by
      intro j hj
      have hn : j ≠ i := by intro e;exact hj (e.symm ▸ hi)
      simp [hn]
    refine ⟨⟨Pi.single i 1,hs⟩,?_⟩
    change readV d (Pi.single i 1) = _
    simp [readV,Fintype.linearCombination_apply,Pi.single_apply]
  have hk : (f.leak w).range ≤ g.ker := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change readV d (a.val.val + b.val.val*f.t) = 0
    rw [map_add,(f.feed_rel w hw a).1,(f.feed_rel w hw b).2,zero_add]
  have ht := Submodule.finrank_mono hk
  rw [LinearMap.finrank_range_of_inj (f.leak_inj w hw)] at ht
  have ht2 := (pairRank K (f.feed w).range).ge.trans ht
  exact (Nat.add_le_add (Submodule.finrank_mono hle) ht2).trans
    (g.finrank_range_add_finrank_ker.le.trans (sel_le _))

end Frame
end R21.W
