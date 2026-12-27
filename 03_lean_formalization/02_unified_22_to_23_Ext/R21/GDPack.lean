import R21.GDSub
import R21.GDScore

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

abbrev Pairs (K : Type*) [Field K] := ProfileCol K →ₗ[K] PairV K

noncomputable def packing (η x U V : ProfileCol K) : Triple (Rows η) →ₗ[K] Pairs K where
  toFun z := {
    toFun t := ((z.1.val ⬝ᵥ t) • U + (z.2.2.val ⬝ᵥ t) • x,
      (z.1.val ⬝ᵥ t) • V + (z.2.1.val ⬝ᵥ t) • x)
    map_add' := by intros;apply Prod.ext <;> simp [dotProduct_add,add_smul,add_add_add_comm]
    map_smul' := by intros;apply Prod.ext <;> simp [dotProduct_smul,smul_add,smul_smul] }
  map_add' := by intros;apply LinearMap.ext;intro t;apply Prod.ext <;>
    simp [add_dotProduct,add_smul,add_add_add_comm]
  map_smul' := by intros;apply LinearMap.ext;intro t;apply Prod.ext <;>
    simp [smul_dotProduct,smul_add,smul_smul]

theorem pack_inj (η x U V : ProfileCol K) (hi : LinearIndependent K ![U,x]) :
    Function.Injective (packing η x U V) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨l,D,R⟩ hz
  have hh (j : Fin 3) : l.val j = 0 ∧ R.val j = 0 ∧ D.val j = 0 := by
    have he := DFunLike.congr_fun hz (Pi.single j 1)
    have h1 : l.val j • U + R.val j • x = 0 := by
      simpa [packing] using congrArg Prod.fst he
    have h2 : l.val j • V + D.val j • x = 0 := by
      simpa [packing] using congrArg Prod.snd he
    obtain ⟨hl,hr⟩ := LinearIndependent.pair_iff.mp hi _ _ h1
    rw [hl,zero_smul,zero_add] at h2
    exact ⟨hl,hr,(smul_eq_zero.mp h2).resolve_right (hi.ne_zero 1)⟩
  exact Prod.ext (Subtype.ext (funext fun j => (hh j).1))
    (Prod.ext (Subtype.ext (funext fun j => (hh j).2.2))
      (Subtype.ext (funext fun j => (hh j).2.1)))

noncomputable def admissibleMaps (η : ProfileCol K) (H : Submodule K (PairV K)) :
    Submodule K (Pairs K) where
  carrier := {g | g η = 0 ∧ ∀ t, g t ∈ H}
  zero_mem' := ⟨rfl,fun _ => H.zero_mem⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨by rw [LinearMap.add_apply,hf.1,hg.1,zero_add],fun t => H.add_mem (hf.2 t) (hg.2 t)⟩
  smul_mem' := by
    intro c f hf
    exact ⟨by rw [LinearMap.smul_apply,hf.1,smul_zero],fun t => H.smul_mem _ (hf.2 t)⟩

theorem packing_mem (η x U V : ProfileCol K) (H : Submodule K (PairV K))
    (h0 : (U,V) ∈ H) (h1 : (x,0) ∈ H) (h2 : (0,x) ∈ H) :
    (packing η x U V).range ≤ admissibleMaps η H := by
  rintro _ ⟨⟨l,D,R⟩,rfl⟩
  constructor
  · have hx (z : Rows η) : z.val ⬝ᵥ η = 0 := by rw [dotProduct_comm];exact z.property
    simp [packing,hx]
  · intro t
    have h := H.add_mem (H.smul_mem (l.val ⬝ᵥ t) h0)
      (H.add_mem (H.smul_mem (R.val ⬝ᵥ t) h1) (H.smul_mem (D.val ⬝ᵥ t) h2))
    have he : packing η x U V (l,D,R) t = (l.val ⬝ᵥ t) • (U,V) +
        ((R.val ⬝ᵥ t) • (x,0) + (D.val ⬝ᵥ t) • (0,x)) := by
      apply Prod.ext <;> simp [packing]
    rw [he];exact h

theorem cross_mem (J : (Mat K)ˣ) (a y u v : ProfileCol K)
    (h : AxisForm d η J a y) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0) :
    let H := admissible (envelope d η) u v
    let x := J.val *ᵥ a
    (J.val *ᵥ u,J.val *ᵥ v) ∈ H ∧ (x,0) ∈ H ∧ (0,x) ∈ H := by
  intro H x
  have hkill (T : Mat K) (hT : T ∈ envelope d η) (w : ProfileCol K) (hw : y ⬝ᵥ w = 0) :
      (w ᵥ* T) ⬝ᵥ x = 0 := by
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (h T hT).2
    rw [← dotProduct_mulVec,show x = J.val *ᵥ a from rfl,mulVec_mulVec,← hk,
      dotProduct_smul,dotProduct_comm,hw,smul_zero]
  refine ⟨(admissible_iff _ _ _ _).mpr ?_,(admissible_iff _ _ _ _).mpr ?_,
    (admissible_iff _ _ _ _).mpr ?_⟩
  · intro T hT
    change (v ᵥ* T) ⬝ᵥ (J.val *ᵥ u) = (u ᵥ* T) ⬝ᵥ (J.val *ᵥ v)
    rw [dotProduct_mulVec,dotProduct_mulVec,vecMul_vecMul,vecMul_vecMul,
      ← mulVec_transpose,(h T hT).1,dotProduct_comm,Matrix.dotProduct_mulVec]
  · intro T hT
    exact (hkill T hT v hv).trans (dotProduct_zero _).symm
  · intro T hT
    exact (dotProduct_zero _).trans (hkill T hT u hu).symm

end R21.GD
