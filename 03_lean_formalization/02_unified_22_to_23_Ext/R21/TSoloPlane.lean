import R21.TSingleAxis
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

def SoloAt (d : Alg21 K) (c : PhysicalAtom d.rotate) (ξ i : Fin 21) (η : ProfileCol K) : Prop :=
  ∃ u J a y h f, StableInput d η u J a y h f ∧
    d.U ξ *ᵥ η ≠ 0 ∧ d.U ξ *ᵥ η ∈ Submodule.span K {y} ∧ h ⬝ᵥ c.first ≠ 0 ∧
    d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧ ∀ j ∈ c.support, j ≠ i → d.V j *ᵥ (J.val *ᵥ a) = 0

theorem solo_pivot [IsAlgClosed K] (hn : η ≠ 0)
    (c : PhysicalAtom d.rotate) (ξ i : Fin 21) (hs : SoloAt d c ξ i η)
    (hy' : c.last ⬝ᵥ (d.U ξ *ᵥ η) ≠ 0) :
    PivotAt d c i false η ∧ d.U ξ *ᵥ η ∈ Submodule.span K {d.U i *ᵥ η} := by
  obtain ⟨u,J,a,y,h,f,hI,hne,hY,hp,_,hV⟩ := hs
  have hkeep := hI
  obtain ⟨core,b,_,_,_,hf,ht,ha,hy,_,_,_,_,_,hE,_⟩ := hI
  let D := d.rescale u
  let C := shifted c u
  have haxis : AxisForm D η J a y := fun T hT => (hE T).mp hT
  obtain ⟨w,hw⟩ := free_word D η hn core hf ht (b.rescale u)
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp hY
  have hsy : C.last ⬝ᵥ y ≠ 0 := fun hz => hy' (by
    rw [← hm,dotProduct_smul,show c.last ⬝ᵥ y = 0 from hz,smul_zero])
  have hi := single_axis hn J a y ha hy haxis w hw C hsy i (by rw [shifted_support];exact hV)
  have hi' := (Submodule.span K {y}).smul_mem (u i : K) hi
  change (u i : K) • (((↑((u i)⁻¹) : K) • d.U i) *ᵥ η) ∈ _ at hi'
  rw [smul_mulVec,smul_smul,Units.mul_inv,one_smul] at hi'
  have hi0 : d.U i *ᵥ η ≠ 0 := by
    intro h0
    have h1 := core.one_mem
    rw [hf] at h1
    obtain ⟨r,hr⟩ := D.exists_normalizing_row η hn h1
    have hh := hr i
    change r ⬝ᵥ (((↑((u i)⁻¹) : K) • d.U i) *ᵥ η) = 1 at hh
    rw [smul_mulVec,h0,smul_zero,dotProduct_zero] at hh
    exact zero_ne_one hh
  refine ⟨⟨u,J,a,y,h,f,hkeep,hi0,hi',by simpa using hp⟩,?_⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi'
  have hr0 : r ≠ 0 := fun h0 => hi0 (by rw [← hr,h0,zero_smul])
  exact Submodule.mem_span_singleton.mpr ⟨m/r,by rw [← hr,smul_smul,div_mul_cancel₀ _ hr0,hm]⟩

theorem solo_plane [IsAlgClosed K] (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ i : Fin 21) (hi : i ∈ c.support) (hξ : 2 ≤ (d.U ξ).rank)
    (hd : R21.Joint.Dense (fun η => η ≠ 0 ∧ W72Generic d η ∧ SoloAt d c ξ i η)) :
    c.last ᵥ* d.U ξ = 0 := by
  by_contra hn
  have hne : readForm (d.U ξ) c.last ≠ 0 := by
    intro h0
    apply hn
    funext j
    have hh := DFunLike.congr_fun h0 (Pi.single j 1)
    change c.last ⬝ᵥ (d.U ξ *ᵥ Pi.single j 1) = 0 at hh
    rwa [dotProduct_mulVec,dotProduct_single,mul_one] at hh
  have hD := dense_avoid hd _ hne
  have hlow : (d.U i).rank ≤ 1 := by
    apply pivot_on_anchor c e i hi
    intro q hq
    obtain ⟨t,ht,⟨ht0,hg,hs⟩,h⟩ := hD q hq
    exact ⟨t,ht,ht0,hg,(solo_pivot ht0 c ξ i hs h).1⟩
  let M := (d.U i).mulVecLin.range
  obtain ⟨q,hq,hgood⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => d.U ξ) (fun _ : Unit => M)
  obtain ⟨t,ht,⟨ht0,_,hs⟩,h⟩ := hD q hq
  have hm : Submodule.span K {d.U i *ᵥ t} ≤ M :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨t,rfl⟩
  have he : d.U ξ *ᵥ t ∈ M := hm (solo_pivot ht0 c ξ i hs h).2
  have hle : (d.U ξ).mulVecLin.range ≤ M := by
    rintro _ ⟨v,rfl⟩
    exact hgood t ht () () he v
  have hh := Submodule.finrank_mono hle
  unfold M at hh
  rw [Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin] at hh
  omega

#print axioms solo_pivot
#print axioms solo_plane
end R21.Pole
