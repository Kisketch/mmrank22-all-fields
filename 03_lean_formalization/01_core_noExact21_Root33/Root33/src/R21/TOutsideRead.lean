import R21.TSecondImage
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem outside_read (hη : η ≠ 0) (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (k : Fin 21) (hk : k ∈ c.support)
    (hr : Rich d.rotate η) (i : Fin 21) (hi : i ∉ c.support) :
    LinearIndependent K ![d.V i *ᵥ η,c.first] := by
  obtain ⟨u,core,J,a,y,h,f,r,z,A,B,hF,_,_,_,_,_,_,_,_,_,_,_,hs,_⟩ := hr
  have heq : c.support = r.support := unique_support e b c r
  let D := d.rotate.rescale u
  have hm : D.U k *ᵥ η ∈ Submodule.span K {r.first} := by
    have hh : k ∈ r.support := heq ▸ hk
    rw [hs] at hh
    exact hh
  have hn : D.U k *ᵥ η ≠ 0 := by
    have hh := core.one_mem
    rw [hF] at hh
    obtain ⟨v,hv⟩ := D.exists_normalizing_row η hη hh
    exact fun hx => one_ne_zero ((hv k).symm.trans (by rw [hx,dotProduct_zero]))
  obtain ⟨v,hv⟩ := c.U_mem hk
  change vecMulVec c.first v = d.V k at hv
  have he : D.U k *ᵥ η = ((↑((u k)⁻¹) : K) * (v ⬝ᵥ η)) • c.first := by
    change ((↑((u k)⁻¹) : K) • d.V k) *ᵥ η = _
    rw [← hv,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,smul_smul]
  rw [he] at hm hn
  have hne : ((↑((u k)⁻¹) : K) * (v ⬝ᵥ η)) ≠ 0 := fun hh => hn (by rw [hh,zero_smul])
  have hp : c.first ∈ Submodule.span K {r.first} := by
    simpa only [inv_smul_smul₀ hne] using
      (Submodule.span K {r.first}).smul_mem ((↑((u k)⁻¹) : K) * (v ⬝ᵥ η))⁻¹ hm
  rw [linearIndependent_fin2]
  refine ⟨c.first_ne_zero,?_⟩
  intro m hm'
  change m • c.first = d.V i *ᵥ η at hm'
  apply hi
  rw [heq,hs]
  change ((↑((u i)⁻¹) : K) • d.V i) *ᵥ η ∈ Submodule.span K {r.first}
  rw [smul_mulVec,← hm']
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hp)

#print axioms outside_read
end R21.Pole
