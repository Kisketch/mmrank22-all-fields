import R21.EXInverse
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} [IsAlgClosed K]
namespace Defect
variable (p : Defect d η)

theorem three (hg : General d η) (hs : Safe d η)
    (i j k : Fin 21) (hi : i ∈ p.highSet) (hj : j ∈ p.highSet) (hk : k ∈ p.highSet)
    (t : K) (he : p.slice.param i = p.slice.param j + t * (p.slice.param k - p.slice.param j)) :
    p.invAt hg i = p.invAt hg j + t • (p.invAt hg k - p.invAt hg j) := by
  let v : Fin 3 → Fin 21 := ![i,j,k]
  have hm (a : Fin 3) : v a ∈ p.highSet := by
    fin_cases a
    · exact hi
    · exact hj
    · exact hk
  let h := fun a => p.units hg (v a) (hm a)
  let S := Submodule.span K (Set.range fun a => (h a).unit.inv)
  have hin (a : Fin 3) : p.invAt hg (v a) ∈ S := by
    rw [invAt,dif_pos (hm a)]
    exact S.smul_mem _ (Submodule.subset_span ⟨a,rfl⟩)
  apply sub_eq_zero.mp
  apply hs v h _ (S.sub_mem (hin 0) (S.add_mem (hin 1) (S.smul_mem _ (S.sub_mem (hin 2) (hin 1)))))
  intro y
  change (p.invAt hg i - (p.invAt hg j + t • (p.invAt hg k - p.invAt hg j))) *ᵥ y ∈ K ∙ η
  obtain ⟨ha,hb⟩ := p.pull hg i hi i y
  obtain ⟨hc,hd⟩ := p.pull hg j hj i y
  obtain ⟨hf,hh⟩ := p.pull hg k hk i y
  apply p.along hg i hi
  · change p.firstLin i _ = 0
    rw [sub_mulVec,add_mulVec,smul_mulVec,sub_mulVec,map_sub,map_add,map_smul,map_sub]
    simp only [firstLin,LinearMap.coe_mk,AddHom.coe_mk,ha,hc,hf,he,smul_eq_mul]
    ring
  · change p.secondLin i _ = 0
    rw [sub_mulVec,add_mulVec,smul_mulVec,sub_mulVec,map_sub,map_add,map_smul,map_sub]
    simp only [secondLin,LinearMap.coe_mk,AddHom.coe_mk,hb,hd,hh,he,smul_eq_mul]
    ring

theorem affine (hg : General d η) (hs : Safe d η) :
    ∃ A B : Box K, ∀ i ∈ p.highSet, p.invAt hg i = A + p.slice.param i • B := by
  obtain ⟨j,hj⟩ := p.high_nonempty
  by_cases hx : ∃ k ∈ p.highSet, p.slice.param k ≠ p.slice.param j
  · obtain ⟨k,hk,hne⟩ := hx
    let c := p.slice.param k - p.slice.param j
    let B := c⁻¹ • (p.invAt hg k - p.invAt hg j)
    refine ⟨p.invAt hg j - p.slice.param j • B,B,?_⟩
    intro i hi
    let t := (p.slice.param i - p.slice.param j) * c⁻¹
    have he : p.slice.param i = p.slice.param j + t * (p.slice.param k - p.slice.param j) := by
      change p.slice.param i = p.slice.param j + t * c
      unfold t
      rw [mul_assoc,inv_mul_cancel₀ (show c ≠ 0 from sub_ne_zero.mpr hne),mul_one,add_sub_cancel]
    calc
      p.invAt hg i = p.invAt hg j + (p.slice.param i - p.slice.param j) • B := by
        rw [p.three hg hs i j k hi hj hk t he]
        unfold t B
        rw [smul_smul]
      _ = _ := by rw [sub_smul];abel
  · push Not at hx
    refine ⟨p.invAt hg j,0,?_⟩
    intro i hi
    have he := p.three hg hs i j j hi hj hj 0 (by simp [hx i hi])
    simpa using he
end Defect
end R21.W
