import R21.WQuadratic
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)} {i : J}
namespace Slice
variable (s : Slice B H i)

theorem split_word (hl : s.Long) (hn : ¬ s.conic) :
    ∃ u ∈ H, IsPointWord B u ∧ u i ≠ 0 ∧
      ∀ j, u j ≠ 0 ↔ Active H j ∧ ¬ Active (cut H i) j := by
  obtain ⟨w,hw,hwi⟩ := s.act
  obtain ⟨a,b,he⟩ := s.reduce hl w hw
  let k := s.y i ^ 2 - s.x i * s.z i
  let u := k • w - (a • s.c + b • s.b)
  have hu : u ∈ H := H.sub_mem (H.smul_mem _ hw)
    (H.add_mem (H.smul_mem _ s.hc.1) (H.smul_mem _ s.hb.1))
  have hi : u i ≠ 0 := by
    have hb : s.b i = 0 := s.hb.2
    have hc : s.c i = 0 := s.hc.2
    have hk : k ≠ 0 := sub_ne_zero.mpr hn
    simpa [u,hb,hc] using mul_ne_zero hk hwi
  have hs (j : J) : u j ≠ 0 ↔ Active H j ∧ ¬ Active (cut H i) j := by
    constructor
    · intro hj
      refine ⟨⟨u,hu,hj⟩,?_⟩
      intro ha
      exact hj (sub_eq_zero.mpr (he j ha))
    · rintro ⟨⟨v,hv,hvj⟩,h⟩ hz
      have hm : v - (v i / u i) • u ∈ cut H i :=
        ⟨H.sub_mem hv (H.smul_mem _ hu),
          show v i - v i / u i * u i = 0 by rw [div_mul_cancel₀ _ hi,sub_self]⟩
      exact h ⟨_,hm,by simpa [hz] using hvj⟩
  refine ⟨u,hu,⟨fun e => hi (congrFun e i),?_⟩,hi,hs⟩
  intro m hm
  refine ⟨m i,?_⟩
  funext j
  by_cases hj : u j = 0
  · simp [hj]
  · obtain ⟨h1,h2⟩ := (hs j).mp hj
    change m j * u j = m i * u j
    rw [s.nodal j h1 h2 m hm]

theorem all_conic (hc : s.conic) (j : J) (hj : Active H j) :
    s.y j ^ 2 = s.x j * s.z j := by
  by_cases ha : Active (cut H i) j
  · obtain ⟨_,h1,h2⟩ := s.values j ha
    rw [h1,h2];ring
  · rw [s.nodal j hj ha s.y s.hy,s.nodal j hj ha s.x s.hx,s.nodal j hj ha s.z s.hz]
    exact hc

end Slice
end R21.W
