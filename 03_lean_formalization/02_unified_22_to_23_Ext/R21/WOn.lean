import R21.WFrame
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {i : Fin 21}

theorem Five.on [Infinite K] (h : Five d η) (hp : PureOn d η)
    (s : Slice (M d η) (D d η) i) (hs : s.conic) : Nonempty (Frame d η) := by
  obtain ⟨k,hk⟩ := (Set.finite_range (fun j => -s.y j / s.z j)).exists_notMem
  let x := s.x + (2*k) • s.y + k^2 • s.z
  let y := s.y + k • s.z
  let t := fun j => y j / x j
  have hq (j : Fin 21) (hj : j ∈ G d η) : y j ^ 2 = x j * s.z j := by
    simp only [x,y,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination s.all_conic hs j hj
  have hn (j : Fin 21) (hj : j ∈ G d η) : x j ≠ 0 := by
    intro hx
    have h0 := hq j hj
    rw [hx,zero_mul] at h0
    have hy : y j = 0 := by simpa using h0
    change s.y j + k * s.z j = 0 at hy
    by_cases hz : s.z j = 0
    · rw [hz,mul_zero,add_zero] at hy
      have he : s.x j = 0 := by simpa [x,hy,hz] using hx
      obtain ⟨a,b,c,hr⟩ := s.rep h.dimM 1 h.one
      have hw := congrFun hr j
      simp [he,hy,hz] at hw
    · apply hk
      exact ⟨j,(div_eq_iff hz).mpr (by linear_combination -hy)⟩
  have h5 : finrank K (M d η * D d η) = 5 := h.dimE
  have h3 := h.dimD
  have ht := h.bound hp
  refine ⟨⟨h,hp,D d η,G d η,le_rfl,fun b hb j hj => ⟨b,hb,hj⟩,?_,by rw [h5];exact ht,by rw [h5,h3],by rw [h3];decide,
    x,y,s.z,t,(M d η).add_mem ((M d η).add_mem s.hx ((M d η).smul_mem _ s.hy))
      ((M d η).smul_mem _ s.hz),(M d η).add_mem s.hy ((M d η).smul_mem _ s.hz),
    s.hz,?_,hn,fun j hj => (div_mul_cancel₀ _ (hn j hj)).symm,?_⟩⟩
  · intro w
    exact ⟨fun hw => ⟨hw,keep h w
      (mem_conductor.mpr (fun m hm => Submodule.mul_mem_mul hm hw))⟩,fun hw => hw.1⟩
  · intro m hm
    obtain ⟨a,b,c,rfl⟩ := s.rep h.dimM m hm
    refine ⟨a,b-2*k*a,c-k*b+k^2*a,?_⟩
    funext j
    simp only [x,y,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro j hj
    have he : y j = t j * x j := (div_mul_cancel₀ _ (hn j hj)).symm
    have hp' := hq j hj
    rw [he] at hp'
    apply mul_left_cancel₀ (hn j hj)
    linear_combination -hp' 

end R21.W
