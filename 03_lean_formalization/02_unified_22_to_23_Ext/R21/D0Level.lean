import R21.D0DoubleBasic

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem cut_rank (s : Set J) :
    finrank K (coordinateProjection K s).range = s.ncard := by
  classical
  have he : (coordinateProjection K s).range =
      (⊤ : Submodule K (J → K)).map (LinearMap.mulLeft K (coordinateProjection K s 1)) := by
    rw [Submodule.map_top]
    have h : coordinateProjection K s = LinearMap.mulLeft K (coordinateProjection K s 1) := by
      apply LinearMap.ext
      intro u
      change coordinateProjection K s u = coordinateProjection K s 1 * u
      rw [mul_comm, ← coordinateProjection_eq_mul]
    exact congrArg LinearMap.range h
  rw [he,full_times]
  congr 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem cost_pos {R : Submodule K (J → K)} {x : J → K} (hr : x ∈ R) (hx : x ≠ 0)
    (cost : supportCost R x) (s : Set J) (hs : ∀ i, x i ≠ 0 → i ∈ s) : 4 ≤ s.ncard := by
  classical
  have hm : x ∈ coordinateSection K R s := mem_coordinateSection.mpr
    ⟨hr,fun i hi => Classical.byContradiction fun hn => hi (hs i hn)⟩
  have hle := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
  rw [finrank_span_singleton hx] at hle
  have hl := (cost s hs).1
  omega

theorem local_value {A : Submodule K (J → K)} {x : J → K} (h1 : (1 : J → K) ∈ A)
    (hn : x ∉ K ∙ (1 : J → K)) (hx : x ∈ A) (hA : finrank K A = 2)
    (s : Set J) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (he : coordinateProjection K s 1 ∈ A) :
    ∃ c d : K, c ≠ d ∧ (∀ i ∈ s, x i = c) ∧ (∀ i ∈ sᶜ, x i = d) := by
  classical
  have hz : coordinateProjection K s 1 ∉ K ∙ (1 : J → K) := by
    intro h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ := ht
    have h1' := congrFun ha i
    have h2 := congrFun ha j
    simp [hi] at h1'
    simp [show j ∉ s from hj] at h2
    exact one_ne_zero (h1'.symm.trans h2)
  obtain ⟨a,b,h⟩ := axis_decompose h1 hA he hz hx
  refine ⟨a+b,b,?_,?_,?_⟩
  · intro h0
    have ha : a = 0 := add_right_cancel (h0.trans (zero_add b).symm)
    apply hn
    rw [h,ha,zero_smul,zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨b,rfl⟩
  · intro i hi
    rw [h];simp [hi]
  · intro i hi
    rw [h];simp [show i ∉ s from hi]

namespace DoubleChart
variable (C : DoubleChart K J)

theorem dual_W : C.flip.W = C.W := inf_comm C.Q C.P
theorem unitW : (1 : J → K) ∈ C.W := ⟨C.XP C.unitX,C.YQ C.unitY⟩

theorem one_of_W (he : C.X = C.Y) (hw : finrank K C.W = 3) (h : J → K)
    (hh : h ∈ C.W) (hn : h ∉ C.X) :
    C.W = K ∙ h ⊔ C.X ∧ C.L = C.W ∧ C.M = C.W := by
  have hX : C.X ≤ C.W := le_inf C.XP (he.le.trans C.YQ)
  have hs : K ∙ h ⊔ C.X ≤ C.W := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hh) hX
  have hl := C.L_dim (Or.inr hw)
  have hm : finrank K C.M = 3 := C.flip.L_dim (Or.inr (by rw [C.dual_W];exact hw))
  exact ⟨(Submodule.eq_of_le_of_finrank_eq hs (by rw [line_sum _ hn,C.rX,hw])).symm,
    (Submodule.eq_of_le_of_finrank_eq (show C.W ≤ C.L from le_inf inf_le_left C.W_le) (hw.trans hl.symm)).symm,
    (Submodule.eq_of_le_of_finrank_eq (show C.W ≤ C.M from le_inf inf_le_right C.W_le) (hw.trans hm.symm)).symm⟩

theorem h_exists (he : C.X = C.Y) (hw : finrank K C.W = 3) :
    ∃ h ∈ C.W, h ∉ C.X := by
  apply IsConcreteLE.not_le_iff_exists.mp
  intro h
  have ht := Submodule.finrank_mono h
  rw [hw,C.rX] at ht
  omega

theorem quotient_basis (t n : J → K) (ht : t ∈ C.P) (ht' : t ∉ C.R)
    (hn : n ∈ C.Q) (hn' : n ∉ C.R) (hr : finrank K C.R = 4) :
    C.B = K ∙ n ⊔ (K ∙ t ⊔ C.R) := by
  have hx : n ∉ K ∙ t ⊔ C.R := by
    intro h
    obtain ⟨a,w,hw,he⟩ := expand_one h
    have hz : (-a) • t + n ∈ C.R := by rw [he,neg_smul,← add_assoc,neg_add_cancel,zero_add];exact hw
    exact hn' (C.sep _ (C.P.smul_mem (-a) ht) _ hn hz).2
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [sup_le_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
      Submodule.span_singleton_le_iff_mem]
    exact ⟨C.Q_le hn,C.P_le ht,C.RB⟩
  · rw [add_two_vectors C.R ht' hx,hr,C.rB]

theorem split_B (s : Set J) (hr : finrank K C.R = 4)
    (hs : ∀ v ∈ C.R, coordinateProjection K s v ∈ C.R)
    (hX : ∀ i, C.x i ≠ 0 → i ∈ s) (hY : ∀ i, C.y i ≠ 0 → i ∈ s)
    (hx : ∀ i ∈ s, C.x i ≠ 0) (hy : ∀ i ∈ s, C.y i ≠ 0)
    (sameX : ∀ i ∈ s, ∀ j ∈ s, C.x i = C.x j)
    (sameY : ∀ i ∈ s, ∀ j ∈ s, C.y i = C.y j)
    (htNon : sᶜ.Nonempty) : False := by
  classical
  let f := coordinateProjection K s
  let L := coordinateSection K C.R s
  have hq (v) (hv : v ∈ C.Q) : f v ∈ L := by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 from by
      have hn : C.x ≠ 0 := fun h => C.nx (by rw [h];exact Submodule.zero_mem _)
      have := cost_pos (C.X_le C.xX) hn C.costX s hX
      omega)
    have he : f v = (C.x i)⁻¹ • (C.x*v) := by
      ext j
      by_cases hj : j ∈ s
      · have h' : C.x j = C.x i := sameX j hj i hi
        simp [f,hj,h', hx i hi]
      · have h0 : C.x j = 0 := Classical.byContradiction (fun h => hj (hX j h))
        simp [f,hj,h0]
    exact mem_coordinateSection.mpr ⟨by rw [he]; exact C.R.smul_mem _ (C.xQ v hv),
      fun j hj => by simp [f,hj]⟩
  have hp (v) (hv : v ∈ C.P) : f v ∈ L := by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 from by
      have hn : C.y ≠ 0 := fun h => C.ny (by rw [h];exact Submodule.zero_mem _)
      have := cost_pos (C.Y_le C.yY) hn C.costY s hY
      omega)
    have he : f v = (C.y i)⁻¹ • (C.y*v) := by
      ext j
      by_cases hj : j ∈ s
      · have h' : C.y j = C.y i := sameY j hj i hi
        simp [f,hj,h',hy i hi]
      · have h0 : C.y j = 0 := Classical.byContradiction (fun h => hj (hY j h))
        simp [f,hj,h0]
    exact mem_coordinateSection.mpr ⟨by rw [he]; exact C.R.smul_mem _ (C.yP v hv),
      fun j hj => by simp [f,hj]⟩
  obtain ⟨t,ht,ht'⟩ := IsConcreteLE.not_le_iff_exists.mp C.pOut
  obtain ⟨n,hn,hn'⟩ := IsConcreteLE.not_le_iff_exists.mp C.qOut
  have hle : f.range ≤ L * L := by
    rw [← Submodule.map_top, Submodule.map_le_iff_le_comap, ← C.total]
    apply sup_le
    · intro w hw
      rw [C.quotient_basis t n ht ht' hn hn' hr] at hw
      obtain ⟨a,u,hu,rfl⟩ := expand_one hw
      obtain ⟨b,z,hz,rfl⟩ := expand_one hu
      have hf : f z ∈ L := mem_coordinateSection.mpr ⟨hs z hz, fun j hj => by simp [f,hj]⟩
      have hmem : f (a • n + (b • t + z)) ∈ L := by
        rw [map_add,map_add,map_smul,map_smul]
        exact L.add_mem (L.smul_mem _ (hq _ hn)) (L.add_mem (L.smul_mem _ (hp _ ht)) hf)
      have he : f (a • n + (b • t + z)) = f (a • n + (b • t + z)) * f 1 := by
        ext j
        by_cases hj : j ∈ s <;> simp [f,hj]
      change f _ ∈ L * L
      rw [he]
      exact Submodule.mul_mem_mul hmem (hp _ (C.XP C.unitX))
    · apply Submodule.mul_le.mpr
      intro v hv w hw
      change coordinateProjection K s (v*w) ∈ L * L
      rw [cut_mul]
      exact Submodule.mul_mem_mul (hp v hv) (hq w hw)
  have ht' := Submodule.finrank_mono hle
  rw [show f = coordinateProjection K s from rfl, cut_rank] at ht'
  have hb := C.costX s hX
  change finrank K L + 3 ≤ s.ncard ∧ (finrank K L + 3 = s.ncard → s.ncard ≤ 4) at hb
  have hk := finrank_coordinateSection_add_compl C.R s hs
  have hd : (1 : J → K) ∉ L := by
    obtain ⟨i,hi⟩ := htNon
    intro h
    exact one_ne_zero ((mem_coordinateSection.mp h).2 i hi)
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (show L < C.R from lt_of_le_of_ne inf_le_left (fun he => hd (he.ge C.oneR)))
  have h3 := square_budget 3 L (by omega)
  have h2 := square_budget 2 L
  have h1 := square_budget 1 L
  have h0 := square_budget 0 L
  change 2 * finrank K (L*L : Submodule K (J → K)) ≤ 12 at h3
  change finrank K L ≤ 2 → 2 * finrank K (L*L : Submodule K (J → K)) ≤ 6 at h2
  change finrank K L ≤ 1 → 2 * finrank K (L*L : Submodule K (J → K)) ≤ 2 at h1
  change finrank K L ≤ 0 → 2 * finrank K (L*L : Submodule K (J → K)) ≤ 0 at h0
  omega

end DoubleChart
end Kernel21.D0