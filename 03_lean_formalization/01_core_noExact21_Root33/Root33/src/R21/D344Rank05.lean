import R21.D0DoubleD4

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.DoubleChart

variable {K J : Type*} [Field K] [Fintype J] (C : DoubleChart K J)

theorem small_witness05 (hd : C.X ≠ C.Y) (_hY : C.Y ≤ C.P)
    (hzero : ∃ i, C.x i = 0)
    (hle : C.Q.map (LinearMap.mulLeft K C.x) ≤ C.X ⊔ C.Y) :
    ∃ w ∈ C.Y, w ∉ C.X ∧ finrank K (C.Q.map (LinearMap.mulLeft K w)) ≤ 2 := by
  classical
  obtain ⟨i, hi⟩ := hzero
  let F := C.Q.map (LinearMap.mulLeft K C.x)
  change F ≤ C.X ⊔ C.Y at hle
  have vanishes (v : J → K) (hv : v ∈ F) : v i = 0 := by
    obtain ⟨q, _, rfl⟩ := hv
    change C.x i * q i = 0
    rw [hi, zero_mul]
  have unit_not_mem : (1 : J → K) ∉ F := by
    intro h
    have hz := vanishes 1 h
    change (1 : K) = 0 at hz
    exact one_ne_zero hz
  have x_mem : C.x ∈ F := ⟨1, C.YQ C.unitY, by change C.x * 1 = C.x; rw [mul_one]⟩
  have x_span_mem : K ∙ C.x ≤ C.X :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr C.xX
  have unit_span_X : K ∙ (1 : J → K) ≤ C.X :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr C.unitX
  have unit_span_Y : K ∙ (1 : J → K) ≤ C.Y :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr C.unitY
  have unit_ne : (1 : J → K) ≠ 0 := by
    intro h
    have he : (1 : K) = 0 := congrFun h i
    exact one_ne_zero he
  have X_eq : C.X = K ∙ C.x ⊔ K ∙ (1 : J → K) :=
    (Submodule.eq_of_le_of_finrank_eq (sup_le x_span_mem unit_span_X)
      (by rw [line_sum _ C.nx, finrank_span_singleton unit_ne, C.rX])).symm
  have x_not_Y : C.x ∉ C.Y := by
    intro hx
    have hXY : C.X ≤ C.Y := by
      rw [X_eq]
      exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) unit_span_Y
    exact hd (Submodule.eq_of_le_of_finrank_eq hXY (C.rX.trans C.rY.symm))
  have sup_eq : C.X ⊔ C.Y = K ∙ C.x ⊔ C.Y := by
    rw [X_eq, sup_assoc, sup_eq_right.mpr unit_span_Y]
  have rank_sup : finrank K (C.X ⊔ C.Y : Submodule K (J → K)) = 3 := by
    rw [sup_eq, line_sum _ x_not_Y, C.rY]
  have rank_F : finrank K F ≤ 2 := by
    have hsub : K ∙ (1 : J → K) ⊔ F ≤ C.X ⊔ C.Y :=
      sup_le (unit_span_X.trans le_sup_left) hle
    have hdim := Submodule.finrank_mono hsub
    rw [line_sum _ unit_not_mem, rank_sup] at hdim
    omega
  obtain ⟨v, hv, hv_not_line⟩ := IsConcreteLE.not_le_iff_exists.mp C.x_nonlinear
  change v ∈ F at hv
  have hv_not_X : v ∉ C.X := by
    intro h
    rw [X_eq] at h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hb
    have hz := congrFun hab i
    have hd0 : d = 0 := by simpa [hi, vanishes v hv] using hz
    apply hv_not_line
    rw [← hab, hd0, zero_smul, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have hv_sup := hle hv
  rw [sup_eq] at hv_sup
  obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hv_sup
  have haF : a ∈ F := (Submodule.span_singleton_le_iff_mem _ _).mpr x_mem ha
  have hwF : w ∈ F := by simpa using F.sub_mem hv haF
  refine ⟨w, hw, fun hwX => hv_not_X (C.X.add_mem (x_span_mem ha) hwX), ?_⟩
  obtain ⟨q, _, rfl⟩ := hwF
  have hfactor :
      C.Q.map (LinearMap.mulLeft K (C.x * q)) ≤ F.map (LinearMap.mulLeft K q) := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨C.x * r, ⟨r, hr, rfl⟩, ?_⟩
    change q * (C.x * r) = (C.x * q) * r
    ac_rfl
  exact (Submodule.finrank_mono hfactor).trans
    ((Submodule.finrank_map_le _ _).trans rank_F)

end Kernel21.D0.DoubleChart

#print axioms Kernel21.D0.DoubleChart.small_witness05
