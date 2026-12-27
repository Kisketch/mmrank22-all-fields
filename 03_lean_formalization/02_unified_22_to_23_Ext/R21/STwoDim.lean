import R21.SOutside

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2.Frame
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W}
  (f : Frame d)

theorem DN [Infinite K] : finrank K f.N = 4 := by rw [← f.joint_bound];exact f.dims.2.2

theorem DZ [Infinite K] (i : d.J) : f.D i = f.Z i := by
  unfold D Z
  rw [f.joint_bound]

theorem rank3 [Infinite K] (i : d.J) : finrank K (f.H i) ≤ 3 := by
  have := (f.bounds i).2.1
  rw [f.DN] at this
  omega

theorem double [Infinite K] (i : d.J) (ht : 2 ≤ finrank K (f.D i)) :
    ∃ u v : Vec K, f.P u ≠ 0 ∧ f.Q v ≠ 0 ∧ f.P u ∈ f.D i ∧ f.Q v ∈ f.D i ∧
      finrank K (f.D i) = 2 ∧ finrank K (f.H i) = 3 ∧ (f.g i).card = 5 := by
  let X := allowed (rowLine d.s ⊔ f.H i)
  let Y' := allowed (Y d ⊔ f.H i)
  have hl : f.D i ≤ X.map f.P ⊔ Y'.map f.Q := by
    rw [f.DZ]
    rintro _ ⟨h,hg⟩
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨_,⟨u,f.p_local i u v hg,rfl⟩,_,⟨v,f.q_local i u v hg,rfl⟩,rfl⟩
  have hu := Submodule.finrank_mono hl
  have hp := S2.dim_image X d.J f.P d.s d.hs f.killP (allowed_row _ le_sup_left)
  have hq := S2.dim_image Y' d.J f.Q d.t d.ht f.killQ (allowed_row _ (d.q_space.1.trans le_sup_left))
  have hx : 3 * finrank K X ≤ 3 + finrank K (f.H i) :=
    (allowed_dim _).trans ((sup_dim _ _).trans_eq (by rw [row_dim d.hs]))
  have hy : 3 * finrank K Y' ≤ 4 + finrank K (f.H i) :=
    (allowed_dim _).trans ((sup_dim _ _).trans (Nat.add_le_add_right d.q_space.2 _))
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (X.map f.P) (Y'.map f.Q)
  have hco := f.rank3 i
  have he := Submodule.eq_of_le_of_finrank_le hl (by omega)
  have hp0 : X.map f.P ≠ ⊥ := fun hz => by
    have hz' := Submodule.finrank_eq_zero.mpr hz
    omega
  have hq0 : Y'.map f.Q ≠ ⊥ := fun hz => by
    have hz' := Submodule.finrank_eq_zero.mpr hz
    omega
  obtain ⟨_,⟨u,hu',rfl⟩,hn⟩ := (X.map f.P).ne_bot_iff.mp hp0
  obtain ⟨_,⟨v,hv',rfl⟩,hm⟩ := (Y'.map f.Q).ne_bot_iff.mp hq0
  have hsize := (f.block_dims i).1
  refine ⟨u,v,hn,hm,?_,?_,by omega,by omega,by omega⟩
  · rw [he];exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hu')
  · rw [he];exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hv')

noncomputable def vary (k : d.J → K) : Vec K →ₗ[K] Mat K where
  toFun y := B d (f.mult f.l y k)
  map_add' u v := by
    rw [← map_add]
    congr 1
    funext j
    change _ * form f.l (U j) (u+v) * k j = _ * form f.l (U j) u * k j + _ * form f.l (U j) v * k j
    rw [map_add,mul_add,add_mul]
  map_smul' c v := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    funext j
    change _ * form f.l (U j) (c • v) * k j = c * (_ * form f.l (U j) v * k j)
    rw [map_smul,smul_eq_mul]
    ring

theorem p_inj (u : Vec K) (hu : f.P u ≠ 0) (y : Vec K)
    (hy : f.vary (f.P u) y ∈ rowLine d.s) : y = 0 := by
  have hh := f.p_read u 0 y
  rw [map_zero,add_zero] at hh
  have hm : vecMulVec y u ∈ rowLine d.s := by
    have ha := (rowLine d.s).add_mem hh hy
    change _ - B d (f.mult f.l y (f.P u)) + B d (f.mult f.l y (f.P u)) ∈ rowLine d.s at ha
    rwa [sub_add_cancel] at ha
  obtain ⟨z,hz⟩ := hm
  by_contra hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change y i ≠ 0 at hi
  have he : z i • d.s = y i • u := congrFun hz i
  apply hu
  apply LinearMap.mem_ker.mp
  rw [f.p_ker]
  exact Submodule.mem_span_singleton.mpr ⟨(y i)⁻¹ * z i, by rw [← smul_smul,he,inv_smul_smul₀ hi]⟩

theorem p_range (u : Vec K) (hu : f.P u ≠ 0) : finrank K (f.vary (f.P u)).range = 3 := by
  have hh : Function.Injective (f.vary (f.P u)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    exact f.p_inj u hu y (by rw [hy]; exact Submodule.zero_mem _)
  rw [LinearMap.finrank_range_of_inj hh,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem cancel_q [Infinite K] (i : d.J) (u : Vec K) (hu : f.P u ≠ 0) (hp : f.P u ∈ f.D i)
    (v : Vec K) (hv : f.Q v ∈ f.D i) (y : Vec K) : B d (f.mult f.l y (f.Q v)) = 0 := by
  have hle : (f.vary (f.P u)).range ≤ f.H i := by
    rintro _ ⟨z,rfl⟩
    exact f.full i _ (f.mul_mem i _ _ _ hp.2)
  have he := Submodule.eq_of_le_of_finrank_le hle ((f.rank3 i).trans_eq (f.p_range u hu).symm)
  have hm := f.full i _ (f.mul_mem i f.l y _ hv.2)
  rw [← he] at hm
  obtain ⟨z,hz⟩ := hm
  have h0 := f.p_inj u hu z (by rw [hz];exact f.q_clean _ ⟨v,rfl⟩ _)
  rw [← hz,h0,map_zero]

end R21.S2.Frame
