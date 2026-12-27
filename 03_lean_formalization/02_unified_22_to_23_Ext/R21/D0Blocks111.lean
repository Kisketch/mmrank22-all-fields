import R21.D0XY

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Mixed
variable {K J : Type*} [Field K] [Fintype J] {C : DoubleChart K J} (T : Mixed C)

theorem orthogonal_blocks (T : Mixed C) (full : C.P*C.Q = ⊤)
    (a : J → K) (ha : a ∈ C.F) (b : J → K) (hb : b ∈ C.G) : a*b = 0 := by
  obtain ⟨p,_,rfl⟩ := ha
  obtain ⟨q,_,rfl⟩ := hb
  change C.x*p*(C.y*q) = 0
  rw [mul_mul_mul_comm,T.xy_zero full,zero_mul]

theorem piece_id (T : Mixed C) (full : C.P*C.Q = ⊤)
    {u v : J → K} (hu : u ∈ C.F) (hv : v ∈ C.G) (he : u+v = 1) :
    (∀ a ∈ C.F, u*a = a) ∧ (∀ b ∈ C.G, v*b = b) := by
  constructor
  · intro a ha
    calc
      u*a = u*a + a*v := by rw [T.orthogonal_blocks full _ ha _ hv,add_zero]
      _ = (u+v)*a := by rw [add_mul,mul_comm a v]
      _ = a := by rw [he,one_mul]
  · intro b hb
    calc
      v*b = u*b + v*b := by rw [T.orthogonal_blocks full _ hu _ hb,zero_add]
      _ = (u+v)*b := by rw [add_mul]
      _ = b := by rw [he,one_mul]

theorem F_no_stability (full : C.P*C.Q = ⊤)
    (hf : ∀ z ∈ C.F, C.x*z ∈ C.F) (hh : ∀ z ∈ C.F, T.h*z ∈ C.F) : False := by
  classical
  let g := LinearMap.mulLeft K T.t
  let S := C.F.map g ⊔ C.F
  have hle : C.P * C.F ≤ S := by
    apply Submodule.mul_le.mpr
    intro a ha z hz
    rw [T.P_form] at ha
    obtain ⟨r,w,hw,rfl⟩ := expand_one ha
    obtain ⟨s,b,hb,rfl⟩ := expand_one hw
    obtain ⟨t,l,rfl⟩ := axis_decompose C.unitX C.rX C.xX C.nx hb
    rw [add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul]
    exact Submodule.mem_sup.mpr ⟨_,(C.F.map g).smul_mem _ ⟨_,hz,rfl⟩,_,C.F.add_mem
      (C.F.smul_mem _ (hh _ hz)) (C.F.add_mem (C.F.smul_mem _ (hf _ hz))
      (C.F.smul_mem _ hz)),rfl⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (C.F.map g) C.F
  have hb := (C.F_budget full).trans ((Submodule.finrank_mono hle).trans
    ((Nat.le_add_right _ _).trans hs.le))
  have hi := Submodule.finrank_map_le g C.F
  have hr := (T.FG full).2.2.1
  omega

theorem F_constant (full : C.P*C.Q = ⊤)
    {u v : J → K} (hu : u ∈ C.F) (hv : v ∈ C.G) (he : u+v = 1)
    (hn : C.x ∉ K ∙ u) : T.h*u ∈ K ∙ u := by
  classical
  obtain ⟨_, hfg, hdim, _⟩ := T.FG full
  obtain ⟨h1,h2⟩ := T.piece_id full hu hv he
  have h0 : u ≠ 0 := by
    intro h
    have h' := h1 _ C.Fx
    rw [h,zero_mul] at h'
    exact x0 C h'.symm
  have hhu : T.h*u ∈ C.F := by
    have hr := T.hR
    rw [← hfg] at hr
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hr
    rw [mul_comm,← hab,mul_add,h1 _ ha,T.orthogonal_blocks full _ hu _ hb,add_zero]
    exact ha
  have hx : C.x*T.h ∈ C.F := ⟨_,T.hW.2,rfl⟩
  by_contra hm
  apply T.F_no_stability full
  · intro z hz
    rw [two_fill h0 hm C.F hdim.le hu hhu] at hz
    obtain ⟨a,w,hw,rfl⟩ := expand_one hz
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [mul_add,mul_smul_comm,mul_smul_comm,← mul_assoc,mul_comm (C.x*T.h) u,h1 _ hx,
      mul_comm C.x u,h1 _ C.Fx]
    exact C.F.add_mem (C.F.smul_mem _ hx) (C.F.smul_mem _ C.Fx)
  · intro z hz
    rw [two_fill h0 hn C.F hdim.le hu C.Fx] at hz
    obtain ⟨a,w,hw,rfl⟩ := expand_one hz
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_comm T.h C.x]
    exact C.F.add_mem (C.F.smul_mem _ hx) (C.F.smul_mem _ hhu)

end Kernel21.D0.Mixed