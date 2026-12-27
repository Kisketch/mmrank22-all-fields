import R21.SLocal

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W}

theorem dim_image (T : Submodule K (Vec K)) (J : Finset (Fin 21))
    (m : Vec K →ₗ[K] (J → K)) (s : Vec K) (hs : s ≠ 0) (h : m s = 0) (ht : s ∈ T) :
    finrank K (T.map m) + 1 ≤ finrank K T := by
  have hd := (m.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq T,
    Submodule.map_comap_subtype] at hd
  have hle : (K ∙ s) ≤ T ⊓ m.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨ht,h⟩
  have hh := Submodule.finrank_mono hle
  rw [finrank_span_singleton hs] at hh
  omega

namespace Frame
variable (f : Frame d)

include f in
theorem surj : Function.Surjective (B d) := by
  apply outer_synthesis
  intro y v
  obtain ⟨k,hk⟩ := f.ext_read v
  exact ⟨_,hk y⟩

include f in
theorem ker_dim : finrank K (B d).ker = 5 := by
  have h := (B d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr f.surj,finrank_top,Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe,d.size,show finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at h
  omega

theorem N_dim : finrank K f.N = 4 ∨ finrank K f.N = 5 := by
  have h := Submodule.finrank_mono f.subN
  have ht := Submodule.finrank_mono (show f.N ≤ (B d).ker from fun _ hk => hk.1)
  rw [f.dims.2.2] at h
  rw [f.ker_dim] at ht
  omega

theorem block_dims (i : d.J) :
    finrank K (f.D i) + finrank K (f.H i) = (f.g i).card ∧
    finrank K (f.Z i) ≤ finrank K (f.D i) ∧
    finrank K (f.D i) + 4 ≤ finrank K (f.Z i) + finrank K f.N := by
  simpa only [f.dims.2.2] using block_defect (B d) f.a f.L f.subN i

theorem Wbound [Infinite K] (i : d.J) : finrank K (f.H i) + 6 + finrank K f.N ≤ 14 :=
  weak_group_rank d.J V f.a i f.y f.base f.ext_read d.size

theorem Z_bound [Infinite K] (i : d.J) : finrank K (f.Z i) ≤ 2 := by
  let X := allowed (rowLine d.s ⊔ f.H i)
  let Y' := allowed (Y d ⊔ f.H i)
  have hl : f.Z i ≤ X.map f.P ⊔ Y'.map f.Q := by
    rintro _ ⟨h,hg⟩
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨_,⟨u,f.p_local i u v hg,rfl⟩,_,⟨v,f.q_local i u v hg,rfl⟩,rfl⟩
  have hu := Submodule.finrank_mono hl
  have hp := dim_image X d.J f.P d.s d.hs f.killP (allowed_row _ le_sup_left)
  have hq := dim_image Y' d.J f.Q d.t d.ht f.killQ (allowed_row _ (d.q_space.1.trans le_sup_left))
  have hx : 3 * finrank K X ≤ 3 + finrank K (f.H i) :=
    (allowed_dim _).trans ((sup_dim _ _).trans_eq (by rw [row_dim d.hs]))
  have hy : 3 * finrank K Y' ≤ 4 + finrank K (f.H i) :=
    (allowed_dim _).trans ((sup_dim _ _).trans (Nat.add_le_add_right d.q_space.2 _))
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (X.map f.P) (Y'.map f.Q)
  have hco := f.Wbound i
  have hN := f.N_dim
  omega

theorem bounds [Infinite K] (i : d.J) :
    (f.g i).card ≤ 6 ∧ finrank K (f.H i) + finrank K f.N ≤ 7 ∧
      finrank K (f.D i) ≤ 3 := by
  obtain ⟨he,_,hh⟩ := f.block_dims i
  have hw := f.Wbound i
  have hl := f.Z_bound i
  have hn := f.N_dim
  have hs : (f.g i).card ≤ 6 := by omega
  have hr : finrank K (f.H i) + 7 + finrank K f.N ≤ 14 :=
    strict_group_rank d.J V f.a i f.y f.base f.ext_read d.size hs (f.cap i)
  exact ⟨hs,by omega,by omega⟩

theorem small_group (i : d.J) (hh : finrank K (f.H i) ≤ 2) : f.Z i ≤ f.Q.range := by
  rintro _ ⟨h,hg⟩
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  have hu := f.p_local i u v hg
  rw [allowed_one _ le_sup_left d.hs (by
    have h1 := sup_dim (rowLine d.s) (f.H i)
    rw [row_dim d.hs] at h1
    omega),← f.p_ker] at hu
  rw [LinearMap.mem_ker.mp hu,zero_add]
  exact ⟨v,rfl⟩

theorem weak_line :
    ∃ E : Submodule K (d.J → K), finrank K E ≤ 1 ∧
      ∀ i, finrank K (f.H i) ≤ 2 → f.Z i ≤ E := by
  obtain ⟨F,ht,hf,hall⟩ := weak_rows (Y d) d.q_space.1 d.ht d.q_space.2
  have hd := dim_image F d.J f.Q d.t d.ht f.killQ ht
  refine ⟨F.map f.Q,by omega,?_⟩
  intro i hi k hk
  obtain ⟨v,rfl⟩ := f.small_group i hi hk
  exact ⟨v,hall (f.H i) hi (f.q_local i 0 v (by rw [map_zero,zero_add];exact hk.2)),rfl⟩

end Frame
end R21.S2
