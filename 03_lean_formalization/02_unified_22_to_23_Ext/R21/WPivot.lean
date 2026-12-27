import R21.WBasis
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)}

noncomputable def cut (H : Submodule K (J → K)) (i : J) :=
  H ⊓ (LinearMap.proj i : (J → K) →ₗ[K] K).ker

theorem cut_dim (i : J) (hi : Active H i) :
    finrank K (cut H i) + 1 = finrank K H := by
  let f := (LinearMap.proj i : (J → K) →ₗ[K] K).domRestrict H
  obtain ⟨b,hb,hbi⟩ := hi
  have hn : f ≠ 0 := fun he => hbi (DFunLike.congr_fun he ⟨b,hb⟩)
  have he := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  unfold f at he
  rw [LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq H,
    Submodule.map_comap_subtype] at he
  exact he

theorem cut_product (h1 : (1 : J → K) ∈ B) (i : J) (hi : Active H i)
    (he : finrank K (B * H) = 5) :
    finrank K (B * cut H i) ≤ 4 := by
  have hl : B * cut H i ≤ cut (B * H) i := by
    apply Submodule.mul_le.mpr
    intro m hm b hb
    have hz : b i = 0 := hb.2
    exact ⟨Submodule.mul_mem_mul hm hb.1,show m i * b i = 0 by rw [hz,mul_zero]⟩
  obtain ⟨b,hb,hbi⟩ := hi
  have hh := cut_dim (H := B * H) i ⟨b,by simpa using Submodule.mul_mem_mul h1 hb,hbi⟩
  have hf := Submodule.finrank_mono hl
  omega

structure Pencil (B H : Submodule K (J → K)) where
  b : J → K
  c : J → K
  x : J → K
  y : J → K
  z : J → K
  hb : b ∈ H
  hc : c ∈ H
  hx : x ∈ B
  hy : y ∈ B
  hz : z ∈ B
  basis₂ : LinearIndependent K ![b,c]
  basis₃ : LinearIndependent K ![x,y,z]
  full : ∀ j, Active H j → c j ≠ 0
  rec₁ : x*b = y*c
  rec₂ : y*b = z*c

theorem pencil_of_two [Infinite K] (hm : finrank K B = 3) (hd : finrank K H = 2)
    (hr : Regular B H) (he : finrank K (B * H) ≤ 4) : Nonempty (Pencil B H) := by
  let S : Set J := {j | Active H j}
  obtain ⟨c,hc,hh⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists H
    (fun i : S => LinearMap.proj i.val) (fun i => i.property)
  have hfull (i) (hi : Active H i) : c i ≠ 0 := hh ⟨i,hi⟩
  have hc0 : c ≠ 0 := by
    have hn : H ≠ ⊥ := by intro e;rw [e,finrank_bot] at hd;omega
    obtain ⟨m,hmem,hm0⟩ := H.ne_bot_iff.mp hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hm0
    exact fun e => hfull i ⟨m,hmem,hi⟩ (congrFun e i)
  have hlt : K ∙ c < H := lt_of_le_of_ne
    (by rw [Submodule.span_singleton_le_iff_mem];exact hc)
    (by intro e;rw [← e,finrank_span_singleton hc0] at hd;omega)
  obtain ⟨b,hb,hbc⟩ := exists_mem_notMem_of_lt hlt
  have hi : LinearIndependent K ![b,c] := by
    rw [linearIndependent_fin2]
    exact ⟨hc0,fun t ht => hbc (Submodule.mem_span_singleton.mpr ⟨t,ht⟩)⟩
  obtain ⟨x,hx,y,hy,z,hz,hx0,h1,h2⟩ := chain (hr.clean hm) hm he b c hb hc hc0
  exact ⟨⟨b,c,x,y,z,hb,hc,hx,hy,hz,hi,chain_basis (hr.clean hm) hb hc hi hx hy hx0 h1 h2,
    hfull,h1,h2⟩⟩

theorem pivot [Infinite K] (h1 : (1 : J → K) ∈ B) (hm : finrank K B = 3)
    (hd : finrank K H = 3) (he : finrank K (B * H) = 5)
    (i : J) (hi : Active H i) (hr : Regular B (cut H i)) :
    Nonempty (Pencil B (cut H i)) :=
  pencil_of_two hm (by have := cut_dim i hi;omega) hr (cut_product h1 i hi he)

end R21.W
