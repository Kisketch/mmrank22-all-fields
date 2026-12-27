import R21.D4Reads05
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.FinalSpace.Reads
variable {K J : Type*} [Field K] [Fintype J] {C : FinalSpace K J}
  {x y h t n : J → K} (F : Reads C x y h t n)
include F

theorem square_x : x*x ∈ C.X := by
  have hxx := C.left (Submodule.mul_mem_mul F.hx (C.xd F.hx).2)
  have hxh := C.left (Submodule.mul_mem_mul F.hx F.hh.2)
  have hxn := C.left (Submodule.mul_mem_mul F.hx F.hn)
  obtain ⟨a,b,c,d,e,f,he⟩ := F.expand _ hxx
  have heval (i : Fin 6) (hi : i ≠ 3) :
      d*(if i = 1 then (1:K) else 0) + e*(if i = 4 then (1:K) else 0) +
      f*(if i = 2 then (1:K) else 0) = 0 := by
    have hb := F.readX _ hxh i hi
    have h1 : F.L i (h*h) = _ := F.dual i 1
    have h2 : F.L i (h*n) = _ := F.dual i 2
    have h4 : F.L i (h*t) = _ := F.dual i 4
    rw [← mul_assoc,he] at hb
    simp only [add_mul,smul_mul_assoc,one_mul,map_add,map_smul,smul_eq_mul] at hb
    rw [F.zero i _ (C.pR F.hh.1),F.onX _ _ F.hh.2,F.onY _ _ F.hh.1,
      mul_comm t h,mul_comm n h,h1,h2,h4] at hb
    simpa using hb
  have hd : d = 0 := by simpa using heval 1 (by decide)
  have he' : e = 0 := by simpa using heval 4 (by decide)
  have hf : f = 0 := by simpa using heval 2 (by decide)
  rw [hd,he',hf,zero_smul,zero_smul,zero_smul,add_zero,add_zero,add_zero] at he
  have hb := F.readX _ hxn 0 (by decide)
  have h0 : F.L 0 (y*n) = 1 := (F.dual 0 0).trans (if_pos rfl)
  rw [← mul_assoc,he] at hb
  simp only [add_mul,smul_mul_assoc,one_mul,map_add,map_smul,smul_eq_mul] at hb
  rw [F.zero 0 _ (C.qR F.hn),F.onX 0 _ F.hn,h0] at hb
  have hc : c = 0 := by simpa using hb
  rw [he,hc,zero_smul,add_zero]
  exact C.X.add_mem (C.X.smul_mem _ C.hx) (C.X.smul_mem _ F.hx)

theorem stable_Q (w : J → K) (hw : w ∈ C.Q) : x*w ∈ C.Q := by
  have hR : K ∙ t ⊔ C.Q = C.R := by
    have htQ : t ∉ C.Q := fun ht => F.nt ⟨F.ht,ht⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.pR F.ht)) C.qR
    · rw [line_sum _ htQ,C.rq,C.rr]
  have h0 := C.left (Submodule.mul_mem_mul F.hx hw)
  rw [← hR] at h0
  obtain ⟨c,z,hz,he⟩ := expand_one h0
  have h1 : F.L 3 (x*t) = 1 := (F.dual 3 3).trans (if_pos rfl)
  have h2 := F.zero 3 _ (C.left (Submodule.mul_mem_mul F.square_x hw))
  rw [mul_assoc,he,mul_add,mul_smul_comm,map_add,map_smul,h1,F.onX _ _ hz] at h2
  have hc : c = 0 := by simpa using h2
  rwa [he,hc,zero_smul,zero_add]

theorem stable_D (w : J → K) (hw : w ∈ C.D) : x*w ∈ C.D := by
  have hq := F.stable_Q w hw.2
  refine ⟨?_,hq⟩
  have hR : K ∙ n ⊔ C.P = C.R := by
    have hnP : n ∉ C.P := fun hn => F.nn ⟨hn,F.hn⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.qR F.hn)) C.pR
    · rw [line_sum _ hnP,C.rp,C.rr]
  have h0 := C.qR hq
  rw [← hR] at h0
  obtain ⟨c,z,hz,he⟩ := expand_one h0
  have h1 : F.L 0 (y*n) = 1 := (F.dual 0 0).trans (if_pos rfl)
  have h2 := F.readX _ (C.right (Submodule.mul_mem_mul hw.1 F.hy)) 0 (by decide)
  rw [← mul_assoc,he,add_mul,smul_mul_assoc,map_add,map_smul,mul_comm n y,mul_comm z y,
    h1,F.onY _ _ hz] at h2
  have hc : c = 0 := by simpa using h2
  rwa [he,hc,zero_smul,zero_add]

#print axioms square_x
#print axioms stable_Q
#print axioms stable_D
end Kernel21.D0.FinalSpace.Reads
