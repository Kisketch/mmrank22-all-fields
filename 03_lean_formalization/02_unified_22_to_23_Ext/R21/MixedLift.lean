import R21.MixedCorrection
set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

theorem mixed_lift_data {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (c : Chart K) (y₀ : Vec K)
    (hon : ∀ j : J, form c.x (U j) y₀ ≠ 0) (i : J)
    (R : Fin 2 → Fin 3 → Mat K) (Rstar Vstar : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Fin 3 → Vec K)
    (f : Fin 2 → Vec K →ₗ[K] K) (r : Fin 2 → Vec K)
    (hexp : MixedExpansion U V W J c.e c.s R Rstar Vstar u v f)
    (hstar : Vstar = vecMulVec (r 0) (c.s 0) + vecMulVec (r 1) (c.s 1))
    (hf : f 1 ≠ 0)
    (hg : ∀ j ∉ J, V j *ᵥ c.z = 0) (hout : ∀ j : J, V j *ᵥ c.z ≠ 0)
    (hd : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0) :
    let a := alpha J U c.x y₀
    let L := (readout J U W c.x y₀).comp (rows c.x).ker.subtype
    let D := L.range ⊓ supportedOn (stableGroup a i)
    LiftData (K := K) (D := D) (E := axisBlock U V J c.x y₀ i)
      (stableGroup a i).card := by
  intro a L D
  let B := readout J U W c.x y₀
  obtain ⟨C,hC⟩ := lift_section c.x B D inf_le_left
  let z := (c.coord.comp (evAt c.z)).comp C
  let o := (crossCoords c).comp C
  let ev := axisEv U V J c.x y₀ i c.z
  let S := supportedOn (K := K) (stableGroup a i)
  have hdiag (b : Fin 2) : B (vecMulVec (c.e b) (c.s b)) = 0 := by
    funext j
    change form c.x (U j) y₀ * Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0
    rw [hd,mul_zero]
  have hcs (d : D) : B (C d) ∈ S := by rw [(hC d).1]; exact d.property.2
  have hcols (d : D) : C d *ᵥ c.z = (z d).1 • c.e 0 + (z d).2 • c.e 1 :=
    in_columns c (C d) (hC d).2 c.z
  have hzero (d : D) (hz : z d = 0) : C d *ᵥ c.z = 0 := by
    rw [hcols,hz]; simp
  have hcross (d : D) (hz : z d = 0) :
      d.val = (o d).1 • B (vecMulVec (c.e 0) (c.s 1)) +
        (o d).2 • B (vecMulVec (c.e 1) (c.s 0)) :=
    (hC d).1.symm.trans (read_two_off c B hdiag (C d) (hC d).2 (hzero d hz))
  have hv : V i ∈ axisBlock U V J c.x y₀ i := by
    refine ⟨Pi.single i 1,?_⟩
    have he : block a i (Pi.single i 1) = Pi.single i 1 := by
      ext j
      change cut a ⊤ i (Pi.single i 1) j = _
      rw [stable_cut_apply]
      by_cases hj : j = i
      · subst j; simp [mem_stableGroup]
      · simp [hj]
    rw [LinearMap.comp_apply,he,synth_single]
  have hstar0 : Vstar *ᵥ c.z = 0 := by
    rw [hstar,Matrix.add_mulVec,outer_at,outer_at,c.killed,c.killed,zero_smul,zero_smul,add_zero]
  refine ⟨z,o,ev,?_,?_,?_,?_,?_⟩
  · intro h0
    apply hout i
    exact DFunLike.congr_fun h0 (⟨V i,hv⟩ : axisBlock U V J c.x y₀ i)
  · intro d hn
    apply localized_surjective U V W h J c.x y₀ hon i (C d) (hcs d) c.z hg
    intro h0
    apply hn
    change c.coord (C d *ᵥ c.z) = 0
    rw [h0,map_zero]
  · intro d hne hz
    have hno : o d ≠ 0 := by
      intro he
      apply hne
      apply Subtype.ext
      have hx := hcross d hz
      rw [he] at hx
      simpa using hx
    refine ⟨hno,?_⟩
    by_cases hm : (o d).1 = 0
    · have hm' : (o d).2 ≠ 0 := fun he => hno (Prod.ext hm he)
      refine ⟨axisTest U V J c.x y₀ i c.z (c.t 0),Vstar *ᵥ c.t 0,?_⟩
      apply mixed_correction U V W h J c y₀ hon i R Rstar Vstar u v f hexp hstar0
        (C d) (hcs d) (hzero d hz) 1 0 (by decide) (o d).2 hm'
      intro A y ha
      rw [in_columns c (C d) (hC d).2,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,ha,ha]
      simp
      <;> rfl
    · refine ⟨axisTest U V J c.x y₀ i c.z (c.t 1),Vstar *ᵥ c.t 1,?_⟩
      apply mixed_correction U V W h J c y₀ hon i R Rstar Vstar u v f hexp hstar0
        (C d) (hcs d) (hzero d hz) 0 1 (by decide) (o d).1 hm
      intro A y ha
      rw [in_columns c (C d) (hC d).2,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,ha,ha]
      simp
      <;> rfl
  · exact lifted_pair_reads U V W h J c.x y₀ hon i c.z hg z C hcs
      (c.e 0) (c.e 1) hcols c.pair
  · intro he ho
    apply mixed_local_off_diagonal U V W h J c.x y₀ hon i c.e c.s c.t r R Rstar Vstar
      u v f hexp hstar c.right hf c.z c.killed
    · obtain ⟨d,hd'⟩ := ho (1,0)
      have hh := hcross d (by rw [he]; rfl)
      rw [hd'] at hh
      have hmem : d.val ∈ S := d.property.2
      rw [hh] at hmem
      simpa using hmem
    · obtain ⟨d,hd'⟩ := ho (0,1)
      have hh := hcross d (by rw [he]; rfl)
      rw [hd'] at hh
      have hmem : d.val ∈ S := d.property.2
      rw [hh] at hmem
      simpa using hmem

#print axioms mixed_lift_data
end R21.Outside
