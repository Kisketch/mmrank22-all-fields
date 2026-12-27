import R21.TLiveGeometry
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

noncomputable abbrev sliceMap (d : Alg21 K) (η : ProfileCol K) (w : firstD d η) :=
  (d.conductorMatrix (coordinateHyperplane η) w).comp (hyperplaneInput η)

theorem split_envelope (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (b : PhysicalAtom d) {k : Fin 21} (hk : k ∈ b.support)
    (w : firstD d η) (hw : w.val k = 0)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0)
    (C : Mat K) (hc : C ∈ envelope d η) :
    ∃ (l : ProfileCol K) (r : K), sliceMap d η w l = C + r • b.test := by
  have h1 := c.one_mem
  rw [hf] at h1
  have hb : b.test ∈ envelope d η := by
    change d.toCoefficients.gamma b.test ∈ d.toCoefficients.alphaOn (coordinateHyperplane η) * firstD d η
    simpa only [one_mul] using Submodule.mul_mem_mul h1 (b.test_mem_conductor η hn h1)
  let T := sliceMap d η w
  have hγ (l : ProfileCol K) : d.toCoefficients.gamma (T l) = input d η l * w.val :=
    d.gamma_conductorMatrix _ w _
  let L : ProfileCol K × K →ₗ[K] Mat K := {
    toFun := fun q => T q.1 - q.2 • b.test
    map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul];abel
    map_smul' := by intros;simp [smul_sub,smul_smul] }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨l,r⟩ he
    change T l - r • b.test = 0 at he
    have he' := congrArg d.toCoefficients.gamma (sub_eq_zero.mp he)
    rw [hγ,map_smul] at he'
    have hh := congrFun he' k
    rw [Pi.mul_apply,hw,mul_zero,Pi.smul_apply,smul_eq_mul] at hh
    have hr := (mul_eq_zero.mp hh.symm).resolve_right (show d.toCoefficients.gamma b.test k ≠ 0 from hk)
    rw [hr,zero_smul] at he'
    rw [hfree l he',hr]
    rfl
  have hle : L.range ≤ envelope d η := by
    rintro _ ⟨⟨l,r⟩,rfl⟩
    apply Submodule.sub_mem _ _ (Submodule.smul_mem _ r hb)
    change d.toCoefficients.gamma (T l) ∈ d.toCoefficients.alphaOn (coordinateHyperplane η) * firstD d η
    rw [hγ]
    exact Submodule.mul_mem_mul ⟨_,(hyperplaneInput η l).property,rfl⟩ w.property
  have hE : finrank K (envelope d η) = 4 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans
      (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) ht)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [hE,LinearMap.finrank_range_of_inj hinj,Module.finrank_prod]
    simp [ProfileCol])
  rw [← heq] at hc
  obtain ⟨⟨l,r⟩,hl⟩ := hc
  exact ⟨l,r,sub_eq_iff_eq_add.mp hl⟩

#print axioms split_envelope
end R21.Pole
