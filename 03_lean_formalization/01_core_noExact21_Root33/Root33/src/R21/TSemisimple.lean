import R21.TSquare
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem semisimple [IsAlgClosed K] (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : W72Generic d η) (hgen : ColGeneral d η)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) (b : PhysicalAtom d)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hj : J.val ∈ pencil d η)
    (hr : vecMulVec (J.val *ᵥ a) y ∈ pencil d η) : y ⬝ᵥ a ≠ 0 := by
  intro hnil
  have h := axis_of_pencil d η hn J a y hy hj hr
  obtain ⟨k,hk⟩ := y_label d η hn c hf ht J a y ha hy hj hr
  obtain ⟨r,hrk⟩ := Submodule.mem_span_singleton.mp hk
  have h0 : a ⬝ᵥ (d.U k *ᵥ η) = 0 := by
    rw [← hrk,dotProduct_smul,dotProduct_comm,hnil,smul_zero]
  have h1 := c.one_mem
  rw [hf] at h1
  obtain ⟨l,hl⟩ := d.exists_normalizing_row η hn h1
  have hr0 : r ≠ 0 := by
    intro hz
    have hh := hl k
    rw [← hrk,hz,zero_smul,dotProduct_zero] at hh
    exact zero_ne_one hh
  obtain ⟨p,q,hi,hp,hq⟩ := axis_band d η J a y hy h
  have he : (profile d η).2.1 = 4 := by rw [ht]
  have hli := full_sand d η (tight_band d η hn c hf he a p q ha hi hp hq).1
  have hv := vanish_of_band d η hn c hf he a p q ha hi hp hq k h0
  have read (T : Mat K) : d.toCoefficients.physicalContraction η k T =
      r • (d.V k *ᵥ (T *ᵥ y)) := by
    rw [Coefficients.physicalContraction_apply,← hrk,mulVec_smul,mulVec_smul]
  obtain ⟨t,hty⟩ := exists_dotProduct_eq_one _ hy
  have hz (z : ProfileCol K) (hz : z ⬝ᵥ y = 0) :
      d.V k *ᵥ (J.val *ᵥ z) ∈ Submodule.span K {η} := by
    have hh := hv _ (alt_mem d η J (fun C hC => (h C hC).1) z t)
    rw [read,← mulVec_mulVec,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,op_smul_eq_smul,hty,hz,one_smul,zero_smul,sub_zero] at hh
    simpa only [inv_smul_smul₀ hr0] using (Submodule.span K {η}).smul_mem r⁻¹ hh
  have hread := axis_compress_read d η hg k J y t hty hz
  obtain ⟨w,hw⟩ := free_word d η hn c hf ht b
  obtain ⟨s,hs,htr⟩ := top_test d η hn w hw J a y ha hy h
  let v := (r/s) • (d.V k *ᵥ (J.val *ᵥ t))
  have hrepr (T : Mat K) : d.toCoefficients.physicalContraction η k T =
      trace (T * d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)) • v := by
    unfold v
    rw [read,hread (T *ᵥ y),htr,smul_smul,smul_smul]
    congr 1
    field_simp
  obtain ⟨hne,hzero⟩ := separate_read d η hn w a v hli k hrepr
  have hv0 : v ≠ 0 := by intro hz;rw [hz,mulVec_zero,dotProduct_zero] at hne;exact hne rfl
  apply forbid_exception d η hn hgen w hw a k v ((r/s) • (J.val *ᵥ t))
    (by rw [mulVec_smul]) hv0 h0 hne
  intro i hi hik u
  have hh := hzero i hi hik
  unfold v at hh
  rw [mulVec_smul,dotProduct_smul,smul_eq_mul] at hh
  have hh' := (mul_eq_zero.mp hh).resolve_left (div_ne_zero hr0 hs)
  rw [hread u,mulVec_smul,dotProduct_smul,hh',smul_zero]

def Chart (d : Alg21 K) (η : ProfileCol K) : Prop :=
  ∃ (u : Fin 21 → Kˣ) (c : (d.rescale u).NormalizedHyperplaneCore)
      (J : (Mat K)ˣ) (a y : ProfileCol K) (b : PhysicalAtom d),
    let e := d.rescale u
    c.F = coordinateHyperplane η ∧ profile e η = (2,4,1) ∧
    a ≠ 0 ∧ y ≠ 0 ∧ y ⬝ᵥ a ≠ 0 ∧
    J.val ∈ pencil e η ∧ vecMulVec (J.val *ᵥ a) y ∈ pencil e η ∧
    AxisForm e η J a y ∧
    a ⬝ᵥ b.first = 0 ∧ b.last ⬝ᵥ (J.val *ᵥ a) = 0 ∧
    b.support = {i | e.U i *ᵥ η ∈ Submodule.span K {b.first}} ∧
    b.support = {i | e.U i ∈ fixedColumnSpace (Q := Fin 3) b.first} ∧
    LinearIndependent K (e.toCoefficients.physicalContraction η) ∧
    e.toCoefficients.alphaOn c.F * e.toCoefficients.betaInto c.F =
      coordinateOrthogonal e.toCoefficients.gamma.range

theorem make_chart [IsAlgClosed K] (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : ColGeneral d η) (hready : R21.Route.Ready d η) (ht : profile d η = (2,4,1)) :
    Chart d η := by
  obtain ⟨⟨h72,_,u,c,hf,_⟩,hdir,hh⟩ := hready
  let e := d.rescale u
  have he : profile e η = (2,4,1) := (profile_preserved d η u).trans ht
  have hsec : finrank K (second e η) = 1 :=
    congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) he
  have he4 : (profile e η).2.1 = 4 := by rw [he]
  have h72' : W72Generic e η := (w72_generic_rescale d u η).mpr h72
  have hnl : finrank K (pencil e η) ≠ 1 := by
    apply no_line e η hn h72' (direction_units d η u hdir) c hf he
    unfold e;rw [high_units];exact hh
  have hp : pencil e η ≠ ⊥ := by
    intro h0
    apply hn
    apply pencil_kernel e η hn c hf hsec η
    intro A hA
    rw [h0,Submodule.mem_bot] at hA
    rw [hA,zero_mulVec]
  have hpos := Submodule.one_le_finrank_iff.mpr hp
  obtain ⟨J,a,y,ha,hy,hj,hr⟩ := pencil_members e η hn c hf he (by omega)
  have haxis := axis_of_pencil e η hn J a y hy hj hr
  obtain ⟨b,hb⟩ := anchor_of_pencil d η hn h72 u c hf ht J a y ha hy hj hr
  let b' : PhysicalAtom e := b.rescale u
  have hsup : b'.support = b.support := d.gamma_rescale_support u b.test
  have hsem := semisimple e η hn h72' (col_units d η hg u) c hf he b' J a y ha hy hj hr
  have hat := axis_atom e η hn h72' c hf he4 J a y ha hy haxis b'
    (fun i hi => hb i (hsup ▸ hi))
  obtain ⟨x,z,hi,hx,hz⟩ := axis_band e η J a y hy haxis
  have hli := full_sand e η (tight_band e η hn c hf he4 a x z ha hi hx hz).1
  have hfull := full_relation e η hn hli
  rw [hsup] at hat
  rw [← hf] at hfull
  exact ⟨u,c,J,a,y,b,hf,he,ha,hy,hsem,hj,hr,haxis,hat.1,hat.2.1,
    hat.2.2.1,hat.2.2.2,hli,hfull⟩

#print axioms make_chart
#print axioms semisimple
end R21.Joint
