import R21.GDScore

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

noncomputable def wedge (J : (Mat K)ˣ) (u v : ProfileCol K) :=
  vecMulVec (J.val *ᵥ v) u - vecMulVec (J.val *ᵥ u) v

theorem wedge_perp (J : (Mat K)ˣ) (a y : ProfileCol K) (h : AxisForm d η J a y)
    (u v : ProfileCol K) : wedge J u v ∈ traceComplement (envelope d η) := by
  apply (mem_traceComplement _ _).mpr
  intro C hc
  rw [wedge,Matrix.sub_mul,trace_sub,sub_eq_zero,trace_mul_comm,trace_mul_comm _ C,
    mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    mulVec_mulVec,mulVec_mulVec,dotProduct_comm _ u,dotProduct_mulVec,
    ← mulVec_transpose,(h C hc).1]

noncomputable def observeK (d : Alg21 K) (η x : ProfileCol K) (J : (Mat K)ˣ)
    (u v : ProfileCol K) : Triple (Rows η) →ₗ[K] Module.Dual K (sand d η) where
  toFun z := {
    toFun Q := z.1.val ⬝ᵥ Q.val (wedge J u v) +
      z.2.1.val ⬝ᵥ Q.val (vecMulVec x u) - z.2.2.val ⬝ᵥ Q.val (vecMulVec x v)
    map_add' := by intros; simp [dotProduct_add];ring
    map_smul' := by intros; simp [dotProduct_smul];ring }
  map_add' := by intros; apply LinearMap.ext;intro Q;simp [add_dotProduct];ring
  map_smul' := by intros;apply LinearMap.ext;intro Q;simp [smul_dotProduct];ring

theorem score_factor (d : Alg21 K) (η x : ProfileCol K) (J : (Mat K)ˣ)
    (u v : ProfileCol K) :
    finrank K (score d η x J u v).range ≤ finrank K (observeK d η x J u v).range := by
  let val : (Fin 21 → sand d η) := fun i => ⟨_,mem_sand d η i⟩
  let g : Module.Dual K (sand d η) →ₗ[K] (Fin 21 → K) :=
    LinearMap.pi (fun i => LinearMap.applyₗ (R := K) (M₂ := K) (val i))
  have hl : (score d η x J u v).range ≤ (observeK d η x J u v).range.map g := by
    rintro _ ⟨z,rfl⟩
    refine ⟨_,⟨z,rfl⟩,?_⟩
    funext i
    change observeK d η x J u v z ⟨_,mem_sand d η i⟩ = _
    simp only [observeK,score,LinearMap.coe_mk,AddHom.coe_mk,wedge,
      map_sub,dotProduct_sub,Coefficients.physicalContraction_apply,vecMulVec_mulVec,
      op_smul_eq_smul,mulVec_smul,dotProduct_smul,smul_eq_mul]
    ring
  exact (Submodule.finrank_mono hl).trans (Submodule.finrank_map_le _ _)

private theorem dim_ann (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] (T : Submodule k X) :
    finrank k T + finrank k T.dualAnnihilator = finrank k X :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq T

private theorem dim_lt (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] (U V : Submodule k X) (hlt : U < V) :
    finrank k U < finrank k V := Submodule.finrank_lt_finrank_of_lt hlt

private theorem dim_mono (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] (U V : Submodule k X) (hle : U ≤ V) :
    finrank k U ≤ finrank k V := Submodule.finrank_mono hle

theorem hit_bound (A : Submodule K (Mat K →ₗ[K] ProfileCol K)) (η : ProfileCol K)
    (hV : finrank K A ≤ 21) (H : Submodule K A) (hH : 17 ≤ finrank K H)
    (g : Triple (Rows η) →ₗ[K] Module.Dual K A) (hk : ∀ z, ∀ v ∈ H, g z v = 0)
    (a : A) (ha : a ∉ H) (hza : ∀ z, g z a = 0) :
    finrank K g.range ≤ 3 := by
  let T := H ⊔ K ∙ a
  have hlt : H < T := lt_of_le_not_ge le_sup_left
    (fun h => ha (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
  have hl : g.range ≤ T.dualAnnihilator := by
    rintro _ ⟨z,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_add,map_smul,hk _ _ hx,hza,smul_zero,zero_add]
  have h1 := dim_ann K A T
  have h2 := dim_lt K A H T hlt
  exact (dim_mono K (Module.Dual K A) g.range T.dualAnnihilator hl).trans (by omega)

theorem obs_kills (J : (Mat K)ˣ) (a y u v : ProfileCol K) (h : AxisForm d η J a y)
    (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0)
    (H : Submodule K (sand d η))
    (he : ∀ w ∈ H, ∀ T ∈ traceComplement (envelope d η), w.val T ∈ K ∙ η)
    (z : Triple (Rows η)) (w : sand d η) (hw : w ∈ H) :
    observeK d η (J.val *ᵥ a) J u v z w = 0 := by
    let x := J.val *ᵥ a
    have hz (l : Rows η) (T) (hT : T ∈ traceComplement (envelope d η)) :
        l.val ⬝ᵥ w.val T = 0 := by
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (he w hw T hT)
      rw [← hc,dotProduct_smul,dotProduct_comm,show η ⬝ᵥ l.val = 0 from l.property,smul_zero]
    change z.1.val ⬝ᵥ w.val (wedge J u v) + z.2.1.val ⬝ᵥ w.val (vecMulVec x u) -
      z.2.2.val ⬝ᵥ w.val (vecMulVec x v) = 0
    rw [hz _ _ (wedge_perp J a y h u v),hz _ _ (axis_orthogonal d η J a y h u hu).2,
      hz _ _ (axis_orthogonal d η J a y h v hv).2,zero_add,sub_zero]

theorem obs_kills_label (J : (Mat K)ˣ) (a y u v : ProfileCol K)
    (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0)
    (i : Fin 21) (hi : d.U i *ᵥ η ∈ K ∙ y) (z : Triple (Rows η)) :
    observeK d η (J.val *ᵥ a) J u v z ⟨_,mem_sand d η i⟩ = 0 := by
    let x := J.val *ᵥ a
    let Q : sand d η := ⟨_,mem_sand d η i⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hi
    have heq (r : ProfileCol K) (hr : y ⬝ᵥ r = 0) (w : ProfileCol K) :
        Q.val (vecMulVec w r) = 0 := by
      change d.V i *ᵥ (vecMulVec w r *ᵥ (d.U i *ᵥ η)) = 0
      rw [← hc,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm,hr,smul_zero,op_smul_eq_smul,zero_smul,mulVec_zero]
    change z.1.val ⬝ᵥ Q.val (wedge J u v) + z.2.1.val ⬝ᵥ Q.val (vecMulVec x u) -
      z.2.2.val ⬝ᵥ Q.val (vecMulVec x v) = 0
    simp only [wedge,map_sub,heq u hu,heq v hv,
      sub_zero,dotProduct_zero,zero_add]


theorem high_rank (hn : η ≠ 0) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y u v : ProfileCol K) (h : AxisForm d η J a y)
    (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0)
    (i : Fin 21) (hi : d.U i *ᵥ η ∈ K ∙ y)
    (hx : ∃ T ∈ traceComplement (envelope d η),
      d.toCoefficients.physicalContraction η i T ∉ K ∙ η) :
    finrank K (observeK d η (J.val *ᵥ a) J u v).range ≤ 3 := by
  obtain ⟨H,hH,he⟩ := cost17 d η hn (by rw [ht])
  let Q : sand d η := ⟨_,mem_sand d η i⟩
  have hh : Q ∉ H := by
    intro hq
    obtain ⟨T,hT,hx⟩ := hx
    exact hx (he Q hq T hT)
  exact hit_bound (sand d η) η (upper21 d η) H hH (observeK d η (J.val *ᵥ a) J u v)
    (obs_kills J a y u v h hu hv H he) Q hh (obs_kills_label J a y u v hu hv i hi)

theorem high_read (hn : η ≠ 0) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y u v : ProfileCol K) (h : AxisForm d η J a y)
    (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0)
    (i : Fin 21) (hi : d.U i *ᵥ η ∈ K ∙ y)
    (hx : ∃ T ∈ traceComplement (envelope d η),
      d.toCoefficients.physicalContraction η i T ∉ K ∙ η) :
    3 ≤ finrank K (score d η (J.val *ᵥ a) J u v).ker := by
  let x : ProfileCol K := J.val *ᵥ a
  have hd : finrank K (Rows η) = 2 := Nat.add_right_cancel (finrank_coordinateHyperplane_add_one η hn)
  refine ker_cost (K := K) (X := Rows η) (Y := Fin 21 → K) (score d η x J u v) hd ?_
  refine (score_factor d η x J u v).trans ?_
  exact high_rank hn ht J a y u v h hu hv i hi hx

end R21.GD


