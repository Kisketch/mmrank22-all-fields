import R21.D0Support
import MMRank.CoordinateDecomposition

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def readULin (c : Vec K) : Vec K →ₗ[K] (p.J → K) :=
  (traceCoordinates (fun i : p.J => d.U i.val)).comp (vecMulVecBilin K K c)

def spaceE : Submodule K (p.J → K) :=
  (p.readULin p.q).range ⊔ (p.readULin e.t).range

def onSet (S : Set I) : Submodule K (p.J → K) :=
  coordinateSection K (p.spaceE e) {i : p.J | i.val ∈ S}

noncomputable def parameter : (p.J → K) →ₗ[K] Vec K where
  toFun w := p.synth (w * p.readV e.τ (Pi.single 0 1)) 0
  map_add' x y := by simp [add_mul]; rfl
  map_smul' c x := by simp; rfl

theorem expandE {w : p.J → K} (hw : w ∈ p.spaceE e) :
    ∃ x, w = p.readU p.q x + p.readU e.t (p.parameter e w) := by
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
  refine ⟨x, ?_⟩
  have h : p.parameter e (p.readU p.q x + p.readU e.t u) = u := by
    change p.synth ((p.readU p.q x + p.readU e.t u) * p.readV e.τ (Pi.single 0 1)) 0 = u
    rw [add_mul, map_add, LinearMap.mem_ker.mp (p.four e x _).2.1,
      (p.four e u _).2.2.2, zero_add]
    ext j
    simp [vecMulVec_apply]
  change p.readU p.q x + p.readU e.t u = p.readU p.q x +
    p.readU e.t (p.parameter e (p.readU p.q x + p.readU e.t u))
  rw [h]

theorem outputE {w : p.J → K} (hw : w ∈ p.spaceE e) (v : Vec K) :
    p.synth (w * p.readV e.τ v) = vecMulVec v (p.parameter e w) := by
  obtain ⟨x, hx⟩ := p.expandE e hw
  conv_lhs => rw [hx]
  rw [add_mul, map_add, LinearMap.mem_ker.mp (p.four e x v).2.1,
    (p.four e _ v).2.2.2, zero_add]

theorem imageE (S : Set I) :
    matricesInto (S := Fin 3) ((p.parameter e).domRestrict (p.onSet e S)).range ≤
      Submodule.span K (d.W '' S) := by
  classical
  let P := (p.parameter e).domRestrict (p.onSet e S)
  have hs (s : P.range) (v : Vec K) :
      vecMulVec v s.val ∈ Submodule.span K (d.W '' S) := by
    obtain ⟨w, hw⟩ := s.property
    change p.parameter e w.val = s.val at hw
    obtain ⟨hm, hz⟩ := mem_coordinateSection.mp w.property
    rw [← hw, ← p.outputE e hm v]
    change (∑ i : p.J, (w.val i * p.readV e.τ v i) • d.W i.val) ∈ _
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, hi, rfl⟩)
    · rw [hz i hi, zero_mul, zero_smul]
      exact Submodule.zero_mem _
  rintro _ ⟨b, rfl⟩
  have he : rowsInclusion (S := Fin 3) P.range b =
      ∑ i, vecMulVec (Pi.single i 1) (b i).val := by
    ext i j
    change (b i).val j = (∑ q, vecMulVec (Pi.single q 1) (b q).val) i j
    simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => hs (b i) _)

theorem massE (S : Set I) :
    3 * finrank K ((p.parameter e).domRestrict (p.onSet e S)).range ≤ S.ncard := by
  have h := Submodule.finrank_mono (p.imageE e S)
  rw [finrank_matricesInto, Fintype.card_fin] at h
  exact h.trans (d.rotate.rotate.finrank_span_coefficients_le_ncard S)

theorem pure_supported (len : Fintype.card I = 21) (S : Set I) (hs : S.ncard ≤ 4)
    (hole : ∃ j ∈ S, ∀ x, j ∉ p.DX x)
    (w : p.onSet e S) (hw : p.parameter e w.val = 0) : w = 0 := by
  obtain ⟨hm, hz⟩ := mem_coordinateSection.mp w.property
  obtain ⟨x, hx⟩ := p.expandE e hm
  have z : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
  rw [hw, z, add_zero] at hx
  obtain ⟨j, hj, holej⟩ := hole
  have hsub : p.DX x ⊆ S := by
    intro i hi
    by_contra hn
    have h := hz ⟨i, hi.1⟩ hn
    rw [hx] at h
    exact hi.2 h
  have hlt := Set.ncard_lt_ncard (show p.DX x ⊂ S from
    ⟨hsub, fun h => holej x (h hj)⟩) (Set.toFinite _)
  have hu : x ∈ K ∙ p.a := by
    by_contra hn
    have := p.count_DX len x hn
    omega
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  apply Subtype.ext
  rw [hx]
  change p.readULin p.q (c • p.a) = (0 : p.J → K)
  have zero : p.readULin p.q p.a = 0 := by
    funext i
    exact Classical.byContradiction (fun hn => i.property (Or.inl hn))
  rw [map_smul, zero, smul_zero]

theorem omission_le_one (len : Fintype.card I = 21) (S : Set I) (hs : S.ncard ≤ 4)
    (hole : ∃ j ∈ S, ∀ x, j ∉ p.DX x) : finrank K (p.onSet e S) ≤ 1 := by
  classical
  have hinj : Function.Injective ((p.parameter e).domRestrict (p.onSet e S)) := by
    intro u v huv
    apply sub_eq_zero.mp
    apply p.pure_supported e len S hs hole
    change p.parameter e (u.val - v.val) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr huv
  have hm := p.massE e S
  rw [LinearMap.finrank_range_of_inj hinj] at hm
  omega

end Kernel21.D0.Pair