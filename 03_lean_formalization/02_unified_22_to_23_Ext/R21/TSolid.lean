import R21.TKill
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem unscale_independent (u : Fin 21 → Kˣ) (I : Set (Fin 21))
    (h : ∀ θ ∈ coordinateOrthogonal (d.rescale u).toCoefficients.gamma.range,
      (∀ i, θ i ≠ 0 → i ∈ I) → θ = 0) :
    LinearIndependent K (fun i : I => d.W i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  let c : Fin 21 → K := fun i => if hi : i ∈ I then f ⟨i,hi⟩ else 0
  let θ := fun i => c i / (u i : K)
  have hs : ∑ i, c i • d.W i = 0 := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ I), c i • d.W i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hn : i ∉ I := by simpa using hi
        simp [c,hn]
      _ = ∑ i : I, c i.val • d.W i.val :=
        Finset.sum_subtype _ (p := fun i => i ∈ I) (by intro i;simp) (fun i => c i • d.W i)
      _ = 0 := by simpa [c] using hf
  have ho : θ ∈ coordinateOrthogonal (d.rescale u).toCoefficients.gamma.range := by
    apply (sum_zero _ _).mpr
    rw [← hs]
    apply Finset.sum_congr rfl
    intro i _
    change θ i • (u i • d.W i) = _
    rw [Units.smul_def,smul_smul,show θ i = c i / (u i : K) from rfl,div_mul_cancel₀ _ (u i).ne_zero]
  have hz := h θ ho (fun i hi => by by_contra hn;exact hi (by simp [θ,c,hn]))
  intro i
  have he : f i / (u i.val : K) = 0 := by simpa [θ,c] using congrFun hz i.val
  exact (div_eq_zero_iff.mp he).resolve_right (u i.val).ne_zero

theorem anchor_independent (hn : η ≠ 0) (ch : Chart d η) (b : PhysicalAtom d)
    (hb : Nonempty (PhysicalAtom d.rotate)) (hc : Nonempty (PhysicalAtom d.rotate.rotate)) :
    LinearIndependent K (fun i : b.support => d.W i.val) := by
  obtain ⟨v⟩ := hb
  obtain ⟨w⟩ := hc
  obtain ⟨u,c,J,a,y,b',hf,ht,ha,hy,hs,_,_,h,hap,_⟩ := ch
  have hb' := unique_support v w b b'
  apply unscale_independent u
  intro θ hw hθ
  apply kill_on_anchor hn c hf ht J a y ha hy hs h (b'.rescale u) hap θ hw
  intro i hi
  have he : (b'.rescale u).support = b'.support := d.gamma_rescale_support u b'.test
  rw [he,← hb']
  exact hθ i hi

def Solid (d : Alg21 K) (η : ProfileCol K) : Prop :=
  Rich d η ∧ ∀ b : PhysicalAtom d, LinearIndependent K (fun i : b.support => d.W i.val)

theorem solid_or_gap [IsAlgClosed K] (a : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (h : Remaining a p) :
    (∃ d ∈ orbit a, ∀ η, OpenAt p η → Gap350 d η) ∨
    ∀ η, OpenAt p η → Joint241 a η ∧ ∀ d ∈ orbit a, Solid d η := by
  rcases h.2.2 with hw|hc
  · exact Or.inl hw
  right
  intro η hη
  have hn := (h.2.1 η hη).1
  obtain ⟨hj,ha⟩ := hc η hη
  refine ⟨hj,fun d hd => ⟨enrich hn (ha d hd),fun b => ?_⟩⟩
  exact anchor_independent hn (ha d hd) b (hj.1 _ (cycle_mem hd)).2
    (hj.1 _ (cycle_mem (cycle_mem hd))).2

theorem solid_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K),
      Remaining a p ∧ ((∃ d ∈ orbit a, ∀ η, OpenAt p η → Gap350 d η) ∨
      ∀ η, OpenAt p η → Joint241 a η ∧ ∀ d ∈ orbit a, Solid d η) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  exact ⟨p,hp,solid_or_gap a p hp⟩

#print axioms anchor_independent
#print axioms solid_or_gap
#print axioms solid_fields
end R21.Joint
