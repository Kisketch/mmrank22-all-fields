import R21.GDDense
import R21.GDReduce

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j k t r : Fin 21}
variable {e : PhysicalAtom d.rotate.rotate} {l : ProfileCol K}

theorem avoid_along {P : ProfileCol K → Prop} (hd : R21.Joint.Dense P)
    (X : ProfileCol K) (hx : X ≠ 0) :
    R21.Joint.Dense (fun η => P η ∧ ¬ ∃ a : K, X = a • η) := by
  have hr := finrank_coordinateHyperplane_add_one X hx
  rw [Fintype.card_fin] at hr
  have h2 : finrank K (coordinateHyperplane X) = 2 := Nat.add_right_cancel hr
  obtain ⟨g,hg,f,hf,hgf⟩ := independent_in_plane _ h2.ge
  have hg0 : g ≠ 0 := hgf.ne_zero 0
  have hL : readForm (1 : Mat K) g ≠ 0 := by
    intro he
    apply hg0
    funext m
    have hm : g ⬝ᵥ ((1 : Mat K) *ᵥ Pi.single m 1) = 0 :=
      DFunLike.congr_fun he _
    rwa [one_mulVec,dotProduct_single_one] at hm
  intro q hq
  obtain ⟨η,hη,hP,hgη⟩ := dense_avoid hd _ hL q hq
  change g ⬝ᵥ ((1 : Mat K) *ᵥ η) ≠ 0 at hgη
  rw [one_mulVec] at hgη
  refine ⟨η,hη,hP,?_⟩
  rintro ⟨a,ha⟩
  have hz : X ⬝ᵥ g = 0 := hg
  rw [ha,smul_dotProduct,smul_eq_mul,dotProduct_comm] at hz
  exact hx (by rw [ha,(mul_eq_zero.mp hz).resolve_right hgη,zero_smul])

theorem other_kill (hc : k ∈ c.support) (he : k ∈ e.support)
    (hr : r ∈ e.support) (hrk : r ≠ k) (v : ProfileCol K) :
    c.last ⬝ᵥ (d.U r *ᵥ v) = 0 := by
  have h0 := e.weighted_product ⟨r,hr⟩ ⟨k,he⟩
  rw [if_neg (fun h => hrk (congrArg Subtype.val h.symm)),zero_smul] at h0
  have hW : d.W k * d.U r = 0 := (smul_eq_zero.mp h0).resolve_left hr
  have hm : d.W k *ᵥ (d.U r *ᵥ v) = 0 := by rw [mulVec_mulVec,hW,zero_mulVec]
  obtain ⟨u,hu,hu'⟩ := next_row c k hc
  rw [hu',vecMulVec_mulVec,op_smul_eq_smul] at hm
  exact (smul_eq_zero.mp hm).resolve_right hu

theorem last_weight [IsAlgClosed K] (hξ : 2 ≤ (d.U ξ).rank) (hl : l ≠ 0)
    (h : R21.Joint.Dense (LinkedAt d c e ξ i j t l))
    (hc : k ∈ c.support) (he : k ∈ e.support)
    (hr : r ∈ e.support) (hrk : r ≠ k) : l ⬝ᵥ (d.U r *ᵥ c.first) ≠ 0 := by
  have hV : d.V r *ᵥ e.first ≠ 0 := by
    intro h0
    apply hr
    change trace (d.V r * vecMulVec e.first e.last) = 0
    rw [mul_vecMulVec,h0,zero_vecMulVec,trace_zero]
  obtain ⟨η,_,⟨hd,o,_,_,_,_,_,_,hly,hli,hlj,q,hq,hJl⟩,hn⟩ :=
    avoid_along h _ hV 1 one_ne_zero
  have hu : d.U r *ᵥ η ≠ 0 := by
    have h1 := o.core.one_mem
    rw [o.hf] at h1
    obtain ⟨w,hw⟩ := (d.rescale o.u).exists_normalizing_row η o.hn h1
    intro heq
    have hh := hw r
    have hz := (o.from_normal w r).mpr (by rw [heq,dotProduct_zero])
    exact zero_ne_one (hz.symm.trans hh)
  have hind : LinearIndependent K ![o.y,d.U r *ᵥ η] := by
    rw [linearIndependent_fin2]
    refine ⟨hu,?_⟩
    intro z hz
    change z • (d.U r *ᵥ η) = o.y at hz
    exact o.hsy (by rw [← hz,dotProduct_smul,other_kill hc he hr hrk,smul_zero])
  obtain ⟨_,b,_,_,hb,hbu⟩ := two_independent_dual_rows _ _ hind
  have hε : e.last ⬝ᵥ c.first ≠ 0 := (c.inter_nonempty_iff e).mp (adjacent c e)
  obtain ⟨m,_,hm⟩ := next_row (d := d.rotate) e r hr
  change d.U r = vecMulVec m e.last at hm
  intro hz
  rw [hm,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul] at hz
  have h0 : l ⬝ᵥ (d.U r *ᵥ η) = 0 := by
    rw [hm,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,(mul_eq_zero.mp hz).resolve_left hε,smul_zero]
  have hi : LinearIndependent K ![b,l] := by
    rw [linearIndependent_fin2]
    refine ⟨hl,?_⟩
    intro z hz'
    change z • l = b at hz'
    rw [← hz',smul_dotProduct,h0,smul_zero] at hbu
    exact zero_ne_one hbu
  obtain ⟨_,_,_,_,_,_,_,_,_,hh⟩ := o.reduce hd hξ b l hb hly hi hli hlj
  obtain ⟨_,hh1,hh2⟩ := hh r
  rw [hbu,one_mul,h0,zero_mul,hJl,mulVec_smul,dotProduct_smul,smul_eq_mul] at hh1 hh2
  exact hn (two_q_annihilators_detect_line η o.h o.f _ o.hn o.hp.1 o.hp.2.1 o.hp.2.2.1
    (by rw [dotProduct_comm];exact (mul_eq_zero.mp hh1).resolve_left hq)
    (by rw [dotProduct_comm];exact (mul_eq_zero.mp hh2).resolve_left hq))

end R21.GD

