import R21.SStable
import R21.Length
import R21.Short
import R21.CFields

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u v
namespace R21.S2
variable {K : Type u} [Field K] {U V W : Terms K}

def Plane (K : Type u) [Field K] : Prop :=
  ∀ (U V W : Terms K), Exact21 U V W → ∀ x : Vec K, x ≠ 0 →
    14 ≤ (Finset.univ.filter (fun i => x ᵥ* U i ≠ 0)).card

def Meet (K : Type u) [Field K] : Prop :=
  ∀ (U V W : Terms K), Exact21 U V W → ∀ p s q t : Vec K,
    p ≠ 0 → s ≠ 0 → q ≠ 0 → t ≠ 0 →
    (supp U p s).ncard = 3 → (supp V q t).ncard = 3 →
    (supp U p s ∩ supp V q t).Nonempty

theorem vec_form (a : Vec K →ₗ[K] K) :
    ∃ p : Vec K, ∀ v, a v = p ⬝ᵥ v := by
  let p : Vec K := fun i => a (Pi.single i 1)
  refine ⟨p,?_⟩
  intro v
  have hv : v = ∑ i, v i • (Pi.single i 1 : Vec K) := by
    ext; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [hv,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem sep (a b : Vec K) (h : a ∉ (K ∙ b)) :
    ∃ l : Vec K, l ⬝ᵥ a = 1 ∧ l ⬝ᵥ b = 0 := by
  obtain ⟨φ,hφ,hzero⟩ := (K ∙ b).exists_dual_map_eq_bot_of_notMem h inferInstance
  have hb : φ b ∈ (K ∙ b).map φ :=
    Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
  rw [hzero] at hb
  obtain ⟨l,hl⟩ := vec_form φ
  exact ⟨(φ a)⁻¹ • l,by rw [smul_dotProduct,← hl,smul_eq_mul,inv_mul_cancel₀ hφ],
    by rw [smul_dotProduct,← hl,show φ b = 0 from hb,smul_zero]⟩

theorem Config.normal (d : Config U V W) :
    ∃ x : Vec K, x ≠ 0 ∧ x ⬝ᵥ d.p = 0 ∧ x ⬝ᵥ d.q = 0 := by
  obtain ⟨x,hx,hp,hq⟩ := common_zero (dotProductBilin K K d.p) (dotProductBilin K K d.q)
  exact ⟨x,hx,by rw [dotProduct_comm];exact hp,by rw [dotProduct_comm];exact hq⟩

theorem Config.far (d : Config U V W) (mt : Meet K) (x : Vec K) (hx : x ≠ 0)
    (hp : x ⬝ᵥ d.p = 0) : Frame.Far (U := U) x := by
  intro y hy S hs
  have hsub : supp U y x ⊆ ↑S := by
    intro i hi
    by_contra hn
    exact hi ((trace_outer x y _).trans (hs i hn))
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  have hlo := (Submodule.finrank_mono (row_le d.h.cyclic _ x hy)).trans
    (space_dim W (supp U y x))
  rw [row_dim hx] at hlo
  by_contra! hlt
  obtain ⟨i,hi,hj⟩ := mt W U V d.h.cyclic.cyclic d.p d.s y x d.hp d.hs hy hx d.three
    (by omega)
  obtain ⟨a,ha⟩ := d.pureP i hi
  apply hj
  rw [← ha,trace_simple,vecMulVec_mulVec,op_smul_eq_smul,hp,zero_smul,dotProduct_zero]

theorem plane_contract (hb : Plane K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (a : Vec K →ₗ[K] K) (ha : a ≠ 0) :
    (Finset.univ.filter fun j : J => contract a (V j) = 0).card ≤ 7 := by
  obtain ⟨p,he⟩ := vec_form a
  have hp : p ≠ 0 := by
    intro hzero
    apply ha
    apply LinearMap.ext
    intro v
    rw [he,hzero,zero_dotProduct]; rfl
  have hm (i : Fin 21) : contract a (V i) = p ᵥ* V i := funext fun j => he (fun r => V i r j)
  let s := Finset.univ.filter fun j : J => contract a (V j) = 0
  let t := Finset.univ.filter fun j : Fin 21 => p ᵥ* V j ≠ 0
  have hn : 14 ≤ t.card := hb V W U h.cyclic p hp
  have hsub : s.image Subtype.val ⊆ tᶜ := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hz := (Finset.mem_filter.mp hk).2
    rw [hm] at hz
    simp [t,hz]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_compl,
    Fintype.card_fin] at hle
  change s.card ≤ 7
  omega

theorem Config.impossible [Infinite K] (d : Config U V W) (hb : Plane K) (mt : Meet K) : False := by
  obtain ⟨x,hx,hp,hq⟩ := d.normal
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one x hx
  rw [dotProduct_comm] at hz
  have h1 : d.q ∉ K ∙ d.p := by
    intro hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    exact d.ind c hc.symm
  obtain ⟨r,hrq,hrp⟩ := sep d.q d.p h1
  have h2 : d.p ∉ K ∙ d.q := by
    intro hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc' : c ≠ 0 := by intro he;rw [he,zero_smul] at hc;exact d.hp hc.symm
    exact d.ind c⁻¹ (by rw [← hc,inv_smul_smul₀ hc'])
  obtain ⟨l,hlp,hlq⟩ := sep d.p d.q h2
  have hoff := d.zero_out x hp hq
  let S := Finset.univ.filter fun i => x ᵥ* U i ≠ 0
  have hs : S ⊆ d.J := by
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hoff i hn)
  have eq := Finset.eq_of_subset_of_card_le hs (d.size.le.trans (hb _ _ _ d.h x hx))
  have hh (i : d.J) : x ᵥ* U i ≠ 0 :=
    (Finset.mem_filter.mp (show i.val ∈ S from eq.symm ▸ i.property)).2
  have he (i : d.J) : ∃ y ∈ (⊤ : Submodule K (Vec K)), form x (U i) y ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hh i)
    refine ⟨Pi.single j 1,Submodule.mem_top,?_⟩
    change (x ᵥ* U i) ⬝ᵥ Pi.single j 1 ≠ 0
    simpa using hj
  obtain ⟨y,_,hon⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _
    (fun i : d.J => form x (U i)) he
  have ha (i : d.J) : alpha d.J U x y i ≠ 0 := by
    intro heq
    have hy : alpha d.J U x y i y = 1 := inv_mul_cancel₀ (hon i)
    rw [heq] at hy
    exact zero_ne_one hy
  let f : Frame d := ⟨x,y,z,l,r,hz,hp,hq,hlp,hlq,hrp,hrq,hon,
    fun i => plane_contract hb d.h d.J _ (ha i),fun i => (d.h.all_nonzero i).2.1,
    no_parallel_V_of_alpha_eq U V W d.h d.J x y hoff hon d.size (fun A B C h => hb A B C h x hx)⟩
  exact f.exclude (d.far mt x hx hp)

end R21.S2
