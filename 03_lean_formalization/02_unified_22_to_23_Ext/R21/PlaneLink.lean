import R21.MixedEnd
import R21.Length
import R21.Short
import Cap.WP1A_PlaneCapSevenComplete

set_option autoImplicit false
open Matrix Module MMRank R21.Split
open scoped Classical

namespace R21.Outside

theorem all_plane_seven {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (x : Vec K) (hx : x ≠ 0) :
    14 ≤ (Finset.univ.filter fun i => x ᵥ* U i ≠ 0).card := by
  have he := (h.asAlgorithm.plane_card_le_seven_unconditional rfl).2 x hx
  change 14 ≤ {i : Fin 21 | x ᵥ* U i ≠ 0}.ncard at he
  have hs : {i : Fin 21 | x ᵥ* U i ≠ 0} =
      ↑(Finset.univ.filter fun i => x ᵥ* U i ≠ 0) := by ext; simp
  rwa [hs,Set.ncard_coe_finset] at he

theorem card_contract {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (a : Vec K →ₗ[K] K) (ha : a ≠ 0) :
    (Finset.univ.filter fun j : J => contract a (V j) = 0).card ≤ 7 := by
  let p : Vec K := fun i => a (Pi.single i 1)
  have he (v : Vec K) : a v = p ⬝ᵥ v := by
    have hv : v = ∑ i, v i • (Pi.single i 1 : Vec K) := by
      ext; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [hv,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hp : p ≠ 0 := by
    intro hzero
    apply ha
    apply LinearMap.ext
    intro v
    rw [he,hzero,zero_dotProduct]; rfl
  have hm (i : Fin 21) : contract a (V i) = p ᵥ* V i := funext fun j => he (fun r => V i r j)
  let s := Finset.univ.filter fun j : J => contract a (V j) = 0
  let t := Finset.univ.filter fun j : Fin 21 => p ᵥ* V j ≠ 0
  have hn : 14 ≤ t.card := all_plane_seven V W U h.cyclic p hp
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

theorem bounds_of_reads {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x z y₀ : Vec K) (hz : x ⬝ᵥ z = 1)
    (hoff : ∀ i ∉ J, x ᵥ* U i = 0) (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (hj : J.card = 14) (ht : finrank K ((readout J U W x y₀).comp (rows x).ker.subtype).ker = 2) :
    let a := alpha J U x y₀
    let L := (readout J U W x y₀).comp (rows x).ker.subtype
    (∀ i, finrank K ↥(L.range ⊓ supportedOn (stableGroup a i)) ≤ 1) →
    (∀ i, 0 < finrank K ↥(L.range ⊓ supportedOn (stableGroup a i)) →
      3 ≤ finrank K ((synth J V).comp (block a i)).range) → LocalBounds U V W J x := by
  intro a L hl hr
  have hx : x ≠ 0 := by intro he; rw [he,zero_dotProduct] at hz; exact zero_ne_one hz
  refine ⟨z,y₀,hz,hoff,hon,hj,ht,fun U' V' W' h' => all_plane_seven U' V' W' h' x hx,
    fun i => (h.all_nonzero i).2.1,fun i => card_contract U V W h J (a i) ?_,hl,hr⟩
  have hb : a i y₀ = 1 := inv_mul_cancel₀ (hon i)
  intro he; rw [he] at hb; exact zero_ne_one hb

#print axioms all_plane_seven
#print axioms bounds_of_reads
end R21.Outside
