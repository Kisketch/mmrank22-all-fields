import R21.WIndependent
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)}

def CleanPair (B H : Submodule K (J → K)) : Prop :=
  ∀ m ∈ B, ∀ b ∈ H, m * b = 0 → m = 0 ∨ b = 0

theorem Regular.clean (h : Regular B H) (hd : finrank K B = 3) : CleanPair B H := by
  intro m hm b hb hz
  by_cases h0 : b = 0
  · exact Or.inr h0
  left
  let f := (LinearMap.mulRight K b).domRestrict B
  have he : f.range = Part B b := by exact LinearMap.range_domRestrict _ _
  have hd' := f.finrank_range_add_finrank_ker
  rw [he,h b hb h0,hd] at hd'
  have hk : f.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hm' : (⟨m,hm⟩ : B) ∈ f.ker := hz
  rw [hk,Submodule.mem_bot] at hm'
  exact congrArg Subtype.val hm'

theorem chain (h : CleanPair B H) (hd : finrank K B = 3) (he : finrank K (B * H) ≤ 4)
    (b c : J → K) (hb : b ∈ H) (hc : c ∈ H) (hc0 : c ≠ 0) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x ≠ 0 ∧ x * b = y * c ∧ y * b = z * c := by
  let P := B * H
  let a : B →ₗ[K] P := ((LinearMap.mulRight K b).domRestrict B).codRestrict P
    (fun m => Submodule.mul_mem_mul m.property hb)
  let d : B →ₗ[K] P := ((LinearMap.mulRight K c).domRestrict B).codRestrict P
    (fun m => Submodule.mul_mem_mul m.property hc)
  let f : (B × B × B) →ₗ[K] P × P := {
    toFun := fun v => (a v.1 - d v.2.1, a v.2.1 - d v.2.2)
    map_add' := by intros; apply Prod.ext <;> simp [add_sub_add_comm]
    map_smul' := by intros; apply Prod.ext <;> simp [smul_sub] }
  have hf := f.finrank_range_add_finrank_ker
  have ht := Submodule.finrank_le f.range
  rw [Module.finrank_prod,Module.finrank_prod,hd] at hf
  rw [Module.finrank_prod] at ht
  change finrank K P ≤ 4 at he
  have hn : f.ker ≠ ⊥ := by intro hz;rw [hz,finrank_bot] at hf;omega
  obtain ⟨⟨x,y,z⟩,hw,hne⟩ := f.ker.ne_bot_iff.mp hn
  have hw' := LinearMap.mem_ker.mp hw
  have h1 : x.val * b = y.val * c :=
    congrArg Subtype.val (sub_eq_zero.mp (congrArg Prod.fst hw') : a x = d y)
  have h2 : y.val * b = z.val * c :=
    congrArg Subtype.val (sub_eq_zero.mp (congrArg Prod.snd hw') : a y = d z)
  refine ⟨x.val,x.property,y.val,y.property,z.val,z.property,?_,h1,h2⟩
  intro hx
  have hy := (h y.val y.property c hc (by rw [← h1,hx,zero_mul])).resolve_right hc0
  have hz := (h z.val z.property c hc (by rw [← h2,hy,zero_mul])).resolve_right hc0
  exact hne (Prod.ext (Subtype.ext hx) (Prod.ext (Subtype.ext hy) (Subtype.ext hz)))

end R21.W
