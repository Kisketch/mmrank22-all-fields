import R21.D0DoubleChart

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem saturated_four (P Q R X Y W : Submodule K (J → K)) (y t : J → K)
    (hJ : Fintype.card J = 10) (hq : finrank K Q = 4) (hr : finrank K R = 6)
    (hw : finrank K W = 2) (hY : finrank K Y = 2)
    (hWQ : W ≤ Q) (hYQ : Y ≤ Q) (hX : X * Q ≤ R)
    (hy : ∀ u ∈ W, y * u ∈ R) (ht : ∀ v ∈ Y, t * v ∈ R)
    (hP : P = K ∙ t ⊔ (K ∙ y ⊔ X)) (hg : R ⊔ P * Q = ⊤)
    (a b : J → K) (ha : a ∈ Q) (hb : b ∈ Q) (h : y * a + t * b ∈ R) :
    a ∈ W ∧ b ∈ Y := by
  classical
  let f : (J → K) × (J → K) →ₗ[K] ((J → K) ⧸ R) :=
    R.mkQ.comp ((LinearMap.mulLeft K y).coprod (LinearMap.mulLeft K t))
  let A := Q.prod Q
  let B := W.prod Y
  have eq (u v : J → K) : f (u,v) = R.mkQ (y*u + t*v) := rfl
  have hBA : B ≤ A := fun _ h => ⟨hWQ h.1,hYQ h.2⟩
  have h0 : B ≤ f.ker := by
    rintro ⟨u,v⟩ h
    rw [LinearMap.mem_ker, eq]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (R.add_mem (hy _ h.1) (ht _ h.2))
  have hs : A.map f = ⊤ := by
    have hm : R ≤ (A.map f).comap R.mkQ := by
      intro z hz
      change R.mkQ z ∈ A.map f
      rw [show R.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
      exact Submodule.zero_mem _
    have hl : ⊤ ≤ (A.map f).comap R.mkQ := by
      rw [← hg]
      apply sup_le hm
      apply Submodule.mul_le.mpr
      intro p hp q hq'
      rw [hP] at hp
      obtain ⟨t',ht',w,hw',rfl⟩ := Submodule.mem_sup.mp hp
      obtain ⟨y',hy',x,hx,rfl⟩ := Submodule.mem_sup.mp hw'
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht'
      obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hy'
      change R.mkQ _ ∈ A.map f
      rw [add_mul, add_mul, ← add_assoc, map_add]
      apply Submodule.add_mem
      · refine ⟨(d • q,c • q), ⟨Q.smul_mem _ hq', Q.smul_mem _ hq'⟩, ?_⟩
        rw [eq, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, add_comm]
      · exact hm (hX (Submodule.mul_mem_mul hx hq'))
    apply top_unique
    intro z _
    obtain ⟨v,rfl⟩ := R.mkQ_surjective z
    exact hl (Submodule.mem_top (x := v))
  have hh := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq A,
    Submodule.map_comap_subtype, hs, finrank_top] at hh
  have hm := R.finrank_quotient_add_finrank
  rw [Module.finrank_pi,hJ,hr] at hm
  have hA : finrank K A = 8 := by
    unfold A
    rw [prod_dimension, hq]
  have hB : finrank K B = 4 := by
    unfold B
    rw [prod_dimension, hw, hY]
  have heq : B = A ⊓ f.ker :=
    Submodule.eq_of_le_of_finrank_eq (le_inf hBA h0) (by omega)
  have hav : (a,b) ∈ A ⊓ f.ker := by
    refine ⟨⟨ha,hb⟩, ?_⟩
    change f (a,b) = 0
    rw [eq]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  rw [← heq] at hav
  exact hav



namespace DoubleChart

variable (C : DoubleChart K J)

def flip : DoubleChart K J where
  X := C.Y
  Y := C.X
  P := C.Q
  Q := C.P
  R := C.R
  B := C.B
  x := C.y
  y := C.x
  card := C.card
  rX := C.rY
  rY := C.rX
  rP := C.rQ
  rQ := C.rP
  rR := C.rR
  rB := C.rB
  unitX := C.unitY
  unitY := C.unitX
  xX := C.yY
  yY := C.xX
  nx := C.ny
  ny := C.nx
  XP := C.YQ
  YQ := C.XP
  XA := by rw [mul_comm]; exact C.YA
  YA := by rw [mul_comm]; exact C.XA
  XC := by rw [mul_comm]; exact C.YC
  YC := by rw [mul_comm]; exact C.XC
  XY := by rw [mul_comm]; exact C.XY
  xQ := C.yP
  yP := C.xQ
  upper := by rw [sup_comm]; exact C.upper
  RB := C.RB
  total := by rw [mul_comm]; exact C.total
  sep := fun a ha b hb h => (C.sep b hb a ha (by rwa [add_comm])).symm
  pOut := C.qOut
  qOut := C.pOut
  costX := C.costY
  costY := C.costX
  shortX := C.shortY
  shortY := C.shortX

def W := C.P ⊓ C.Q
def L := C.P ⊓ C.R
def M := C.Q ⊓ C.R

theorem P_le : C.P ≤ C.B := le_sup_left.trans C.upper
theorem Q_le : C.Q ≤ C.B := le_sup_right.trans C.upper
theorem X_le : C.X ≤ C.R := by
  intro w hw
  simpa only [mul_one] using C.XY (Submodule.mul_mem_mul hw C.unitY)
theorem Y_le : C.Y ≤ C.R := C.flip.X_le
theorem X_sub : C.X ≤ C.L := le_inf C.XP C.X_le
theorem Y_sub : C.Y ≤ C.M := le_inf C.YQ C.Y_le
theorem oneR : (1 : J → K) ∈ C.R := C.X_le C.unitX

theorem W_le : C.W ≤ C.R := by
  intro w hw
  exact (C.sep w hw.1 (-w) (C.Q.neg_mem hw.2) (by rw [add_neg_cancel]; exact C.R.zero_mem)).1

theorem L_upper : finrank K C.L ≤ 3 := by
  have hlt : C.L < C.P := lt_of_le_of_ne inf_le_left
    (fun h => C.pOut (h.ge.trans inf_le_right))
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [C.rP] at h
  omega

theorem L_dim (h : finrank K C.R = 4 ∨ finrank K C.W = 3) : finrank K C.L = 3 := by
  have hu := C.L_upper
  rcases h with hr|hw
  · have hs : C.P ⊔ C.R < C.B := by
      apply lt_of_le_of_ne (sup_le C.P_le C.RB)
      intro he
      apply C.qOut
      intro v hv
      obtain ⟨u,hu,w,hw,huw⟩ := Submodule.mem_sup.mp (he.ge (C.Q_le hv))
      have h1 : -u+v ∈ C.R := by rw [← huw, ← add_assoc, neg_add_cancel,zero_add]; exact hw
      exact (C.sep _ (C.P.neg_mem hu) _ hv h1).2
    have hl := Submodule.finrank_lt_finrank_of_lt hs
    have hh := Submodule.finrank_sup_add_finrank_inf_eq C.P C.R
    rw [C.rP,hr] at hh
    rw [C.rB] at hl
    unfold L at hu ⊢
    omega
  · have hl : C.W ≤ C.L := le_inf inf_le_left C.W_le
    exact le_antisymm hu (hw.ge.trans (Submodule.finrank_mono hl))

theorem product_test (a b : J → K) (ha : a ∈ C.P) (ha' : a ∉ C.X)
    (hb : b ∈ C.P) (hb' : b ∉ K ∙ a ⊔ C.X)
    (v w : J → K) (hv : v ∈ C.Q) (hw : w ∈ C.Q)
    (he : a*v + b*w ∈ C.B) : v ∈ C.Y ∧ w ∈ C.Y := by
  have hP : C.P = K ∙ b ⊔ (K ∙ a ⊔ C.X) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [sup_le_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem]
      exact ⟨hb,ha,C.XP⟩
    · rw [line_sum _ hb',line_sum _ ha',C.rX,C.rP]
  exact saturated_four C.P C.Q C.B C.X C.Y C.Y a b C.card C.rQ C.rB C.rY C.rY
    C.YQ C.YQ C.XA (fun z hz => C.YA (Submodule.mul_mem_mul ha hz))
    (fun z hz => C.YA (Submodule.mul_mem_mul hb hz)) hP C.total v w hv hw he

theorem product_nz (a v : J → K) (ha : a ∈ C.P) (ha' : a ∉ C.X)
    (hv : v ∈ C.Q) (he : a*v ∈ C.B) : v ∈ C.Y := by
  have hn : ¬ C.P ≤ K ∙ a ⊔ C.X := by
    intro h
    have hl := (Submodule.finrank_mono h).trans (one_more _ _)
    rw [C.rP,C.rX] at hl
    omega
  obtain ⟨b,hb,hb'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  exact (C.product_test a b ha ha' hb hb' v 0 hv C.Q.zero_mem (by simpa using he)).1

end DoubleChart
end Kernel21.D0