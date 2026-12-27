import R21.CComm

set_option autoImplicit false
open Matrix Module
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}

def CommCertificate (E : Submodule K (Mat K)) : Prop :=
  ∃ (P : (Mat K)ˣ) (B C : Mat K), (P : Mat K) ∈ sliceSpace E ∧ B ∈ sliceSpace E ∧
    C ∈ sliceSpace E ∧ 3 ≤ (crossDiff P B C).rank

theorem Exact21.commCapacity (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hw : CommCertificate E) (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) :
    I.card ≤ 7 := by
  obtain ⟨P,B,C,hp,hb,hc,hr⟩ := hw
  have hd := (h.cover_compl E I hi).commutator_bound P B C hp hb hc
  rw [Finset.card_compl,Fintype.card_fin] at hd
  omega

theorem Exact21.nine_of_rank_two (h : Exact21 U V W) (E : Submodule K (Mat K))
    (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E)
    (P : (Mat K)ˣ) (B C : Mat K) (hp : (P : Mat K) ∈ sliceSpace E)
    (hb : B ∈ sliceSpace E) (hc : C ∈ sliceSpace E) (hr : 2 ≤ (crossDiff P B C).rank) :
    I.card ≤ 9 := by
  have hd := (h.cover_compl E I hi).noncommutative_lower P B C hp hb hc hr
  rw [Finset.card_compl,Fintype.card_fin] at hd
  omega

theorem Exact21.eight_comm (h : Exact21 U V W) (E : Submodule K (Mat K))
    (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) (hn : 8 ≤ I.card)
    (P : (Mat K)ˣ) (B C : Mat K) (hp : (P : Mat K) ∈ sliceSpace E)
    (hb : B ∈ sliceSpace E) (hc : C ∈ sliceSpace E) : (crossDiff P B C).rank ≤ 2 := by
  have hd := (h.cover_compl E I hi).commutator_bound P B C hp hb hc
  rw [Finset.card_compl,Fintype.card_fin] at hd
  omega

end R21
