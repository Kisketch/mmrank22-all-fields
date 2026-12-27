import R21.CNoConic

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K]

def shadow (X : Fin 5 → Mat K) : Fin 5 → Mat K :=
  ![!![1,0,0; 0,0,0; 0,0,0],
    !![X 1 0 0,X 1 0 1,1; X 1 1 0,X 1 1 1,0; 0,0,0],
    !![X 2 0 0,X 2 0 1,0; X 2 1 0,X 2 1 1,1; 0,0,0],
    !![X 3 0 0,X 3 0 1,0; X 3 1 0,X 3 1 1,0; 1,0,0],
    !![X 4 0 0,X 4 0 1,0; X 4 1 0,X 4 1 1,0; 0,1,0]]

abbrev ZSpace (X : Fin 5 → Mat K) := (koszul (shadow X)).mulVecLin.ker

variable {X : Fin 5 → Mat K} {z : Fin 30 → K}

theorem zrow (hz : z ∈ ZSpace X) (t : Fin 10) (a : Fin 3) :
    (shadow X (triples t).1 *ᵥ uncell z (faces t).1) a -
    (shadow X (triples t).2.1 *ᵥ uncell z (faces t).2.1) a +
    (shadow X (triples t).2.2 *ᵥ uncell z (faces t).2.2) a = 0 := by
  have h := uncell_koszul (shadow X) z
  change koszul (shadow X) *ᵥ z = 0 at hz
  rw [hz,map_zero] at h
  exact congrFun (congrFun h.symm t) a

theorem zrow0 (hz : z ∈ ZSpace X) :
    (z 12) - (X 1 0 0 * z 3 + X 1 0 1 * z 4 + z 5) + (X 2 0 0 * z 0 + X 2 0 1 * z 1) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 0 0

theorem zrow1 (hz : z ∈ ZSpace X) :
    (0) - (X 1 1 0 * z 3 + X 1 1 1 * z 4) + (X 2 1 0 * z 0 + X 2 1 1 * z 1 + z 2) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 0 1

theorem zrow3 (hz : z ∈ ZSpace X) :
    (z 15) - (X 1 0 0 * z 6 + X 1 0 1 * z 7 + z 8) + (X 3 0 0 * z 0 + X 3 0 1 * z 1) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 1 0

theorem zrow4 (hz : z ∈ ZSpace X) :
    (0) - (X 1 1 0 * z 6 + X 1 1 1 * z 7) + (X 3 1 0 * z 0 + X 3 1 1 * z 1) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 1 1

theorem zrow5 (hz : z ∈ ZSpace X) :
    (0) - (0) + (z 0) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 1 2

theorem zrow6 (hz : z ∈ ZSpace X) :
    (z 18) - (X 1 0 0 * z 9 + X 1 0 1 * z 10 + z 11) + (X 4 0 0 * z 0 + X 4 0 1 * z 1) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 2 0

theorem zrow7 (hz : z ∈ ZSpace X) :
    (0) - (X 1 1 0 * z 9 + X 1 1 1 * z 10) + (X 4 1 0 * z 0 + X 4 1 1 * z 1) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 2 1

theorem zrow8 (hz : z ∈ ZSpace X) :
    (0) - (0) + (z 1) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 2 2

theorem zrow9 (hz : z ∈ ZSpace X) :
    (z 21) - (X 2 0 0 * z 6 + X 2 0 1 * z 7) + (X 3 0 0 * z 3 + X 3 0 1 * z 4) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 3 0

theorem zrow10 (hz : z ∈ ZSpace X) :
    (0) - (X 2 1 0 * z 6 + X 2 1 1 * z 7 + z 8) + (X 3 1 0 * z 3 + X 3 1 1 * z 4) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 3 1

theorem zrow11 (hz : z ∈ ZSpace X) :
    (0) - (0) + (z 3) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 3 2

theorem zrow12 (hz : z ∈ ZSpace X) :
    (z 24) - (X 2 0 0 * z 9 + X 2 0 1 * z 10) + (X 4 0 0 * z 3 + X 4 0 1 * z 4) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 4 0

theorem zrow13 (hz : z ∈ ZSpace X) :
    (0) - (X 2 1 0 * z 9 + X 2 1 1 * z 10 + z 11) + (X 4 1 0 * z 3 + X 4 1 1 * z 4) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 4 1

theorem zrow14 (hz : z ∈ ZSpace X) :
    (0) - (0) + (z 4) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 4 2

theorem zrow15 (hz : z ∈ ZSpace X) :
    (z 27) - (X 3 0 0 * z 9 + X 3 0 1 * z 10) + (X 4 0 0 * z 6 + X 4 0 1 * z 7) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 5 0

theorem zrow16 (hz : z ∈ ZSpace X) :
    (0) - (X 3 1 0 * z 9 + X 3 1 1 * z 10) + (X 4 1 0 * z 6 + X 4 1 1 * z 7) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 5 1

theorem zrow17 (hz : z ∈ ZSpace X) :
    (0) - (z 9) + (z 7) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 5 2

theorem zrow18 (hz : z ∈ ZSpace X) :
    (X 1 0 0 * z 21 + X 1 0 1 * z 22 + z 23) - (X 2 0 0 * z 15 + X 2 0 1 * z 16) + (X 3 0 0 * z 12 + X 3 0 1 * z 13) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 6 0

theorem zrow19 (hz : z ∈ ZSpace X) :
    (X 1 1 0 * z 21 + X 1 1 1 * z 22) - (X 2 1 0 * z 15 + X 2 1 1 * z 16 + z 17) + (X 3 1 0 * z 12 + X 3 1 1 * z 13) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 6 1

theorem zrow20 (hz : z ∈ ZSpace X) :
    (0) - (0) + (z 12) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 6 2

theorem zrow21 (hz : z ∈ ZSpace X) :
    (X 1 0 0 * z 24 + X 1 0 1 * z 25 + z 26) - (X 2 0 0 * z 18 + X 2 0 1 * z 19) + (X 4 0 0 * z 12 + X 4 0 1 * z 13) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 7 0

theorem zrow22 (hz : z ∈ ZSpace X) :
    (X 1 1 0 * z 24 + X 1 1 1 * z 25) - (X 2 1 0 * z 18 + X 2 1 1 * z 19 + z 20) + (X 4 1 0 * z 12 + X 4 1 1 * z 13) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 7 1

theorem zrow23 (hz : z ∈ ZSpace X) :
    (0) - (0) + (z 13) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 7 2

theorem zrow24 (hz : z ∈ ZSpace X) :
    (X 1 0 0 * z 27 + X 1 0 1 * z 28 + z 29) - (X 3 0 0 * z 18 + X 3 0 1 * z 19) + (X 4 0 0 * z 15 + X 4 0 1 * z 16) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 8 0

theorem zrow25 (hz : z ∈ ZSpace X) :
    (X 1 1 0 * z 27 + X 1 1 1 * z 28) - (X 3 1 0 * z 18 + X 3 1 1 * z 19) + (X 4 1 0 * z 15 + X 4 1 1 * z 16) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 8 1

theorem zrow26 (hz : z ∈ ZSpace X) :
    (0) - (z 18) + (z 16) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 8 2

theorem zrow27 (hz : z ∈ ZSpace X) :
    (X 2 0 0 * z 27 + X 2 0 1 * z 28) - (X 3 0 0 * z 24 + X 3 0 1 * z 25) + (X 4 0 0 * z 21 + X 4 0 1 * z 22) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 9 0

theorem zrow28 (hz : z ∈ ZSpace X) :
    (X 2 1 0 * z 27 + X 2 1 1 * z 28 + z 29) - (X 3 1 0 * z 24 + X 3 1 1 * z 25) + (X 4 1 0 * z 21 + X 4 1 1 * z 22) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 9 1

theorem zrow29 (hz : z ∈ ZSpace X) :
    (0) - (z 24) + (z 22) = 0 := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,uncell,cell,shadow,triples,faces,add_assoc]
    using zrow hz 9 2

end R21
