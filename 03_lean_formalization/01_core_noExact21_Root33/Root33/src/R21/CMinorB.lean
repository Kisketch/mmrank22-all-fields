import R21.CKoszul

set_option autoImplicit false
open Matrix Module

namespace Kernel21.C.MinorB

def A : Full ℤ := koszul (axesB ℤ)

def r0 : Fin 26 → Fin 30 := pick 26 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c0 : Fin 26 → Fin 30 := pick 26 [2,3,4,5,6,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
def r1 : Fin 25 → Fin 30 := pick 25 [0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c1 : Fin 25 → Fin 30 := pick 25 [3,4,5,6,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
def r2 : Fin 24 → Fin 30 := pick 24 [0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c2 : Fin 24 → Fin 30 := pick 24 [4,5,6,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
def r3 : Fin 23 → Fin 30 := pick 23 [0,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c3 : Fin 23 → Fin 30 := pick 23 [4,5,6,8,9,10,11,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
def r4 : Fin 22 → Fin 30 := pick 22 [0,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c4 : Fin 22 → Fin 30 := pick 22 [4,5,8,9,10,11,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
def r5 : Fin 21 → Fin 30 := pick 21 [0,3,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c5 : Fin 21 → Fin 30 := pick 21 [4,5,8,9,10,11,13,14,16,17,19,20,21,22,23,24,25,26,27,28,29]
def r6 : Fin 20 → Fin 30 := pick 20 [0,3,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c6 : Fin 20 → Fin 30 := pick 20 [4,5,8,10,11,13,14,16,17,19,20,21,22,23,24,25,26,27,28,29]
def r7 : Fin 19 → Fin 30 := pick 19 [0,3,6,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c7 : Fin 19 → Fin 30 := pick 19 [4,5,8,10,11,13,14,16,17,19,20,21,23,24,25,26,27,28,29]
def r8 : Fin 18 → Fin 30 := pick 18 [0,3,6,10,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c8 : Fin 18 → Fin 30 := pick 18 [5,8,10,11,13,14,16,17,19,20,21,23,24,25,26,27,28,29]
def r9 : Fin 17 → Fin 30 := pick 17 [0,3,6,10,13,14,15,16,17,18,19,20,21,22,23,24,26]
def c9 : Fin 17 → Fin 30 := pick 17 [5,8,10,11,13,14,16,17,19,20,21,23,24,26,27,28,29]
def r10 : Fin 16 → Fin 30 := pick 16 [0,3,6,10,13,15,16,17,18,19,20,21,22,23,24,26]
def c10 : Fin 16 → Fin 30 := pick 16 [8,10,11,13,14,16,17,19,20,21,23,24,26,27,28,29]
def r11 : Fin 15 → Fin 30 := pick 15 [3,6,10,13,15,16,17,18,19,20,21,22,23,24,26]
def c11 : Fin 15 → Fin 30 := pick 15 [8,10,11,14,16,17,19,20,21,23,24,26,27,28,29]
def r12 : Fin 14 → Fin 30 := pick 14 [3,6,10,13,16,17,18,19,20,21,22,23,24,26]
def c12 : Fin 14 → Fin 30 := pick 14 [8,10,11,14,16,17,19,20,21,23,24,26,27,29]
def r13 : Fin 13 → Fin 30 := pick 13 [3,6,10,13,17,18,19,20,21,22,23,24,26]
def c13 : Fin 13 → Fin 30 := pick 13 [8,10,11,14,16,17,19,20,21,23,24,26,29]
def r14 : Fin 12 → Fin 30 := pick 12 [3,6,10,13,17,19,20,21,22,23,24,26]
def c14 : Fin 12 → Fin 30 := pick 12 [8,10,11,14,16,17,19,20,21,24,26,29]
def r15 : Fin 11 → Fin 30 := pick 11 [3,6,10,13,17,20,21,22,23,24,26]
def c15 : Fin 11 → Fin 30 := pick 11 [8,10,11,14,16,19,20,21,24,26,29]
def r16 : Fin 10 → Fin 30 := pick 10 [3,6,10,13,17,21,22,23,24,26]
def c16 : Fin 10 → Fin 30 := pick 10 [8,10,11,14,16,19,20,24,26,29]
def r17 : Fin 9 → Fin 30 := pick 9 [3,6,13,17,21,22,23,24,26]
def c17 : Fin 9 → Fin 30 := pick 9 [10,11,14,16,19,20,24,26,29]
def r18 : Fin 8 → Fin 30 := pick 8 [6,13,17,21,22,23,24,26]
def c18 : Fin 8 → Fin 30 := pick 8 [10,11,14,19,20,24,26,29]
def r19 : Fin 7 → Fin 30 := pick 7 [6,13,21,22,23,24,26]
def c19 : Fin 7 → Fin 30 := pick 7 [11,14,19,20,24,26,29]
def r20 : Fin 6 → Fin 30 := pick 6 [6,13,22,23,24,26]
def c20 : Fin 6 → Fin 30 := pick 6 [11,14,19,20,24,29]
def r21 : Fin 5 → Fin 30 := pick 5 [6,13,23,24,26]
def c21 : Fin 5 → Fin 30 := pick 5 [11,14,19,24,29]
def r22 : Fin 4 → Fin 30 := pick 4 [6,13,23,26]
def c22 : Fin 4 → Fin 30 := pick 4 [11,14,19,24]
def r23 : Fin 3 → Fin 30 := pick 3 [6,13,23]
def c23 : Fin 3 → Fin 30 := pick 3 [11,14,24]
def r24 : Fin 2 → Fin 30 := pick 2 [13,23]
def c24 : Fin 2 → Fin 30 := pick 2 [14,24]
def r25 : Fin 1 → Fin 30 := pick 1 [23]
def c25 : Fin 1 → Fin 30 := pick 1 [14]
def r26 : Fin 0 → Fin 30 := pick 0 []
def c26 : Fin 0 → Fin 30 := pick 0 []

set_option maxHeartbeats 2000000 in
theorem cut0 : (A.submatrix r0 c0).det =
    (-1 : ℤ)^(1+0 : ℕ) * A (r0 1) (c0 0) * (A.submatrix r1 c1).det :=
  peel A r0 c0 1 0 r1 c1 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut1 : (A.submatrix r1 c1).det =
    (-1 : ℤ)^(1+0 : ℕ) * A (r1 1) (c1 0) * (A.submatrix r2 c2).det :=
  peel A r1 c1 1 0 r2 c2 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut2 : (A.submatrix r2 c2).det =
    (-1 : ℤ)^(2+9 : ℕ) * A (r2 2) (c2 9) * (A.submatrix r3 c3).det :=
  peel A r2 c2 2 9 r3 c3 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut3 : (A.submatrix r3 c3).det =
    (-1 : ℤ)^(2+2 : ℕ) * A (r3 2) (c3 2) * (A.submatrix r4 c4).det :=
  peel A r3 c3 2 2 r4 c4 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut4 : (A.submatrix r4 c4).det =
    (-1 : ℤ)^(3+10 : ℕ) * A (r4 3) (c4 10) * (A.submatrix r5 c5).det :=
  peel A r4 c4 3 10 r5 c5 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut5 : (A.submatrix r5 c5).det =
    (-1 : ℤ)^(3+3 : ℕ) * A (r5 3) (c5 3) * (A.submatrix r6 c6).det :=
  peel A r5 c5 3 3 r6 c6 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut6 : (A.submatrix r6 c6).det =
    (-1 : ℤ)^(3+12 : ℕ) * A (r6 3) (c6 12) * (A.submatrix r7 c7).det :=
  peel A r6 c6 3 12 r7 c7 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut7 : (A.submatrix r7 c7).det =
    (-1 : ℤ)^(4+0 : ℕ) * A (r7 4) (c7 0) * (A.submatrix r8 c8).det :=
  peel A r7 c7 4 0 r8 c8 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut8 : (A.submatrix r8 c8).det =
    (-1 : ℤ)^(4+13 : ℕ) * A (r8 4) (c8 13) * (A.submatrix r9 c9).det :=
  peel A r8 c8 4 13 r9 c9 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut9 : (A.submatrix r9 c9).det =
    (-1 : ℤ)^(5+0 : ℕ) * A (r9 5) (c9 0) * (A.submatrix r10 c10).det :=
  peel A r9 c9 5 0 r10 c10 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut10 : (A.submatrix r10 c10).det =
    (-1 : ℤ)^(0+3 : ℕ) * A (r10 0) (c10 3) * (A.submatrix r11 c11).det :=
  peel A r10 c10 0 3 r11 c11 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut11 : (A.submatrix r11 c11).det =
    (-1 : ℤ)^(4+13 : ℕ) * A (r11 4) (c11 13) * (A.submatrix r12 c12).det :=
  peel A r11 c11 4 13 r12 c12 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut12 : (A.submatrix r12 c12).det =
    (-1 : ℤ)^(4+12 : ℕ) * A (r12 4) (c12 12) * (A.submatrix r13 c13).det :=
  peel A r12 c12 4 12 r13 c13 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut13 : (A.submatrix r13 c13).det =
    (-1 : ℤ)^(5+9 : ℕ) * A (r13 5) (c13 9) * (A.submatrix r14 c14).det :=
  peel A r13 c13 5 9 r14 c14 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut14 : (A.submatrix r14 c14).det =
    (-1 : ℤ)^(5+5 : ℕ) * A (r14 5) (c14 5) * (A.submatrix r15 c15).det :=
  peel A r14 c14 5 5 r15 c15 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut15 : (A.submatrix r15 c15).det =
    (-1 : ℤ)^(5+7 : ℕ) * A (r15 5) (c15 7) * (A.submatrix r16 c16).det :=
  peel A r15 c15 5 7 r16 c16 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut16 : (A.submatrix r16 c16).det =
    (-1 : ℤ)^(2+0 : ℕ) * A (r16 2) (c16 0) * (A.submatrix r17 c17).det :=
  peel A r16 c16 2 0 r17 c17 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut17 : (A.submatrix r17 c17).det =
    (-1 : ℤ)^(0+3 : ℕ) * A (r17 0) (c17 3) * (A.submatrix r18 c18).det :=
  peel A r17 c17 0 3 r18 c18 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut18 : (A.submatrix r18 c18).det =
    (-1 : ℤ)^(2+0 : ℕ) * A (r18 2) (c18 0) * (A.submatrix r19 c19).det :=
  peel A r18 c18 2 0 r19 c19 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut19 : (A.submatrix r19 c19).det =
    (-1 : ℤ)^(2+5 : ℕ) * A (r19 2) (c19 5) * (A.submatrix r20 c20).det :=
  peel A r19 c19 2 5 r20 c20 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut20 : (A.submatrix r20 c20).det =
    (-1 : ℤ)^(2+3 : ℕ) * A (r20 2) (c20 3) * (A.submatrix r21 c21).det :=
  peel A r20 c20 2 3 r21 c21 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut21 : (A.submatrix r21 c21).det =
    (-1 : ℤ)^(3+4 : ℕ) * A (r21 3) (c21 4) * (A.submatrix r22 c22).det :=
  peel A r21 c21 3 4 r22 c22 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut22 : (A.submatrix r22 c22).det =
    (-1 : ℤ)^(3+2 : ℕ) * A (r22 3) (c22 2) * (A.submatrix r23 c23).det :=
  peel A r22 c22 3 2 r23 c23 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut23 : (A.submatrix r23 c23).det =
    (-1 : ℤ)^(0+0 : ℕ) * A (r23 0) (c23 0) * (A.submatrix r24 c24).det :=
  peel A r23 c23 0 0 r24 c24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut24 : (A.submatrix r24 c24).det =
    (-1 : ℤ)^(0+1 : ℕ) * A (r24 0) (c24 1) * (A.submatrix r25 c25).det :=
  peel A r24 c24 0 1 r25 c25 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
theorem cut25 : (A.submatrix r25 c25).det =
    (-1 : ℤ)^(0+0 : ℕ) * A (r25 0) (c25 0) * (A.submatrix r26 c26).det :=
  peel A r25 c25 0 0 r26 c26 (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem signed : (A.submatrix r0 c0).det = 1 := by
  rw [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, cut10, cut11, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19, cut20, cut21, cut22, cut23, cut24, cut25, Matrix.det_isEmpty]
  decide

end Kernel21.C.MinorB
