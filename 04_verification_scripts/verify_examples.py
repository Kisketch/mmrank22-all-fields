"""Exact verification of Worked Examples used in the paper (Example 2.3):
1. Strassen (1969) <2,2,2> length-7 conductor spaces over Q(e0, e1).
2. Laderman (1976) <3,3,3> length-23 exact verification over Q:
   - All 729 Brent equations in both entrywise AB and trace-paired BA conventions.
   - All 18 disjoint support sets J (3 per orientation across all 6 G_6 orientations)
     confirming common image line for U_i on J and rank 8 for W_i outside J => d >= 3, e >= 3.
   - Exact rational row reduction at eta = (1, 2, 4)^T giving stacked ranks 20 and 23
     in every orientation => d <= 3 and z = 0, hence (d, e, z) = (3, 3, 0) over Q(eta_1, eta_2, eta_3).
"""
from __future__ import annotations

import json
from pathlib import Path
import sympy as sp


def mat_from_form(d: dict[tuple[int, int], int], n: int = 2) -> sp.Matrix:
    M = sp.zeros(n, n)
    for (a, b), c in d.items():
        M[b, a] = c
    return M


def colon_basis(X_mat: sp.Matrix, M_mat: sp.Matrix, r: int) -> list[sp.Matrix]:
    ann = X_mat.T.nullspace()
    rows = [
        [sp.simplify(a[i] * M_mat[m_idx, i]) for i in range(r)]
        for m_idx in range(M_mat.rows)
        for a in ann
    ]
    return sp.Matrix(rows).nullspace()


def verify_strassen() -> None:
    A_forms = [
        {(0, 0): 1, (1, 1): 1},
        {(1, 0): 1, (1, 1): 1},
        {(0, 0): 1},
        {(1, 1): 1},
        {(0, 0): 1, (0, 1): 1},
        {(1, 0): 1, (0, 0): -1},
        {(0, 1): 1, (1, 1): -1},
    ]
    B_forms = [
        {(0, 0): 1, (1, 1): 1},
        {(0, 0): 1},
        {(0, 1): 1, (1, 1): -1},
        {(1, 0): 1, (0, 0): -1},
        {(1, 1): 1},
        {(0, 0): 1, (0, 1): 1},
        {(1, 0): 1, (1, 1): 1},
    ]
    W = [
        sp.Matrix([[1, 0], [0, 1]]),
        sp.Matrix([[0, 0], [1, -1]]),
        sp.Matrix([[0, 1], [0, 1]]),
        sp.Matrix([[1, 0], [1, 0]]),
        sp.Matrix([[-1, 1], [0, 0]]),
        sp.Matrix([[0, 0], [0, 1]]),
        sp.Matrix([[1, 0], [0, 0]]),
    ]
    U_ab = [mat_from_form(d, 2) for d in A_forms]
    V_ab = [mat_from_form(d, 2) for d in B_forms]
    for a in range(2):
        for b in range(2):
            for c in range(2):
                for d in range(2):
                    A = sp.Matrix(2, 2, lambda r, s: 1 if (r, s) == (a, b) else 0)
                    B = sp.Matrix(2, 2, lambda r, s: 1 if (r, s) == (c, d) else 0)
                    rhs = sp.zeros(2, 2)
                    for i in range(7):
                        rhs += (U_ab[i] * A).trace() * (V_ab[i] * B).trace() * W[i]
                    assert A * B == rhs
    # Swap A, B for BA = sum tr(U A) tr(V B) W
    U, V = V_ab, U_ab
    for a in range(2):
        for b in range(2):
            for c in range(2):
                for d in range(2):
                    A = sp.Matrix(2, 2, lambda r, s: 1 if (r, s) == (a, b) else 0)
                    B = sp.Matrix(2, 2, lambda r, s: 1 if (r, s) == (c, d) else 0)
                    rhs = sp.zeros(2, 2)
                    for i in range(7):
                        rhs += (U[i] * A).trace() * (V[i] * B).trace() * W[i]
                    assert B * A == rhs
    print("STRASSEN_BA_VERIFIED = 64/64")
    e0, e1 = sp.symbols("e0 e1")
    eta = sp.Matrix([e0, e1])
    M = sp.Matrix.vstack(
        *[
            sp.Matrix(
                [
                    (sp.Matrix([[1 if k == j else 0 for k in range(2)]]) * U[i] * eta)[0]
                    for i in range(7)
                ]
            ).T
            for j in range(2)
        ]
    )
    Gamma = sp.Matrix(
        [
            [(W[i] * sp.Matrix(2, 2, lambda r, s: 1 if (r, s) == (a, b) else 0)).trace() for i in range(7)]
            for a in range(2)
            for b in range(2)
        ]
    ).T
    B_cols = []
    for row in range(2):
        B = sp.zeros(2, 2)
        B[row, 0] = e1
        B[row, 1] = -e0
        B_cols.append([(V[i] * B).trace() for i in range(7)])
    B_eta = sp.Matrix(B_cols).T
    D = colon_basis(Gamma, M, 7)
    Z = colon_basis(B_eta, M, 7)
    MD_cols = [[sp.simplify(w[i] * M[m_idx, i]) for i in range(7)] for w in D for m_idx in range(2)]
    MD = sp.Matrix(MD_cols).T if MD_cols else sp.zeros(7, 0)
    print(f"Strassen ranks: U={[m.rank() for m in U]}, V={[m.rank() for m in V]}, W={[m.rank() for m in W]}")
    print(f"Strassen dim(M)={M.rank()}, dim(Gamma)={Gamma.rank()}, dim(B_eta)={B_eta.rank()}")
    print(f"Strassen (d, e, z) = ({len(D)}, {MD.rank() if MD.cols else 0}, {len(Z)})")
    assert (len(D), MD.rank(), len(Z)) == (3, 3, 1)


def verify_laderman_conductors() -> None:
    here = Path(__file__).resolve()
    candidates = [
        here.parent / "laderman23.json",
        here.parents[1] / "04_verification_scripts" / "laderman23.json",
        here.parents[2] / "04_verification_scripts" / "laderman23.json",
        here.parents[2]
        / "02_rigorous_math_proof"
        / "04_upper_bound_23_and_r_le_20"
        / "upstream_r_le_20_and_le_23"
        / "certsearch"
        / "laderman23.json",
    ]
    lad_path = next(p for p in candidates if p.exists())
    data = json.loads(lad_path.read_text(encoding="utf-8"))
    U_raw, V_raw, W_raw = data["U"], data["V"], data["W"]

    def to_mat(vec) -> sp.Matrix:
        if len(vec) == 3 and isinstance(vec[0], list):
            return sp.Matrix(vec)
        return sp.Matrix(3, 3, lambda r, c: vec[3 * r + c])

    # Entrywise AB -> trace-paired BA via (U^tr, V^tr, W^tr) = (V^ent^T, U^ent^T, W^ent)
    U_ent = [to_mat(x) for x in U_raw]
    V_ent = [to_mat(x) for x in V_raw]
    W_ent = [to_mat(x) for x in W_raw]

    U0 = [m.T for m in V_ent]
    V0 = [m.T for m in U_ent]
    W0 = [m for m in W_ent]

    # Verify all 81 pairs (729 equations) in trace-paired BA convention
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    A = sp.Matrix(3, 3, lambda r, s: 1 if (r, s) == (a, b) else 0)
                    B = sp.Matrix(3, 3, lambda r, s: 1 if (r, s) == (c, d) else 0)
                    rhs = sp.zeros(3, 3)
                    for i in range(23):
                        t1 = int((U0[i] * A).trace())
                        t2 = int((V0[i] * B).trace())
                        if t1 and t2:
                            rhs += (t1 * t2) * W0[i]
                    assert B * A == rhs
    print("LADERMAN_BA_VERIFIED = 81/81 matrix pairs (729/729 Brent equations)")

    # Exact 18 support sets J from Example 2.3 (1-indexed)
    paper_J = {
        "(U,V,W)": [[6, 14, 19], [1, 2, 13, 20, 22], [8, 10, 17, 21, 23]],
        "(V,W,U)": [[3, 11, 19], [2, 6, 8, 21, 22], [13, 14, 17, 20, 23]],
        "(W,U,V)": [[1, 10, 19], [2, 3, 17, 20, 21], [8, 11, 13, 22, 23]],
        "(V^T,U^T,W^T)": [[6, 14, 19], [3, 5, 18, 20, 21], [9, 11, 15, 22, 23]],
        "(U^T,W^T,V^T)": [[1, 10, 19], [5, 6, 9, 21, 22], [14, 15, 18, 20, 23]],
        "(W^T,V^T,U^T)": [[3, 11, 19], [1, 5, 15, 20, 22], [9, 10, 18, 21, 23]],
    }

    orients = [
        ("(U,V,W)", U0, V0, W0),
        ("(V,W,U)", V0, W0, U0),
        ("(W,U,V)", W0, U0, V0),
        ("(V^T,U^T,W^T)", [m.T for m in V0], [m.T for m in U0], [m.T for m in W0]),
        ("(U^T,W^T,V^T)", [m.T for m in U0], [m.T for m in W0], [m.T for m in V0]),
        ("(W^T,V^T,U^T)", [m.T for m in W0], [m.T for m in V0], [m.T for m in U0]),
    ]

    eta_q = sp.Matrix([1, 2, 4])
    h_rows_q = [sp.Matrix([[-2, 1, 0]]), sp.Matrix([[-4, 0, 1]])]

    print("Exact Q verification of Example 2.3 (18 support sets J + eta=(1,2,4)^T ranks 20 and 23):")
    for name, Uo, Vo, Wo in orients:
        J_list = paper_J[name]
        # 1. Verify disjointness, common image line of U_i on J, and dim span(W_{J^c}) == 8
        all_idx = [i for J in J_list for i in J]
        assert len(all_idx) == len(set(all_idx)), f"Non-disjoint J sets in {name}"
        for J in J_list:
            # Columns of all U_i for i in J must span a 1D space
            col_mat = sp.Matrix.hstack(*[Uo[i - 1] for i in J])
            assert col_mat.rank() == 1, f"U_i on J={J} in {name} do not share a common image line"
            # W_i outside J must span dimension 8
            outside = [i for i in range(1, 24) if i not in J]
            w_out = sp.Matrix([[Wo[i - 1][r, c] for r in range(3) for c in range(3)] for i in outside])
            assert w_out.rank() == 8, f"W outside J={J} in {name} has rank {w_out.rank()} != 8"

        # 2. Exact Q specialization at eta = (1, 2, 4)^T
        M_rows = [[(Uo[i] * eta_q)[j] for i in range(23)] for j in range(3)]
        Gamma_rows = [[Wo[i][b, a] for i in range(23)] for a in range(3) for b in range(3)]
        Gamma_mat = sp.Matrix(Gamma_rows)
        assert Gamma_mat.rank() == 9
        N_Gamma = sp.Matrix([v.T for v in Gamma_mat.nullspace()])
        assert N_Gamma.rows == 14

        B_rows = []
        for r_idx in range(3):
            for h in h_rows_q:
                B = sp.zeros(3, 3)
                for c_idx in range(3):
                    B[r_idx, c_idx] = h[0, c_idx]
                B_rows.append([(Vo[i] * B).trace() for i in range(23)])
        B_mat = sp.Matrix(B_rows)
        assert B_mat.rank() == 6
        N_B = sp.Matrix([v.T for v in B_mat.nullspace()])
        assert N_B.rows == 17

        stack_D = sp.Matrix.vstack(*[N_Gamma * sp.diag(*M_rows[j]) for j in range(3)])
        stack_Z = sp.Matrix.vstack(*[N_B * sp.diag(*M_rows[j]) for j in range(3)])
        rk_D = int(stack_D.rank())
        rk_Z = int(stack_Z.rank())
        assert rk_D == 20 and rk_Z == 23, f"{name}: got ranks ({rk_D}, {rk_Z}), expected (20, 23)"
        print(f"  {name:14s}: 3 disjoint J sets verified (rk U_J=1, rk W_{{J^c}}=8); eta=(1,2,4)^T ranks=({rk_D}, {rk_Z}) => (d,e,z)=(3,3,0)")


if __name__ == "__main__":
    verify_strassen()
    verify_laderman_conductors()
    print("ALL EXACT WORKED EXAMPLES PASSED.")
