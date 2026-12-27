"""Standalone, zero-hardcode checker for the finite interfaces of the D0-first proof.

Reproduces the exact checks of the archived joins.py without relying on the
original monorepo path layout (evidence/C001/W74_fresh_review_20261226/...):
  1. Strict acyclicity and full reachability of the 18-node graph declared below.
  2. Independence of D0 from {T, P3, S, A, W}.
  3. All 6 * 9^3 = 4,374 Brent trace-unit identities preserved across S_3 orientations.
  4. Census reduction 12 -> 8 (removing growth-one triples 340, 450, 231, 341).
  5. Exhaustive partition of all 8^6 = 262,144 six-orientation profiles into 262,143 + 1.
"""
from __future__ import annotations

import argparse
import json
from collections import Counter
from graphlib import TopologicalSorter
from itertools import product
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    edges = {
        "BA": [],
        "short": ["BA"],
        "plane8": ["short"],
        "common8": ["plane8"],
        "vis6": ["common8"],
        "vis7": ["vis6"],
        "vis8": ["vis7", "vis6"],
        "cap7": ["vis8", "vis7", "vis6", "common8"],
        "D0": ["cap7"],
        "C": ["short", "cap7"],
        "G": ["cap7"],
        "A": ["cap7", "G"],
        "P1": ["cap7", "G"],
        "P3": ["P1", "D0"],
        "W": ["C", "G", "cap7"],
        "S": ["G", "D0", "cap7", "A", "W", "P1"],
        "T": ["P3", "P1"],
        "R": ["A", "P1", "W", "G", "S", "D0", "T"],
    }
    order = list(TopologicalSorter(edges).static_order())
    assert set(order) == set(edges) and order[0] == "BA"

    def ancestors(x: str) -> set[str]:
        return set(edges[x]).union(*(ancestors(i) for i in edges[x]))

    assert ancestors("R") == set(order) - {"R"}
    assert not ({"T", "P3", "S", "A", "W"} & ancestors("D0"))

    def unit(u: tuple[int, int], v: tuple[int, int], w: tuple[int, int]) -> int:
        return int(u[0] == w[1] and u[1] == v[0] and v[1] == w[0])

    def orient(t: tuple[tuple[int, int], ...]):
        for _ in range(3):
            yield t
            t = t[1:] + t[:1]
        a, b, c = t
        t = (b[::-1], a[::-1], c[::-1])
        for _ in range(3):
            yield t
            t = t[1:] + t[:1]

    inds = list(product(range(3), repeat=2))
    checks = 0
    for triple in product(inds, repeat=3):
        for new in orient(triple):
            assert unit(*triple) == unit(*new)
            checks += 1
    assert checks == 4374

    twelve = [
        100 * d + 10 * e + z
        for d, e, z in product(range(10), range(10), range(7))
        if d + z >= 3 and d <= e <= 5 and z <= 1 and not (e == 5 and z)
    ]
    assert len(twelve) == 12 and set(twelve) == {
        330, 340, 440, 350, 450, 550, 221, 231, 331, 241, 341, 441
    }
    eight = [n for n in twelve if (n // 10) % 10 != (n // 100) + 1]
    assert set(eight) == {330, 440, 350, 550, 221, 331, 241, 441}

    names = [
        ("U", "V", "W"), ("V", "W", "U"), ("W", "U", "V"),
        ("V", "U", "W"), ("U", "W", "V"), ("W", "V", "U"),
    ]
    assert {(w, u) for u, v, w in names} == {(x, y) for x in "UVW" for y in "UVW" if x != y}

    def witness(n: int) -> str:
        d, e, _ = n // 100, (n // 10) % 10, n % 10
        if d == e and d >= 2:
            return "two"
        if n == 350:
            return "two"
        if n == 241:
            return "anchor"
        raise ValueError(n)

    witnesses = {i: witness(i) for i in eight}
    totals: Counter[str] = Counter()
    for six in product(eight, repeat=6):
        if six.count(241) == 6:
            assert all(witnesses[n] == "anchor" for n in six)
            totals["P3+T"] += 1
        else:
            assert any(witnesses[n] == "two" for n in six)
            totals["S"] += 1
    assert totals == {"S": 262143, "P3+T": 1}

    obj = {
        "kind": "Finite-interface checks only (DAG, S3 identities, 12->8, 8^6 split). Analytical lemmas separate.",
        "nodes": len(order),
        "order": order,
        "six_trace_unit_identities": checks,
        "twelve": twelve,
        "eight": eight,
        "six_direction_profiles": dict(totals),
        "transfer": witnesses,
    }
    body = json.dumps(obj, indent=2, ensure_ascii=False)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(body + "\n", encoding="utf-8", newline="\n")
    print(f"JOINS_CHECK=PASS nodes={len(order)} identities={checks} profiles={dict(totals)}")


if __name__ == "__main__":
    main()
