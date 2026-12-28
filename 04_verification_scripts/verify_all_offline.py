#!/usr/bin/env python3
"""One-command offline verification suite for the clean MMRank22 submission package.

Checks:
  1. Unimodular Z-Koszul 26x26 minors (minors.py -> det M1 = -1, det M2 = +1).
  2. Finite interfaces (verify_joins.py -> 18-node DAG, 4,374 S3 identities, 12->8, 8^6 split).
  3. Exact Q worked examples (verify_examples.py -> Strassen 64/64 + (3,3,1);
     Laderman 729 Brent eqs, 18 disjoint supports, eta=(1,2,4)^T ranks (20,23) => (3,3,0)).
  4. Archived D0 enumeration tables (35.csv = 35 rows; 17.csv = 17 rows; row counts & integrity).
  5. Hygiene & SHA-256 manifest verification (0 local machine paths, 0 internal doc leaks,
     100% SHA256SUMS.txt match).
"""
from __future__ import annotations

import csv
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "04_verification_scripts"


def run_step(label: str, script: Path) -> None:
    print(f"\n=== [{label}] {script.relative_to(ROOT)} ===")
    res = subprocess.run(
        [sys.executable, "-B", str(script)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.stdout:
        print(res.stdout.strip())
    if res.stderr:
        print(res.stderr.strip(), file=sys.stderr)
    if res.returncode != 0:
        raise RuntimeError(f"{label} failed with exit code {res.returncode}")


def check_csv_tables() -> None:
    print("\n=== [4/5] Archived D0 CSV Tables (Row Counts & Integrity) ===")
    with (SCRIPTS / "35.csv").open(encoding="utf-8-sig", newline="") as f:
        rows35 = list(csv.DictReader(f))
    with (SCRIPTS / "17.csv").open(encoding="utf-8-sig", newline="") as f:
        rows17 = list(csv.DictReader(f))
    assert len(rows35) == 35, f"Expected 35 rows in 35.csv, got {len(rows35)}"
    assert len(rows17) == 17, f"Expected 17 rows in 17.csv, got {len(rows17)}"
    print(f"CSV_CHECK=PASS 35.csv={len(rows35)} rows, 17.csv={len(rows17)} rows (math justifications in Appendix B)")


def check_hygiene_and_sha256() -> None:
    print("\n=== [5/5] Path Hygiene & SHA256SUMS.txt ===")
    # Ignore Git metadata and generated caches for local checkouts.
    def source_files():
        for path in sorted(ROOT.rglob("*")):
            rel = path.relative_to(ROOT)
            if {".git", ".lake", "__pycache__", ".venv", "venv"}.intersection(rel.parts):
                continue
            if path.is_file():
                yield path

    # 1. Check no personal machine paths, retracted links, or internal research doc IDs leak
    forbidden = [
        r"C:\Users",
        r"c:\Users",
        "Kisketch/mmrank22",
        "c8bd5ccbcf9a",
        "drive.google.com",
        "docs.google.com",
    ]
    text_exts = {
        ".md", ".txt", ".cff", ".tex", ".bib", ".py", ".json", ".csv",
        ".lean", ".toml", ".log", ".lock", ".gitignore", ".gitattributes",
    }
    leaks: list[tuple[str, str]] = []
    for path in source_files():
        if path == Path(__file__).resolve():
            continue
        if path.suffix.lower() in text_exts or path.name in {"LICENSE", "NOTICE"}:
            data = path.read_text(encoding="utf-8", errors="ignore")
            data = data.replace("https://github.com/Kisketch/mmrank22-all-fields", "")
            # Allow the exact visible LaTeX label for the current release only.
            data = data.replace(r"\nolinkurl{github.com/Kisketch/mmrank22-all-fields}", "")
            for tok in forbidden:
                if tok in data:
                    leaks.append((str(path.relative_to(ROOT)), tok))
    assert not leaks, f"Hygiene leaks found: {leaks}"

    # 2. Check SHA256SUMS.txt covers 100% of files cleanly
    manifest = ROOT / "SHA256SUMS.txt"
    assert manifest.exists(), "Missing SHA256SUMS.txt"
    recorded: dict[str, str] = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split("  ", 1)
        recorded[rel] = digest

    actual_files = {
        p.relative_to(ROOT).as_posix(): p
        for p in source_files()
        if p != manifest
    }
    missing = set(recorded) - set(actual_files)
    extra = set(actual_files) - set(recorded)
    assert not missing, f"Files in SHA256SUMS.txt missing on disk: {sorted(missing)}"
    assert not extra, f"Files on disk missing from SHA256SUMS.txt: {sorted(extra)}"

    for rel, path in sorted(actual_files.items()):
        h = hashlib.sha256(path.read_bytes()).hexdigest()
        assert h == recorded[rel], f"SHA-256 mismatch on {rel}: expected {recorded[rel]}, got {h}"
    print(f"HYGIENE_AND_SHA256=PASS ({len(actual_files)} files verified, 0 leaks, 0 mismatches)")


def main() -> None:
    if not __debug__:
        raise RuntimeError("Please run these checks without Python optimization (-O).")
    run_step("1/5 Unimodular Z-Koszul 26x26 Minors", SCRIPTS / "minors.py")
    run_step("2/5 Finite Interfaces (DAG, S3, 12->8, 8^6)", SCRIPTS / "verify_joins.py")
    run_step("3/5 Exact Q Worked Examples (Strassen & Laderman)", SCRIPTS / "verify_examples.py")
    check_csv_tables()
    check_hygiene_and_sha256()
    print("\nALL OFFLINE VERIFICATION CHECKS PASSED (5/5).")


if __name__ == "__main__":
    main()
