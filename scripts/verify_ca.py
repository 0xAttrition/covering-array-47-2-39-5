#!/usr/bin/env python3
"""Zero-dependency brute-force verifier for CA(47; 2, 39, 5)."""
import hashlib
import itertools
import pathlib
import sys


def verify(path: pathlib.Path, expected_N: int = 47, expected_k: int = 39, expected_v: int = 5) -> None:
    raw = path.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    lines = [ln.strip() for ln in raw.decode("utf-8").splitlines() if ln.strip() and not ln.strip().startswith("#")]
    assert len(lines) == expected_N, f"Expected {expected_N} rows, got {len(lines)}"
    grid = []
    for r, ln in enumerate(lines):
        row = [int(x) for x in ln.split()]
        assert len(row) == expected_k, f"Row {r}: expected {expected_k} cols, got {len(row)}"
        for c, val in enumerate(row):
            assert 0 <= val < expected_v, f"Cell ({r}, {c}) = {val} out of range 0..{expected_v - 1}"
        grid.append(row)

    total_pairs = 0
    total_interactions = 0
    for c1, c2 in itertools.combinations(range(expected_k), 2):
        total_pairs += 1
        seen = {(grid[r][c1], grid[r][c2]) for r in range(expected_N)}
        assert len(seen) == expected_v * expected_v, (
            f"Columns ({c1}, {c2}) missing {expected_v * expected_v - len(seen)} pairs"
        )
        total_interactions += len(seen)

    print(f"OK: {path.name} is a valid CA({expected_N}; 2, {expected_k}, {expected_v})")
    print(f"  Column pairs checked: {total_pairs}")
    print(f"  Total interactions covered: {total_interactions} / {total_pairs * expected_v * expected_v}")
    print(f"  SHA-256: {sha256}")


if __name__ == "__main__":
    p = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent.parent / "CA_47_2_39_5.txt"
    verify(p)
