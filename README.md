# Covering Array `CA(47; 2, 39, 5)` (`CAN(2, 39, 5) <= 47`)

Self-contained pure Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, zero `native_decide`) proving the existence of a strength-2 covering array `CA(47; 2, 39, 5)`.

To our knowledge, this improves the best previously known upper bound on the covering array number `CAN(2, 39, 5)` from at most 48 (recorded in the Colbourn / `chrispbsmolen/ca-tools` covering array tables as of December 2026) to at most 47. This repository establishes the upper bound `CAN(2, 39, 5) <= 47` and does not prove minimality.

## Main Theorem

In [Challenge.lean](Challenge.lean) and [CoveringArray.lean](CoveringArray.lean):

```lean
def IsCoveringArray2 (N k v : Nat) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → ∀ a b : Fin v, ∃ r : Fin N, A r c₁ = a ∧ A r c₂ = b

theorem exists_ca_47_2_39_5 :
    ∃ A : Fin 47 → Fin 39 → Fin 5, IsCoveringArray2 47 39 5 A
```

## Array & Verification

- Explicit witness array: [CA_47_2_39_5.txt](CA_47_2_39_5.txt) (47 rows, 39 columns, symbols `0..4`, SHA-256 `f4c49b81deb0c0850730f658ccc396dfc8cdaaf2fa7152d02be660650adc05e6`).
- Construction: built from Oleksii Kukuiev's [`CA(47; 2, 38, 5)`](https://github.com/chrispbsmolen/ca-tools/blob/main/submissions/kukuiev-2026-11-wave3/CA_47_2_38_5.txt) (November 2026), which was itself extended from Christopher Smolen's `CA(46; 2, 36, 5)`. A tabu search added one column and changed some cells. 1,560 of the 1,786 cells in the first 38 columns are the same as in Kukuiev's array.
- Standalone Python brute-force check (all 741 column pairs and 18,525 ordered symbol pairs):
  ```bash
  python3 scripts/verify_ca.py
  ```
- Lean 4.36.0 kernel build and axiom check (`[propext, Quot.sound]` only):
  ```bash
  lake build
  ```
- Palomar 3-kernel Linux comparator (`Lean`, `nanoda_bin`, `con-ron`):
  ```bash
  bash scripts/verify-comparator.sh
  ```

## Repository Layout

- `Challenge.lean`: self-contained theorem statement (`sorry`-only placeholder for comparator).
- `CoveringArray/Data.lean`: explicit `47 x 39` witness array packed in 3-bit chunks per row.
- `CoveringArray.lean`: zero-`sorry`, zero-`native_decide` kernel proof via 25-bit bitmask accumulation.
- `Solution.lean`: comparator entry point re-exporting `CoveringArray.exists_ca_47_2_39_5`.
- `CA_47_2_39_5.txt`: plain-text witness matrix.
- `scripts/verify_ca.py`: zero-dependency Python brute-force verifier.
- `scripts/verify-comparator.sh`: Palomar 3-kernel comparator runner.
- `formalization.yaml`: metadata validated against `formalization.yaml` v0.4 schema.
