module

@[expose] public section

/-!
# Challenge Statement: Covering Array `CA(47; 2, 39, 5)`

Self-contained trusted surface (Lean core only, no custom imports).
States the existence of a strength-2 covering array of 47 rows, 39 columns, and alphabet size 5,
establishing the upper bound `CAN(2, 39, 5) ≤ 47`.
-/

namespace CoveringArray

/-- A strength-2 covering array `CA(N; 2, k, v)`: an `N × k` array over `Fin v`
    such that for every pair of distinct columns `c₁ ≠ c₂` and every ordered pair
    of symbols `(a, b) ∈ Fin v × Fin v`, some row `r : Fin N` attains `(a, b)` at `(c₁, c₂)`. -/
def IsCoveringArray2 (N k v : Nat) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → ∀ a b : Fin v, ∃ r : Fin N, A r c₁ = a ∧ A r c₂ = b

/-- Existence of a covering array `CA(47; 2, 39, 5)`, establishing `CAN(2, 39, 5) ≤ 47`. -/
theorem exists_ca_47_2_39_5 :
    ∃ A : Fin 47 → Fin 39 → Fin 5, IsCoveringArray2 47 39 5 A := by
  sorry

end CoveringArray
