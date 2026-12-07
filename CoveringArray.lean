module

public import CoveringArray.Data

@[expose] public section

/-!
# Proof of Existence of `CA(47; 2, 39, 5)`

Self-contained pure Lean 4.36.0 proof (zero Mathlib, zero `sorry`, zero `native_decide`)
establishing `CAN(2, 39, 5) ≤ 47` by verifying all `C(39, 2) = 741` column pairs and
all `5^2 = 25` ordered symbol pairs via kernel-checked 25-bit bitmask accumulation.
-/

namespace CoveringArray

/-- A strength-2 covering array `CA(N; 2, k, v)`: an `N × k` array over `Fin v`
    such that for every pair of distinct columns `c₁ ≠ c₂` and every ordered pair
    of symbols `(a, b) ∈ Fin v × Fin v`, some row `r : Fin N` attains `(a, b)` at `(c₁, c₂)`. -/
def IsCoveringArray2 (N k v : Nat) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → ∀ a b : Fin v, ∃ r : Fin N, A r c₁ = a ∧ A r c₂ = b

/-- 25-bit mask of all `5^2 = 25` symbol pairs (`2^25 - 1 = 33554431`). -/
def fullMask25 : Nat := 33554431

/-- Accumulate a 25-bit coverage mask over rows `0 .. n - 1` for column pair `(c₁, c₂)`. -/
def pairMaskLoop (c₁ c₂ : Fin 39) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
    if h : r < 47 then
      let idx := 5 * (ca47 ⟨r, h⟩ c₁).val + (ca47 ⟨r, h⟩ c₂).val
      pairMaskLoop c₁ c₂ r (acc ||| (1 <<< idx))
    else
      acc

/-- Full 25-bit coverage mask over all 47 rows for column pair `(c₁, c₂)`. -/
def pairMask (c₁ c₂ : Fin 39) : Nat :=
  pairMaskLoop c₁ c₂ 47 0

/-- Check that every column `c₂ > c₁` with `c₂ < n` has full 25-bit coverage with `c₁`. -/
def checkColLoop (c₁ : Fin 39) : Nat → Bool
  | 0 => true
  | c₂ + 1 =>
    if h : c₂ < 39 then
      (if c₁.val < c₂ then pairMask c₁ ⟨c₂, h⟩ == fullMask25 else true) && checkColLoop c₁ c₂
    else
      true

/-- Check all pairs `(c₁, c₂)` with `0 ≤ c₁ < c₂ < 39` and `c₁ < n`. -/
def checkAllLoop : Nat → Bool
  | 0 => true
  | c₁ + 1 =>
    if h : c₁ < 39 then
      checkColLoop ⟨c₁, h⟩ 39 && checkAllLoop c₁
    else
      true

private theorem testBit_one_shiftLeft_eq_true (idx k : Nat)
    (h : (1 <<< idx).testBit k = true) : k = idx := by
  rw [Nat.testBit_shiftLeft] at h
  cases hge : decide (idx ≤ k) with
  | false =>
    rw [hge] at h
    contradiction
  | true =>
    rw [hge] at h
    have hle : idx ≤ k := of_decide_eq_true hge
    have hsub : Nat.testBit 1 (k - idx) = true := h
    have hzero : k - idx = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hsub
    omega

private theorem testBit_pairMaskLoop (c₁ c₂ : Fin 39) (n acc k : Nat) :
    (pairMaskLoop c₁ c₂ n acc).testBit k = true →
    acc.testBit k = true ∨
      ∃ r : Fin 47, r.val < n ∧ k = 5 * (ca47 r c₁).val + (ca47 r c₂).val := by
  induction n generalizing acc with
  | zero =>
    intro h
    exact Or.inl h
  | succ r ih =>
    intro h
    unfold pairMaskLoop at h
    split at h
    · rename_i hr
      dsimp only at h
      have hrec := ih _ h
      rcases hrec with hacc | ⟨r', hr', hk⟩
      · rw [Nat.testBit_or] at hacc
        rcases Bool.or_eq_true_iff.mp hacc with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨⟨r, hr⟩, Nat.lt_succ_self r, testBit_one_shiftLeft_eq_true _ _ h2⟩
      · exact Or.inr ⟨r', Nat.lt_succ_of_lt hr', hk⟩
    · exact Or.inl h

private theorem testBit_fullMask25 (k : Nat) (hk : k < 25) : fullMask25.testBit k = true := by
  have : ∀ j : Fin 25, fullMask25.testBit j.val = true := by decide
  exact this ⟨k, hk⟩

private theorem pairMask_sound (c₁ c₂ : Fin 39) (hmask : pairMask c₁ c₂ = fullMask25)
    (a b : Fin 5) : ∃ r : Fin 47, ca47 r c₁ = a ∧ ca47 r c₂ = b := by
  have hk : 5 * a.val + b.val < 25 := by omega
  have hbit : (pairMask c₁ c₂).testBit (5 * a.val + b.val) = true := by
    rw [hmask]
    exact testBit_fullMask25 (5 * a.val + b.val) hk
  have hres := testBit_pairMaskLoop c₁ c₂ 47 0 (5 * a.val + b.val) hbit
  rcases hres with h0 | ⟨r, _, heq⟩
  · simp [Nat.zero_testBit] at h0
  · refine ⟨r, ?_, ?_⟩
    · apply Fin.ext
      have := (ca47 r c₁).isLt; have := (ca47 r c₂).isLt; have := a.isLt; have := b.isLt
      omega
    · apply Fin.ext
      have := (ca47 r c₁).isLt; have := (ca47 r c₂).isLt; have := a.isLt; have := b.isLt
      omega

private theorem checkColLoop_sound (c₁ : Fin 39) (n : Nat) (hn : n ≤ 39)
    (hchk : checkColLoop c₁ n = true) (c₂ : Fin 39) (hc₂ : c₂.val < n) (hlt : c₁.val < c₂.val) :
    pairMask c₁ c₂ = fullMask25 := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold checkColLoop at hchk
    split at hchk
    · rename_i hm
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hcurr, hrest⟩
      by_cases heq : c₂.val = m
      · have hc2eq : c₂ = ⟨m, hm⟩ := Fin.ext heq
        rw [hc2eq]
        have hltm : c₁.val < m := by omega
        split at hcurr
        · exact beq_iff_eq.mp hcurr
        · omega
      · exact ih (by omega) hrest (by omega)
    · omega

private theorem checkAllLoop_sound (n : Nat) (hn : n ≤ 39)
    (hchk : checkAllLoop n = true) (c₁ : Fin 39) (hc₁ : c₁.val < n) :
    checkColLoop c₁ 39 = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold checkAllLoop at hchk
    split at hchk
    · rename_i hm
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hcurr, hrest⟩
      by_cases heq : c₁.val = m
      · have hc1eq : c₁ = ⟨m, hm⟩ := Fin.ext heq
        rw [hc1eq]
        exact hcurr
      · exact ih (by omega) hrest (by omega)
    · omega

private theorem checkAll_true : checkAllLoop 39 = true := by decide

/-- Existence of a covering array `CA(47; 2, 39, 5)`, establishing `CAN(2, 39, 5) ≤ 47`. -/
theorem exists_ca_47_2_39_5 :
    ∃ A : Fin 47 → Fin 39 → Fin 5, IsCoveringArray2 47 39 5 A := by
  refine ⟨ca47, ?_⟩
  intro c₁ c₂ hne a b
  have hval_ne : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hcol := checkAllLoop_sound 39 (Nat.le_refl 39) checkAll_true c₁ c₁.isLt
    have hmask := checkColLoop_sound c₁ 39 (Nat.le_refl 39) hcol c₂ c₂.isLt hlt
    exact pairMask_sound c₁ c₂ hmask a b
  · have hcol := checkAllLoop_sound 39 (Nat.le_refl 39) checkAll_true c₂ c₂.isLt
    have hmask := checkColLoop_sound c₂ 39 (Nat.le_refl 39) hcol c₁ c₁.isLt hgt
    rcases pairMask_sound c₂ c₁ hmask b a with ⟨r, hr2, hr1⟩
    exact ⟨r, hr1, hr2⟩

end CoveringArray
