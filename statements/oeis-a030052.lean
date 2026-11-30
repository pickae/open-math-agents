import Mathlib

/-!
# A030052: Smallest number whose n-th power is a sum of distinct smaller positive n-th powers.

Source: https://oeis.org/A030052
Credit: @pickae

The entry's formula section reads (M. F. Hasler, May 25 2020):
`a(n) >= A332101(n) = A078607(n)+2 (conjectured)`.

Here `A332101(n)` is the least `m` with `m^n ≤ ∑_{k<m} k^n`; the bound `a(n) ≥ A332101(n)` is
immediate (A332101 calls it obviously a lower bound), so the conjectural content is
`a(n) ≥ A078607(n) + 2`, where `A078607(n)` is the least positive integer `x` with
`2 * x^n > (x+1)^n` (the definition in the name of A078607). This is what we state.

Conventions and reading:
* `a(n)` is the least `s` such that `s^n = ∑_{x ∈ S} x^n` for some set `S` of distinct positive
  integers smaller than `s`. A lower bound on a least element is stated equivalently as a lower
  bound on every such `s` (with `0 < s`, which excludes the degenerate `0^n = ` empty sum).
  This form does not depend on existence of solutions (which holds by Sprague, cf. the entry).
* Range `n ≥ 2`: the inequality fails at `n = 1` (`a(1) = 3`, while `A078607(1) = 2`, so
  `A078607(1) + 2 = 4`); A332101 likewise states `A332101(n) = A078607(n)+2` only for `n > 1`.
  Checks: `n = 2, 3, 4, 5` give `a(n) = 5, 6, 15, 12` against `A078607(n) + 2 = 5, 6, 8, 9`.
-/

namespace OMA.S_oeis_a030052

/-- OEIS A078607: least positive integer `x` such that `2 * x^n > (x+1)^n`. -/
noncomputable def a078607 (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ (x + 1) ^ n < 2 * x ^ n}

/-- `s^n` is a sum of distinct smaller positive `n`-th powers. -/
def IsSumOfDistinctSmallerPowers (n s : ℕ) : Prop :=
  0 < s ∧ ∃ S : Finset ℕ, S ⊆ Finset.Ico 1 s ∧ s ^ n = ∑ x ∈ S, x ^ n

/-- Hasler's conjecture: for `n ≥ 2`, `A030052(n) ≥ A078607(n) + 2`, i.e. every `s` whose
`n`-th power is a sum of distinct smaller positive `n`-th powers satisfies `s ≥ A078607(n) + 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ s : ℕ, IsSumOfDistinctSmallerPowers n s →
    a078607 n + 2 ≤ s := by
  sorry

end OMA.S_oeis_a030052
