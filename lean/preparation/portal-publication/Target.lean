import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

def weightedTriangleRows (f : ℕ → ℤ) (T : ℕ → ℕ → ℤ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → T n n = 1) ∧
  ∀ n k : ℕ, 1 ≤ k → k < n →
    T n k = ∑ j ∈ Finset.Icc 2 (n - k + 1),
      f j * Ring.choose (-(k : ℤ)) j * T n (k + j - 1)

def wishpool_target_prop : Prop :=
  ∀ (f : ℕ → ℤ) (T : ℕ → ℕ → ℤ), weightedTriangleRows f T →
    ∀ n k : ℕ, 1 ≤ k → k < n →
      T n k = ∑ j ∈ Finset.Icc 2 (n - k + 1),
        f j * (Nat.choose n j : ℤ) * T (n - j + 1) k * (-1 : ℤ) ^ j
