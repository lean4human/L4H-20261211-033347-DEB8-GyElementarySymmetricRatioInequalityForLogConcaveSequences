import Mathlib

def wishpool_target_prop : Prop :=
  ∀ x : ℕ → ℝ,
    (∀ k : ℕ, 1 ≤ k → 0 < x k) →
    (∀ k : ℕ, 1 ≤ k → x k * x (k + 2) ≤ x (k + 1) ^ 2) →
    ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
      let e (degree prefixLength : ℕ) : ℝ :=
        Finset.sum ((Finset.range prefixLength).powersetCard degree) fun indices =>
          Finset.prod indices fun i => x (i + 1)
      e (n - p) n * e (p - j) p /
          (e (n - p) (n - 1) * e (p - j) (p - 1)) ≥
        e (n - j) n / e (n - j) (n - 1)
