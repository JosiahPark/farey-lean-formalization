import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Farey

/-- J n represents J_K(X_n). B n represents the nonnegative allowance. -/
theorem one_sided_iff (J B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) :
    (∀ n ≥ 1, -B n ≤ J n) ↔ (∀ n ≥ 1, max 0 (-J n) ≤ B n) := by
  constructor
  · intro h n hn
    exact max_le (hB n) (by linarith [h n hn])
  · intro h n hn
    have ht : -J n ≤ B n := le_trans (le_max_right _ _) (h n hn)
    linarith

/-- Absorb an arbitrary finite prefix into the constant of Corollary 4.3.
Apply separately to each fixed ε with W n = X_n ^ ε. -/
theorem absorb_prefix (J W : ℕ → ℝ) (hw : ∀ n, 0 < W n)
    (N : ℕ) (C : ℝ) (tail : ∀ n ≥ N, -(C * W n) ≤ J n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≥ 1, -(D * W n) ≤ J n := by
  induction N generalizing C with
  | zero =>
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro n _
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (le_max_left C 0) (hw n).le)) (tail n (Nat.zero_le n))
  | succ N ih =>
    let D := max C (-J N / W N)
    apply ih D
    intro n hn
    by_cases he : n = N
    · subst n
      have h : -J N ≤ D * W N := (div_le_iff₀ (hw N)).mp (le_max_right _ _)
      linarith
    · exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
        (le_max_left C _) (hw n).le)) (tail n (by omega))

end Farey
