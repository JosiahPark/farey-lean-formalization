import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Farey

/-- Positive nodes indexed from 1 through m, including the right endpoint. -/
noncomputable def energy (m : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (a k - (k : ℝ) / (m : ℝ)) ^ 2

theorem energy_nonneg (m : ℕ) (a : ℕ → ℝ) : 0 ≤ energy m a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Rank prediction identity from the introduction, for arbitrary nodes. -/
theorem rank_error (m : ℕ) (hm : 0 < m) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 m, ((m : ℝ) * a k - (k : ℝ)) ^ 2) / (m : ℝ)
      = (m : ℝ) * energy m a := by
  have h : (m : ℝ) ≠ 0 := by positivity
  unfold energy
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  field_simp
  <;> ring

/-- Algebraic step of the transport formula (1.1), after cell integration. -/
theorem cell_error (x k m : ℝ) (hm : m ≠ 0) :
    ((x - (k - 1) / m)^3 - (x - k / m)^3) / 3 =
      (x - k / m)^2 / m + (x - k / m) / m^2 + 1 / (3*m^3) := by
  field_simp
  <;> ring

/-- The reflection cancellation needed when summing the cells. -/
theorem reflection_sum (m : ℕ) (a : ℕ → ℝ)
    (hs : ∑ k ∈ Finset.Icc 1 m, a k = ((m : ℝ) + 1) / 2)
    (hg : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (m : ℝ) = ((m : ℝ) + 1) / 2) :
    ∑ k ∈ Finset.Icc 1 m, (a k - (k : ℝ) / (m : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, hs, hg, sub_self]

end Farey
