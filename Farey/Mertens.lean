import Farey.Quadratic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Logarithmic smoothing of the Mertens function (item C19)

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. The proof of Theorem 3.1 cites the
Vinogradov–Korobov bound M(t) ≪ t exp(−c (log t)^(3/5) (log log t)^(−1/5)) for the Mertens
function M(t) = ∑_{n ≤ t} μ(n). In this repository that bound is item C18, split into

* C19 (this file): logarithmic smoothing, an elementary inequality;
* C20: the absolutely convergent Perron formula for the smoothed function M₁;
* C21: the contour shift into a zero-free region, taken as an explicit hypothesis;
* C22: the Vinogradov–Korobov zero-free region with the bound for 1/ζ there.

## Proved here

For real x let M₁(x) = ∑_{1 ≤ n ≤ x} μ(n) log(x/n) (`mertensLog`), and write M(x) for
`mertens ⌊x⌋₊`.

* `mertensLog_sub_eq`: for 0 < x ≤ y,
  M₁(y) − M₁(x) = M(x) log(y/x) + ∑_{x < n ≤ y} μ(n) log(y/n).
* `abs_mertensLog_window_le`: for 0 < x ≤ y the window sum ∑_{x < n ≤ y} μ(n) log(y/n) has
  absolute value at most log(y/x) (y − x + 1).
* `abs_mertens_le_mertensLog`: for x > 0 and h > 0,
  |M(x)| ≤ (|M₁(x e^h)| + |M₁(x)|)/h + x (e^h − 1) + 1.

The last inequality turns a bound for M₁ into a bound for M: with h small it costs only the
factor 1/h on the M₁ side and the term x(e^h − 1) ≈ x h on the other.

## Not proved here

Nothing about ζ is used in this file. The Perron formula for M₁ (C20), the contour shift and
the deduction of `VinogradovKorobovMertens` from a zero-free region (C21), the zero-free region
itself (C22) and the Vinogradov–Korobov bound for M (C18) remain open.
-/

namespace Farey
noncomputable section
open Finset ArithmeticFunction

/-- C19. The logarithmic mean M₁(x) = ∑_{1 ≤ n ≤ x} μ(n) log(x/n) of the Möbius function. -/
def mertensLog (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (x / n)

private lemma Icc_one_eq_Ioc_zero (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

/-- C19. For 0 < x ≤ y,
M₁(y) − M₁(x) = M(x) log(y/x) + ∑_{x < n ≤ y} μ(n) log(y/n). -/
theorem mertensLog_sub_eq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    mertensLog y - mertensLog x = (mertens ⌊x⌋₊ : ℝ) * Real.log (y / x) +
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (y / n) := by
  have hy : 0 < y := hx.trans_le hxy
  have hab : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have hfirst : ∑ n ∈ Ioc 0 ⌊x⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (y / n) =
      (mertens ⌊x⌋₊ : ℝ) * Real.log (y / x) + mertensLog x := by
    rw [mertensLog, mertens, Int.cast_sum, Finset.sum_mul, Icc_one_eq_Ioc_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by
      have h1 : 0 < n := (mem_Ioc.mp hn).1
      exact_mod_cast h1
    rw [Real.log_div hy.ne' hn0.ne', Real.log_div hy.ne' hx.ne', Real.log_div hx.ne' hn0.ne']
    ring
  have hy_eq : mertensLog y =
      ∑ n ∈ Icc 1 ⌊y⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (y / n) := rfl
  rw [hy_eq, Icc_one_eq_Ioc_zero, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hab, hfirst]
  ring

/-- C19. For 0 < x ≤ y the window sum satisfies
|∑_{x < n ≤ y} μ(n) log(y/n)| ≤ log(y/x) (y − x + 1). -/
theorem abs_mertensLog_window_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    |∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (y / n)| ≤
      Real.log (y / x) * (y - x + 1) := by
  have hy : 0 < y := hx.trans_le hxy
  have hab : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have hterm : ∀ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊,
      |((moebius n : ℤ) : ℝ) * Real.log (y / n)| ≤ Real.log (y / x) := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    have hxn : x < n := Nat.lt_of_floor_lt h1
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy.le).mp h2
    have hn0 : (0 : ℝ) < n := hx.trans hxn
    have hlog0 : 0 ≤ Real.log (y / n) := Real.log_nonneg ((one_le_div hn0).mpr hny)
    have hlog : Real.log (y / n) ≤ Real.log (y / x) :=
      Real.log_le_log (div_pos hy hn0) (div_le_div_of_nonneg_left hy.le hx hxn.le)
    have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [abs_mul, abs_of_nonneg hlog0]
    calc |((moebius n : ℤ) : ℝ)| * Real.log (y / n) ≤ 1 * Real.log (y / x) :=
          mul_le_mul hmu hlog hlog0 zero_le_one
      _ = Real.log (y / x) := one_mul _
  have hcard : ((Ioc ⌊x⌋₊ ⌊y⌋₊).card : ℝ) ≤ y - x + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hab]
    have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy.le
    have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    linarith
  have hlogxy : 0 ≤ Real.log (y / x) := Real.log_nonneg ((one_le_div hx).mpr hxy)
  calc |∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (y / n)|
      ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, |((moebius n : ℤ) : ℝ) * Real.log (y / n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, Real.log (y / x) := Finset.sum_le_sum hterm
    _ = ((Ioc ⌊x⌋₊ ⌊y⌋₊).card : ℝ) * Real.log (y / x) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (y - x + 1) * Real.log (y / x) := mul_le_mul_of_nonneg_right hcard hlogxy
    _ = Real.log (y / x) * (y - x + 1) := mul_comm _ _

/-- C19. Logarithmic smoothing: for x > 0 and h > 0,
|M(x)| ≤ (|M₁(x e^h)| + |M₁(x)|)/h + x (e^h − 1) + 1. -/
theorem abs_mertens_le_mertensLog {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    |(mertens ⌊x⌋₊ : ℝ)| ≤
      (|mertensLog (x * Real.exp h)| + |mertensLog x|) / h + x * (Real.exp h - 1) + 1 := by
  obtain ⟨y, hy_def⟩ : ∃ y, y = x * Real.exp h := ⟨_, rfl⟩
  rw [← hy_def]
  have hxy : x ≤ y := by
    rw [hy_def]
    exact le_mul_of_one_le_right hx.le (Real.one_le_exp hh.le)
  have hlog : Real.log (y / x) = h := by
    rw [hy_def, mul_div_cancel_left₀ _ hx.ne', Real.log_exp]
  have heq := mertensLog_sub_eq hx hxy
  have hwin := abs_mertensLog_window_le hx hxy
  rw [hlog] at heq hwin
  have e : (mertens ⌊x⌋₊ : ℝ) * h = mertensLog y - mertensLog x -
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (y / n) := by
    rw [heq]
    ring
  have e1 : |(mertens ⌊x⌋₊ : ℝ)| * h = |mertensLog y - mertensLog x -
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (y / n)| := by
    rw [← e, abs_mul, abs_of_pos hh]
  have habs : |(mertens ⌊x⌋₊ : ℝ)| * h ≤
      |mertensLog y| + |mertensLog x| + h * (y - x + 1) := by
    rw [e1]
    have h1 := abs_sub (mertensLog y - mertensLog x)
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ((moebius n : ℤ) : ℝ) * Real.log (y / n))
    have h2 := abs_sub (mertensLog y) (mertensLog x)
    linarith
  calc |(mertens ⌊x⌋₊ : ℝ)| = |(mertens ⌊x⌋₊ : ℝ)| * h / h :=
        (mul_div_cancel_right₀ _ hh.ne').symm
    _ ≤ (|mertensLog y| + |mertensLog x| + h * (y - x + 1)) / h :=
        div_le_div_of_nonneg_right habs hh.le
    _ = (|mertensLog y| + |mertensLog x|) / h + x * (Real.exp h - 1) + 1 := by
        rw [add_div, mul_div_cancel_left₀ _ hh.ne', hy_def]
        ring

end
end Farey
