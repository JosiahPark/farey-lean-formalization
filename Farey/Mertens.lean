import Farey.Quadratic
import Farey.Gaussian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The smoothed Mertens function M₁: smoothing, Perron inversion and finite bounds

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. The proof of Theorem 3.1 cites the
Vinogradov–Korobov bound M(t) ≪ t exp(−c (log t)^(3/5) (log log t)^(−1/5)) for the Mertens
function M(t) = ∑_{n ≤ t} μ(n). In this repository that bound is item C18, split into

* C19 (this file): logarithmic smoothing, an elementary inequality;
* C20 (this file): the absolutely convergent Perron formula for the smoothed function M₁;
* C21 (this file) takes the C22 region as a hypothesis, chooses the height and handles small
  orders, giving the Vinogradov–Korobov estimate for M under that hypothesis.
* C23–C25 (this file) give truncation, the finite rectangle and a decay estimate.
* C22: the Vinogradov–Korobov zero-free region with the bound for 1/ζ there.

## Proved here (C19)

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

## Proved here (C20)

Write s = c + it (`contourPoint c t`) and let `logCut u = max(0, −log u)`, so that
`logCut (n/x) = log(x/n)` for n ≤ x and 0 for n ≥ x.

* `logCut_div`: logCut(y/x) = max(0, log(x/y)) for all real x, y.
* `mellin_logCut`: for Re s > 0 the Mellin integral ∫₀^∞ u^(s−1) logCut(u) du = ∫₀¹ u^(s−1)
  log(1/u) du converges absolutely and equals 1/s². The proof differentiates Mathlib's
  Mellin transform 1/s of the indicator of (0, 1] (`hasMellin_one_Ioc`) in s.
* `integrable_cpow_div_sq`: for v > 0 and c > 0, t ↦ v^(−s)/s² is integrable on ℝ.
* `logCut_eq_contour`: for v > 0 and c > 0, logCut(v) = (2π)⁻¹ ∫ v^(−s)/s² dt, by Mathlib's
  Mellin inversion theorem `mellinInv_mellin_eq` (logCut is continuous on (0, ∞)).
* `max_log_eq_contour`: the same with y = 1/v, max(0, log y) = (2π)⁻¹ ∫ y^s/s² dt for y > 0 and
  c > 0.
* `mertensLog_eq_contour`: for x > 0 and c > 1,
  M₁(x) = (2π)⁻¹ ∫ x^s / (s² ζ(s)) dt.
  The proof sums the previous formula at y = x/n against μ(n): the series ∑ μ(n) n^(−s) x^s/s²
  is dominated by x^c |μ(n)| n^(−c)/(c² + t²), so sum and integral may be exchanged, and
  ∑ μ(n) n^(−s) = 1/ζ(s) for Re s > 1 (Mathlib's `LSeries_one_mul_Lseries_moebius`).

## Finite bounds (C23–C25)

The two tails cost at most 2 x^c |ζ(c)|/T before normalization. On a zero-free rectangle
with reciprocal bounded by B away from 1, the regularized kernel is holomorphic even
at 1. The left and horizontal edges cost at most π x^a B/a and 2(c−a)x^c B/T².
For T = exp u, the conditions in `abs_mertensLog_le_of_perron_height` give exponential
saving. At log x + 2 ≤ exp (u/2), C19 then gives |M(x)| ≤ (7 + 12e/π) x exp (−u/4).

## Proved here (C21)

Under `VinogradovKorobovRegion` (the statement of C22, an explicit hypothesis),
`vinogradovKorobovMertens_of_region` gives `VinogradovKorobovMertens`; the height is
u = (c₀/2) ℓ^(3/5) (log ℓ)^(−1/5) with ℓ = log x, and orders below an explicit threshold go into
the constant. See the section docstring below. The region itself (C22) and hence the
unconditional Mertens estimate (C18) remain open.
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

/-! ## C20 · Perron formula for M₁ -/

section Perron

open MeasureTheory

/-- C20. The kernel u ↦ max(0, −log u), equal to log(1/u) on (0, 1] and to 0 for u ≥ 1. Its
Mellin transform is 1/s². -/
def logCut (u : ℝ) : ℝ := max 0 (-Real.log u)

/-- C20. logCut(y/x) = max(0, log(x/y)). -/
theorem logCut_div (x y : ℝ) : logCut (y / x) = max 0 (Real.log (x / y)) := by
  rw [logCut, ← Real.log_inv, inv_div]

/-- The indicator of (0, 1] as a complex-valued function. -/
private def unitBox : ℝ → ℂ := Set.indicator (Set.Ioc 0 1) (fun _ => 1)

private lemma unitBox_eq_zero {t : ℝ} (ht : 1 < t) : unitBox t = 0 := by
  rw [unitBox, Set.indicator_of_notMem (fun hm => (not_le.mpr ht) (Set.mem_Ioc.mp hm).2)]

private lemma norm_unitBox_le (t : ℝ) : ‖unitBox t‖ ≤ 1 := by
  unfold unitBox
  exact (norm_indicator_le_norm_self _ _).trans (by simp)

private lemma logCut_eq_smul {t : ℝ} (ht : 0 < t) :
    ((logCut t : ℝ) : ℂ) = (-1 : ℂ) • (Real.log t • unitBox t) := by
  show ((logCut t : ℝ) : ℂ) = (-1 : ℂ) * ((Real.log t : ℂ) * unitBox t)
  rcases le_or_gt t 1 with h | h
  · have hb : unitBox t = 1 := by
      rw [unitBox, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, h⟩)]
    rw [hb, logCut, max_eq_right (neg_nonneg.mpr (Real.log_nonpos ht.le h)),
      Complex.ofReal_neg]
    ring
  · rw [unitBox_eq_zero h, logCut, max_eq_left (neg_nonpos.mpr (Real.log_nonneg h.le)),
      Complex.ofReal_zero]
    ring

/-- C20. The Mellin pair ∫₀¹ u^(s−1) log(1/u) du = 1/s² for Re s > 0, with absolute
convergence. -/
theorem mellin_logCut {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun u : ℝ => ((logCut u : ℝ) : ℂ)) s ∧
      mellin (fun u : ℝ => ((logCut u : ℝ) : ℂ)) s = 1 / s ^ 2 := by
  have hint : Integrable unitBox := by
    unfold unitBox
    exact (integrable_indicator_iff measurableSet_Ioc).mpr continuous_const.integrableOn_Ioc
  have htop : Asymptotics.IsBigO Filter.atTop unitBox (fun t : ℝ => t ^ (-(s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    rw [unitBox_eq_zero ht, norm_zero]
    positivity
  have hbot : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) unitBox
      (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact norm_unitBox_le t
  obtain ⟨hconv, hderiv⟩ := mellin_hasDerivAt_of_isBigO_rpow
    (hint.locallyIntegrable.locallyIntegrableOn _) htop (by linarith) hbot hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have heq : Filter.EventuallyEq (nhds s) (fun z : ℂ => z⁻¹) (mellin unitBox) := by
    filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds hs] with z hz
    exact ((hasMellin_one_Ioc hz).2.trans (one_div z)).symm
  have hval : mellin (fun t : ℝ => Real.log t • unitBox t) s = -(s ^ 2)⁻¹ :=
    (hderiv.congr_of_eventuallyEq heq).unique (hasDerivAt_inv hs0)
  have hconv' : MellinConvergent (fun t : ℝ => Real.log t • unitBox t) s := hconv
  have hEq : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((-1 : ℂ) • (Real.log t • unitBox t)))
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((logCut t : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro t ht
    show (t : ℂ) ^ (s - 1) • ((-1 : ℂ) • (Real.log t • unitBox t)) =
      (t : ℂ) ^ (s - 1) • ((logCut t : ℝ) : ℂ)
    rw [logCut_eq_smul ht]
  refine ⟨IntegrableOn.congr_fun (hconv'.const_smul (-1 : ℂ)) hEq measurableSet_Ioi, ?_⟩
  calc mellin (fun u : ℝ => ((logCut u : ℝ) : ℂ)) s
      = mellin (fun t : ℝ => (-1 : ℂ) • (Real.log t • unitBox t)) s :=
        (setIntegral_congr_fun measurableSet_Ioi hEq).symm
    _ = (-1 : ℂ) * mellin (fun t : ℝ => Real.log t • unitBox t) s := mellin_const_smul _ _ _
    _ = 1 / s ^ 2 := by
        rw [hval]
        ring

private lemma contourPoint_re (c t : ℝ) : (contourPoint c t).re = c := by
  simp [contourPoint]

private lemma contourPoint_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : contourPoint c t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [contourPoint_re, Complex.zero_re] at h'
  exact hc.ne' h'

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  refine ((integrable_inv_one_add_sq.comp_div hc.ne').const_mul (c ^ 2)⁻¹).congr
    (ae_of_all _ fun t => ?_)
  show (c ^ 2)⁻¹ * (1 + (t / c) ^ 2)⁻¹ = (c ^ 2 + t ^ 2)⁻¹
  rw [← mul_inv, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')]

/-- C20. For v > 0 and c > 0, t ↦ v^(−s)/s² is integrable on the line s = c + it. -/
theorem integrable_cpow_div_sq {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    Integrable (fun t : ℝ => (v : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2) := by
  have hp : Continuous (fun t : ℝ => contourPoint c t) := by
    unfold contourPoint
    fun_prop
  have hcont : Continuous (fun t : ℝ => (v : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2) :=
    Continuous.div₀ (hp.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hv.ne')))
      (hp.pow 2) (fun t => pow_ne_zero 2 (contourPoint_ne_zero hc t))
  have hnorm (t : ℝ) : ‖(v : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2‖ =
      v ^ (-c) * (c ^ 2 + t ^ 2)⁻¹ := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.neg_re, contourPoint_re,
      norm_pow, Complex.sq_norm, contourPoint, Complex.normSq_add_mul_I, div_eq_mul_inv]
  exact ((integrable_inv_sq_add_sq hc).const_mul (v ^ (-c))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (hnorm t).le)

private lemma continuousAt_logCut {v : ℝ} (hv : 0 < v) :
    ContinuousAt (fun u : ℝ => ((logCut u : ℝ) : ℂ)) v := by
  have h : ContinuousAt (fun u : ℝ => max 0 (-Real.log u)) v :=
    continuousAt_const.max (Real.continuousAt_log hv.ne').neg
  exact Complex.continuous_ofReal.continuousAt.comp h

private lemma verticalIntegrable_logCut {c : ℝ} (hc : 0 < c) :
    Complex.VerticalIntegrable (mellin (fun u : ℝ => ((logCut u : ℝ) : ℂ))) c := by
  have h : Integrable (fun t : ℝ =>
      mellin (fun u : ℝ => ((logCut u : ℝ) : ℂ)) ((c : ℂ) + t * Complex.I)) := by
    refine (integrable_cpow_div_sq one_pos hc).congr (ae_of_all _ fun t => ?_)
    have hs : 0 < (contourPoint c t).re := by rw [contourPoint_re]; exact hc
    show ((1 : ℝ) : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2 =
      mellin (fun u : ℝ => ((logCut u : ℝ) : ℂ)) (contourPoint c t)
    rw [(mellin_logCut hs).2, Complex.ofReal_one, Complex.one_cpow]
  exact h

/-- C20. Mellin inversion of the kernel: for v > 0 and c > 0,
logCut(v) = (2π)⁻¹ ∫ v^(−s)/s² dt on s = c + it. -/
theorem logCut_eq_contour {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    ((logCut v : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (v : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2 := by
  have hc' : 0 < ((c : ℂ)).re := by rw [Complex.ofReal_re]; exact hc
  have h := mellinInv_mellin_eq c (fun u : ℝ => ((logCut u : ℝ) : ℂ)) hv
    (mellin_logCut hc').1 (verticalIntegrable_logCut hc) (continuousAt_logCut hv)
  have hI : (∫ t : ℝ, (v : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2) =
      ∫ t : ℝ, (v : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
        mellin (fun u : ℝ => ((logCut u : ℝ) : ℂ)) ((c : ℂ) + t * Complex.I) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hs : 0 < (contourPoint c t).re := by rw [contourPoint_re]; exact hc
    show (v : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2 =
      (v : ℂ) ^ (-contourPoint c t) * mellin (fun u : ℝ => ((logCut u : ℝ) : ℂ)) (contourPoint c t)
    rw [(mellin_logCut hs).2]
    ring
  have hk : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by
    rw [one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hI, ← hk]
  exact h.symm

private lemma cpow_ratio {y X : ℝ} (hy : 0 < y) (hX : 0 < X) (s : ℂ) :
    (X : ℂ) ^ s / (y : ℂ) ^ s = ((y / X : ℝ) : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hy hX).ne'),
    ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hy.le,
    ← Complex.ofReal_log (div_pos hy hX).le, Real.log_div hy.ne' hX.ne', ← Complex.exp_sub,
    Complex.ofReal_sub]
  congr 1
  ring

/-- C20. The one-term Perron formula: for y > 0 and c > 0,
max(0, log y) = (2π)⁻¹ ∫ y^s/s² dt on s = c + it. -/
theorem max_log_eq_contour {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    ((max 0 (Real.log y) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (y : ℂ) ^ contourPoint c t / contourPoint c t ^ 2 := by
  have h := logCut_eq_contour (one_div_pos.mpr hy) hc
  rw [logCut_div, div_one] at h
  rw [h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ((1 / y : ℝ) : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2 =
    (y : ℂ) ^ contourPoint c t / contourPoint c t ^ 2
  rw [← cpow_ratio one_pos hy, Complex.ofReal_one, Complex.one_cpow, div_one]

/-- `∑_{n ≥ 1} μ(n) n^(−s) = ζ(s)⁻¹` for `Re s > 1`. -/
private lemma lseries_moebius_eq_inv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [inv_eq_one_div, eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)]
  exact (mul_comm _ _).trans h

/-- The n-th term μ(n) n^(−s) x^s/s² of the Perron integrand of M₁. -/
private def m1Term (x c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (fun n : ℕ => (moebius n : ℂ)) (contourPoint c t) n *
    ((x : ℂ) ^ contourPoint c t / contourPoint c t ^ 2)

private lemma m1Term_eq {x c : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    m1Term x c n t = (moebius n : ℂ) *
      ((((n : ℝ) / x : ℝ) : ℂ) ^ (-contourPoint c t) / contourPoint c t ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← cpow_ratio hn' hx, Complex.ofReal_natCast, m1Term, LSeries.term_of_ne_zero hn]
  ring

/-- C20. Perron formula for the smoothed Mertens function: for x > 0 and c > 1,
M₁(x) = ∑_{n ≤ x} μ(n) log(x/n) = (2π)⁻¹ ∫ x^s / (s² ζ(s)) dt on s = c + it. -/
theorem mertensLog_eq_contour {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    (mertensLog x : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      (x : ℂ) ^ contourPoint c t / (contourPoint c t ^ 2 * riemannZeta (contourPoint c t)) := by
  have hc0 : 0 < c := by linarith
  have hμ : LSeriesSummable (fun n : ℕ => (moebius n : ℂ)) c :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by rw [Complex.ofReal_re]; exact hc)
  have hint (n : ℕ) : Integrable (m1Term x c n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : m1Term x c 0 = fun _ => (0 : ℂ) := funext fun t => by simp [m1Term]
      rw [h0]
      exact integrable_zero _ _ _
    · have hv : (0 : ℝ) < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
      exact ((integrable_cpow_div_sq hv hc0).const_mul (moebius n : ℂ)).congr
        (ae_of_all _ fun t => (m1Term_eq hx hn t).symm)
  have hbound (n : ℕ) (t : ℝ) : ‖m1Term x c n t‖ ≤
      (x ^ c * ‖LSeries.term (fun n : ℕ => (moebius n : ℂ)) c n‖) * (c ^ 2 + t ^ 2)⁻¹ := by
    have h1 : ‖LSeries.term (fun n : ℕ => (moebius n : ℂ)) (contourPoint c t) n‖ =
        ‖LSeries.term (fun n : ℕ => (moebius n : ℂ)) c n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, contourPoint_re, Complex.ofReal_re]
    rw [m1Term, norm_mul, h1, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, contourPoint_re,
      norm_pow, Complex.sq_norm, contourPoint, Complex.normSq_add_mul_I]
    exact le_of_eq (by ring)
  have hg := integrable_inv_sq_add_sq hc0
  have hs : Summable (fun n => ‖LSeries.term (fun n : ℕ => (moebius n : ℂ)) c n‖) :=
    summable_norm_iff.mpr hμ
  have hsum : Summable (fun n => ∫ t, ‖m1Term x c n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _)
      (fun n => ?_) ((hs.mul_left (x ^ c)).mul_right (∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹))
    calc (∫ t, ‖m1Term x c n t‖)
        ≤ ∫ t, (x ^ c * ‖LSeries.term (fun n : ℕ => (moebius n : ℂ)) c n‖) *
            (c ^ 2 + t ^ 2)⁻¹ :=
          integral_mono (hint n).norm (hg.const_mul _) (hbound n)
      _ = _ := integral_const_mul _ _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have htsum (t : ℝ) : ∑' n, m1Term x c n t = (x : ℂ) ^ contourPoint c t /
      (contourPoint c t ^ 2 * riemannZeta (contourPoint c t)) := by
    have hs1 : 1 < (contourPoint c t).re := by rw [contourPoint_re]; exact hc
    simp only [m1Term]
    rw [tsum_mul_right]
    change LSeries (fun n : ℕ => (moebius n : ℂ)) (contourPoint c t) *
      ((x : ℂ) ^ contourPoint c t / contourPoint c t ^ 2) = _
    rw [lseries_moebius_eq_inv hs1]
    ring
  simp_rw [htsum] at hS
  have hterm (n : ℕ) : (2 * Real.pi : ℂ)⁻¹ * ∫ t, m1Term x c n t =
      (moebius n : ℂ) * ((logCut (n / x) : ℝ) : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [m1Term]
    · have hv : (0 : ℝ) < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
      rw [logCut_eq_contour hv hc0]
      simp only [m1Term_eq hx hn]
      rw [integral_const_mul]
      ring
  have hS' := hS.mul_left (2 * Real.pi : ℂ)⁻¹
  simp only [hterm] at hS'
  have hzero : ∀ n ∉ Icc 1 ⌊x⌋₊, (moebius n : ℂ) * ((logCut (n / x) : ℝ) : ℂ) = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hxn : x < n := by
        have hnot : ¬ n ≤ ⌊x⌋₊ := fun h =>
          hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, h⟩)
        exact Nat.lt_of_floor_lt (not_le.mp hnot)
      have hn' : (0 : ℝ) < n := hx.trans hxn
      rw [logCut_div, max_eq_left (Real.log_nonpos (div_nonneg hx.le hn'.le)
        ((div_le_one hn').mpr hxn.le)), Complex.ofReal_zero, mul_zero]
  have hfin : HasSum (fun n : ℕ => (moebius n : ℂ) * ((logCut (n / x) : ℝ) : ℂ))
      (∑ n ∈ Icc 1 ⌊x⌋₊, (moebius n : ℂ) * ((logCut (n / x) : ℝ) : ℂ)) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hsumeq : (mertensLog x : ℂ) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, (moebius n : ℂ) * ((logCut (n / x) : ℝ) : ℂ) := by
    rw [mertensLog, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp h2
    rw [logCut_div, max_eq_right (Real.log_nonneg ((one_le_div hn').mpr hnx)),
      Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [hsumeq]
  exact hfin.unique hS'

/-! ### Truncating the Perron integral (C23) -/

set_option maxHeartbeats 800000 in
/-- The reciprocal Dirichlet series is majorized by ζ on the real axis. -/
theorem norm_inv_zeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ ‖riemannZeta s.re‖ := by
  have hμ : LSeriesSummable (fun n : ℕ => (moebius n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have h1 : LSeriesSummable (1 : ℕ → ℂ) (s.re : ℂ) :=
    LSeriesSummable_one_iff.mpr (by rwa [Complex.ofReal_re])
  have hμ' : Summable fun n => ‖LSeries.term (fun j : ℕ => (moebius j : ℂ)) s n‖ :=
    summable_norm_iff.mpr hμ
  have h1' : Summable fun n => ‖LSeries.term 1 (s.re : ℂ) n‖ := summable_norm_iff.mpr h1
  rw [← lseries_moebius_eq_inv hs, LSeries, ← tsum_norm_term_one hs]
  refine (norm_tsum_le_tsum_norm hμ').trans (Summable.tsum_le_tsum (fun n => ?_) hμ' h1')
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, Complex.ofReal_re]
  by_cases hn : n = 0
  · simp [hn]
  simp only [ite_eq_right hn, Pi.one_apply, norm_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- The value at the pole of ζ is filled in by zero, using (s−1)ζ(s). -/
def perronKernel (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / s ^ 2 * ((s - 1) / regularZeta s)

theorem perronKernel_eq {s : ℂ} (hs : s ≠ 1) (x : ℝ) :
    perronKernel x s = (x : ℂ) ^ s / (s ^ 2 * riemannZeta s) := by
  rw [perronKernel, regularZeta, Function.update_of_ne hs]
  have he : (s - 1) / ((s - 1) * riemannZeta s) = 1 / riemannZeta s := by
    simpa only [mul_one] using mul_div_mul_left (1 : ℂ) (riemannZeta s) (sub_ne_zero.mpr hs)
  rw [he]
  ring

theorem differentiableAt_perronKernel {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re)
    (hz : s ≠ 1 → riemannZeta s ≠ 0) : DifferentiableAt ℂ (perronKernel x) s := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have hr : regularZeta s ≠ 0 := by
    by_cases h : s = 1
    · simp [h, regularZeta]
    rw [regularZeta, Function.update_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (hz h)
  have hp : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact (hp.div (differentiableAt_id.pow 2) (pow_ne_zero 2 h0)).mul
    ((differentiableAt_id.sub_const 1).div (analyticAt_regularZeta s).differentiableAt hr)

private lemma norm_perronKernel_le {x σ t B : ℝ} (hx : 0 < x) (hB : 0 ≤ B)
    (hz : contourPoint σ t ≠ 1 → ‖(riemannZeta (contourPoint σ t))⁻¹‖ ≤ B) :
    ‖perronKernel x (contourPoint σ t)‖ ≤ x ^ σ * B * (σ ^ 2 + t ^ 2)⁻¹ := by
  by_cases h : contourPoint σ t = 1
  · rw [h, perronKernel, sub_self, zero_div, mul_zero, norm_zero]
    positivity
  rw [perronKernel_eq h, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, contourPoint_re, norm_pow, Complex.sq_norm]
  have hsq : Complex.normSq (contourPoint σ t) = σ ^ 2 + t ^ 2 := by
    rw [contourPoint, Complex.normSq_add_mul_I]
  rw [hsq, mul_comm ((σ ^ 2 + t ^ 2)⁻¹), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz h) (by positivity))
    (by positivity)

private lemma perron_tail {f : ℝ → ℂ} {T K : ℝ} (hT : 0 < T)
    (hf : ∀ t > T, ‖f t‖ ≤ K * (t ^ 2)⁻¹) :
    ‖∫ t in Set.Ioi T, f t‖ ≤ K / T := by
  have hn : (-2 : ℝ) < -1 := by norm_num
  calc
    _ ≤ ∫ t in Set.Ioi T, K * t ^ (-2 : ℝ) := by
      refine norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hn hT).const_mul K)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      rw [Real.rpow_neg (hT.trans ht).le, Real.rpow_two]
      exact hf t ht
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hn hT,
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg hT.le, Real.rpow_one]
      ring

/-- Both discarded tails together, before multiplying by 1/(2π). -/
theorem norm_perron_truncation_le {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T) :
    ‖(∫ t : ℝ, perronKernel x (contourPoint c t)) -
      ∫ t in -T..T, perronKernel x (contourPoint c t)‖ ≤
        2 * (x ^ c * ‖riemannZeta c‖) / T := by
  let f : ℝ → ℂ := fun t => perronKernel x (contourPoint c t)
  let K := x ^ c * ‖riemannZeta c‖
  have hc0 : 0 < c := by linarith
  have hr (t : ℝ) : 1 < (contourPoint c t).re := by rwa [contourPoint_re]
  have hb (t : ℝ) : ‖f t‖ ≤ K * (c ^ 2 + t ^ 2)⁻¹ := by
    apply norm_perronKernel_le hx (norm_nonneg _)
    intro _
    simpa only [contourPoint_re] using norm_inv_zeta_le_of_one_lt_re (hr t)
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd := differentiableAt_perronKernel hx (lt_trans zero_lt_one (hr t))
      (fun _ => riemannZeta_ne_zero_of_one_lt_re (hr t))
    exact hd.continuousAt.comp (f := contourPoint c) (by unfold contourPoint; fun_prop)
  have hi : Integrable f := ((integrable_inv_sq_add_sq hc0).const_mul K).mono'
    hcont.aestronglyMeasurable (ae_of_all _ hb)
  have hbound (t : ℝ) (ht : t ≠ 0) : ‖f t‖ ≤ K * (t ^ 2)⁻¹ :=
    (hb t).trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (sq_pos_of_ne_zero ht) (le_add_of_nonneg_left (sq_nonneg c))) (by unfold K; positivity))
  have hp : ‖∫ t in Set.Ioi T, f t‖ ≤ K / T :=
    perron_tail hT fun t ht => hbound t (hT.trans ht).ne'
  have hm : ‖∫ t in Set.Iic (-T), f t‖ ≤ K / T := by
    rw [← integral_comp_neg_Ioi]
    refine perron_tail hT fun t ht => ?_
    simpa only [neg_sq] using hbound (-t) (neg_ne_zero.mpr (hT.trans ht).ne')
  have he : (∫ t, f t) - (∫ t in -T..T, f t) =
      (∫ t in Set.Iic (-T), f t) + ∫ t in Set.Ioi T, f t := by
    rw [← intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T) hi.integrableOn hi.integrableOn,
      ← intervalIntegral.integral_Iic_add_Ioi (b := T) hi.integrableOn hi.integrableOn]
    abel
  change ‖(∫ t, f t) - (∫ t in -T..T, f t)‖ ≤ 2 * K / T
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hm hp).trans_eq (by ring))

/-! ### The finite rectangle (C24) -/

/-- Input on the closed rectangle. At s = 1 the kernel already vanishes. -/
def PerronRectangle (a c T B : ℝ) : Prop :=
  ∀ σ ∈ Set.Icc a c, ∀ t ∈ Set.Icc (-T) T, contourPoint σ t ≠ 1 →
    riemannZeta (contourPoint σ t) ≠ 0 ∧ ‖(riemannZeta (contourPoint σ t))⁻¹‖ ≤ B

/-- Shift the truncated integral across the rectangle and bound the two horizontal sides. -/
theorem norm_perron_shift_le {x a c T B : ℝ} (hx : 1 ≤ x) (ha : 0 < a) (hac : a ≤ c)
    (hT : 0 < T) (hB : 0 ≤ B) (hz : PerronRectangle a c T B) :
    ‖(∫ t in -T..T, perronKernel x (contourPoint c t)) -
      ∫ t in -T..T, perronKernel x (contourPoint a t)‖ ≤
        2 * (c - a) * x ^ c * B / T ^ 2 := by
  have hx0 := zero_lt_one.trans_le hx
  have ht : -T ≤ T := by linarith
  let H (t : ℝ) := ∫ σ in a..c, perronKernel x (contourPoint σ t)
  let V (σ : ℝ) := ∫ t in -T..T, perronKernel x (contourPoint σ t)
  have he : H (-T) - H T + Complex.I • V c - Complex.I • V a = 0 := by
    refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (perronKernel x) ⟨a, -T⟩ ⟨c, T⟩ ?_
    intro s hs
    have hσ : s.re ∈ Set.uIcc a c := (Complex.mem_reProdIm.mp hs).1
    have hy : s.im ∈ Set.uIcc (-T) T := (Complex.mem_reProdIm.mp hs).2
    rw [Set.uIcc_of_le hac] at hσ
    rw [Set.uIcc_of_le ht] at hy
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_perronKernel hx0 (ha.trans_le hσ.1)
    have h := hz s.re hσ s.im hy
    rw [show contourPoint s.re s.im = s by exact Complex.re_add_im s] at h
    exact fun hn => (h hn).1
  have hH (t : ℝ) (hy : t ∈ Set.Icc (-T) T) (hsq : t ^ 2 = T ^ 2) :
      ‖H t‖ ≤ x ^ c * B * (T ^ 2)⁻¹ * (c - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hac)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    rw [Set.uIoc_of_le hac] at hσ
    refine (norm_perronKernel_le hx0 hB (fun hn =>
      (hz σ ⟨hσ.1.le, hσ.2⟩ t hy hn).2)).trans ?_
    rw [hsq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hσ.2) hB)
      (inv_anti₀ (sq_pos_of_pos hT) (le_add_of_nonneg_left (sq_nonneg σ)))
      (by positivity) (by positivity)
  have hdiff : Complex.I • (V c - V a) = H T - H (-T) := by
    rw [smul_sub]
    apply sub_eq_zero.mp
    calc
      _ = H (-T) - H T + Complex.I • V c - Complex.I • V a := by abel
      _ = 0 := he
  change ‖V c - V a‖ ≤ _
  calc
    _ = ‖Complex.I • (V c - V a)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ = ‖H T - H (-T)‖ := by rw [hdiff]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (hH T ⟨ht, le_rfl⟩ rfl)
      (hH (-T) ⟨le_rfl, ht⟩ (neg_sq T))).trans_eq (by ring))

/-- On the left edge integrate 1/(a²+t²) exactly before bounding by π/a. -/
theorem norm_perron_left_le {x a c T B : ℝ} (hx : 0 < x) (ha : 0 < a) (hac : a ≤ c)
    (hT : 0 < T) (hB : 0 ≤ B) (hz : PerronRectangle a c T B) :
    ‖∫ t in -T..T, perronKernel x (contourPoint a t)‖ ≤ x ^ a * B * (Real.pi / a) := by
  have ht : -T ≤ T := by linarith
  calc
    _ ≤ ∫ t in -T..T, x ^ a * B * (a ^ 2 + t ^ 2)⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun t hy => ?_)
        (((integrable_inv_sq_add_sq ha).const_mul _).intervalIntegrable)
      exact norm_perronKernel_le hx hB (fun hn =>
        (hz a ⟨le_rfl, hac⟩ t ⟨hy.1.le, hy.2⟩ hn).2)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq ha.ne', neg_div,
        Real.arctan_neg, div_eq_inv_mul Real.pi]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.arctan_lt_pi_div_two (T / a)]

/-- A finite-height estimate for M₁ with separate left, horizontal and tail contributions.
The only zeta input on the shifted rectangle is the explicit hypothesis hz. -/
theorem abs_mertensLog_le_rectangle {x a c T B : ℝ} (hx : 1 ≤ x) (ha : 0 < a)
    (hac : a ≤ c) (hc : 1 < c) (hT : 0 < T) (hB : 0 ≤ B) (hz : PerronRectangle a c T B) :
    |mertensLog x| ≤ (2 * Real.pi)⁻¹ *
      (x ^ a * B * (Real.pi / a) + 2 * (c - a) * x ^ c * B / T ^ 2 +
        2 * (x ^ c * ‖riemannZeta c‖) / T) := by
  have hx0 := zero_lt_one.trans_le hx
  have hk (t : ℝ) : perronKernel x (contourPoint c t) =
      (x : ℂ) ^ contourPoint c t / (contourPoint c t ^ 2 * riemannZeta (contourPoint c t)) := by
    apply perronKernel_eq
    intro h
    have hr := congrArg Complex.re h
    rw [contourPoint_re, Complex.one_re] at hr
    exact hc.ne hr.symm
  rw [← Real.norm_eq_abs, ← Complex.norm_real, mertensLog_eq_contour hx0 hc]
  simp_rw [← hk]
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let V (σ : ℝ) := ∫ t in -T..T, perronKernel x (contourPoint σ t)
  let W := ∫ t : ℝ, perronKernel x (contourPoint c t)
  have htri (u v : ℂ) : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
    simpa only [show v + (u - v) = u by abel] using norm_add_le v (u - v)
  exact (htri W (V c)).trans (add_le_add ((htri (V c) (V a)).trans
    (add_le_add (norm_perron_left_le hx0 ha hac hT hB hz)
      (norm_perron_shift_le hx ha hac hT hB hz))) (norm_perron_truncation_le hx0 hc hT))

/-! ### Choosing the Perron line and height (C25) -/

/-- Put c = 1 + 1/log x and T = exp u. If the width of the rectangle saves exp u
and the two zeta majorants cost at most exp (u/2), the net saving is exp (u/2). -/
theorem abs_mertensLog_le_of_perron_height {x a u : ℝ} (hx1 : 1 ≤ x)
    (hx : 1 ≤ Real.log x)
    (ha : 1 / 2 ≤ a) (hu : 0 ≤ u) (hw : u ≤ (1 - a) * Real.log x)
    (hlog : Real.log x + 1 ≤ Real.exp (u / 2))
    (hz : PerronRectangle a (1 + 1 / Real.log x) (Real.exp u) (Real.exp (u / 2))) :
    |mertensLog x| ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi + 6 * Real.exp 1) *
      x * Real.exp (-(u / 2)) := by
  let c := 1 + 1 / Real.log x
  have hl : 0 < Real.log x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by
    by_contra! hn
    exact (not_lt_of_ge (hu.trans hw)) (mul_neg_of_neg_of_pos (by linarith) hl)
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hc2 : c ≤ 2 := by
    have h := (div_le_one hl).mpr hx
    unfold c
    linarith
  have hζ : ‖riemannZeta c‖ ≤ Real.exp (u / 2) := by
    have h := norm_zeta_le_of_one_lt_re (s := (c : ℂ)) (by rwa [Complex.ofReal_re])
    rw [Complex.ofReal_re] at h
    refine h.trans (le_trans (le_of_eq ?_) hlog)
    unfold c
    rw [add_sub_cancel_left]
    field_simp
  have hxc : x ^ c = x * Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx0, show Real.log x * c = Real.log x + 1 by
      unfold c; rw [mul_add, mul_one, mul_one_div, div_self hl.ne'], Real.exp_add, Real.exp_log hx0]
  have hxa : x ^ a ≤ x / Real.exp u := by
    rw [Real.rpow_def_of_pos hx0, show x / Real.exp u = Real.exp (Real.log x - u) by
      rw [Real.exp_sub, Real.exp_log hx0]]
    exact Real.exp_le_exp.mpr (by linarith)
  have hπ : Real.pi / a ≤ 2 * Real.pi := by
    rw [div_le_iff₀ ha0]
    nlinarith [Real.pi_pos]
  have ht : Real.exp u ≤ Real.exp u ^ 2 := by
    simpa only [sq] using le_mul_of_one_le_right (Real.exp_pos u).le (Real.one_le_exp hu)
  have h := abs_mertensLog_le_rectangle hx1 ha0 (ha1.trans hc.le) hc (Real.exp_pos u)
    (Real.exp_pos _).le hz
  rw [hxc] at h
  refine h.trans ?_
  have hm : 2 * (c - a) * (x * Real.exp 1) * Real.exp (u / 2) / Real.exp u ^ 2 ≤
      2 * 2 * (x * Real.exp 1) * Real.exp (u / 2) / Real.exp u := by
    apply div_le_div₀ (by positivity) _ (Real.exp_pos u) ht
    have : c - a ≤ 2 := by linarith
    gcongr
  have hratio : Real.exp (-(u / 2)) = Real.exp (u / 2) / Real.exp u := by
    rw [← Real.exp_sub, show u / 2 - u = -(u / 2) by ring]
  calc
    _ ≤ (2 * Real.pi)⁻¹ *
        (x / Real.exp u * Real.exp (u / 2) * (2 * Real.pi) +
         2 * 2 * (x * Real.exp 1) * Real.exp (u / 2) / Real.exp u +
         2 * (x * Real.exp 1 * Real.exp (u / 2)) / Real.exp u) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine add_le_add (add_le_add ?_ hm) ?_
      · gcongr
      · gcongr
    _ = _ := by rw [hratio]; ring

/-- The same rectangle works at x and x exp(h), since the latter right edge
moves left. One extra unit in the logarithmic budget covers the second point. -/
theorem abs_mertens_le_of_perron_height {x a u : ℝ} (hx1 : 1 ≤ x)
    (hx : 1 ≤ Real.log x) (ha : 1 / 2 ≤ a) (hu : 0 ≤ u)
    (hw : u ≤ (1 - a) * Real.log x) (hlog : Real.log x + 2 ≤ Real.exp (u / 2))
    (hz : PerronRectangle a (1 + 1 / Real.log x) (Real.exp u) (Real.exp (u / 2))) :
    |(mertens ⌊x⌋₊ : ℝ)| ≤
      (4 * ((2 * Real.pi)⁻¹ * (2 * Real.pi + 6 * Real.exp 1)) + 3) *
        x * Real.exp (-(u / 4)) := by
  let h := Real.exp (-(u / 4))
  let y := x * Real.exp h
  let K := (2 * Real.pi)⁻¹ * (2 * Real.pi + 6 * Real.exp 1)
  have hK : 0 ≤ K := by unfold K; positivity
  have hx0 := zero_lt_one.trans_le hx1
  have hh : 0 < h := Real.exp_pos _
  have hh1 : h ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hinc : Real.exp h - 1 ≤ 2 * h := by
    have he := Real.abs_exp_sub_one_le (x := h) (by rwa [abs_of_pos hh])
    rw [abs_of_pos hh] at he
    exact (le_abs_self _).trans he
  have hy : x ≤ y := le_mul_of_one_le_right hx0.le (Real.one_le_exp hh.le)
  have hy3 : y ≤ x * 3 := mul_le_mul_of_nonneg_left (show Real.exp h ≤ 3 by linarith) hx0.le
  have hly : Real.log y = Real.log x + h := by
    rw [show y = x * Real.exp h by rfl, Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hxy : Real.log x ≤ Real.log y := by linarith
  have hl : 0 < Real.log x := by linarith
  have ha1 : a ≤ 1 := by
    by_contra! hn
    exact (not_lt_of_ge (hu.trans hw)) (mul_neg_of_neg_of_pos (by linarith) hl)
  have hzy : PerronRectangle a (1 + 1 / Real.log y) (Real.exp u) (Real.exp (u / 2)) := by
    intro σ hσ
    exact hz σ ⟨hσ.1, hσ.2.trans (add_le_add le_rfl (one_div_le_one_div_of_le hl hxy))⟩
  have hw' := hw.trans (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr ha1))
  have hsq : Real.exp (-(u / 2)) = h ^ 2 := by
    unfold h
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hmx : |mertensLog x| ≤ K * x * h ^ 2 := by
    rw [← hsq]
    exact abs_mertensLog_le_of_perron_height hx1 hx ha hu hw (by linarith) hz
  have hmy : |mertensLog y| ≤ K * (x * 3) * h ^ 2 := by
    rw [← hsq]
    refine (abs_mertensLog_le_of_perron_height (hx1.trans hy) (hx.trans hxy) ha hu hw'
      (by linarith) hzy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy3 hK) (Real.exp_pos _).le
  have hmain : (|mertensLog y| + |mertensLog x|) / h ≤ 4 * K * x * h := by
    rw [div_le_iff₀ hh]
    exact (add_le_add hmy hmx).trans_eq (by ring)
  have hone : 1 ≤ x * h := by
    have hu' : u ≤ Real.log x := hw.trans (mul_le_of_le_one_left hl.le (by linarith))
    calc
      1 ≤ Real.exp (Real.log x + -(u / 4)) := Real.one_le_exp (by linarith)
      _ = x * h := by rw [Real.exp_add, Real.exp_log hx0]
  refine (abs_mertens_le_mertensLog hx0 hh).trans ?_
  change (|mertensLog y| + |mertensLog x|) / h + x * (Real.exp h - 1) + 1 ≤ (4 * K + 3) * x * h
  exact (add_le_add (add_le_add hmain (mul_le_mul_of_nonneg_left hinc hx0.le)) hone).trans_eq
    (by ring)

end Perron

/-! ## C21 · The Mertens bound from a Vinogradov–Korobov region

`VinogradovKorobovRegion` is the statement of C22, used here only as a hypothesis: with
λ(t) = log(|t| + 3) there are c₀ > 0 and A₀ such that ζ(σ + it) ≠ 0 and
|1/ζ(σ + it)| ≤ A₀ λ(t)^(2/3) (log λ(t))^(1/3) whenever σ + it ≠ 1 and
σ ≥ 1 − c₀ λ(t)^(−2/3) (log λ(t))^(−1/3). `VinogradovKorobovRegionWith c₀ A₀` is the same
statement with the constants named.

* `perronRectangle_of_region`: if the region holds with constants c₀ ≥ 0 and A ≥ 0, and
  u ≥ 0, ℓ > 0 satisfy u Λ^(2/3) (log Λ)^(1/3) ≤ c₀ ℓ and A Λ² ≤ e^(u/2) with Λ = u + 2, then
  `PerronRectangle (1 − u/ℓ) c (e^u) (e^(u/2))` holds for every c. On |t| ≤ e^u one has
  λ(t) ≤ u + 2, so the region contains the rectangle and its reciprocal bound is at most
  A Λ².
* `abs_mertens_le_of_region`: let 0 < c₀ ≤ 1, A ≥ 1, κ = c₀/2 and
  ℓ₀ = max(e, 11520/κ⁵, (192A)⁵/κ⁵). Under the region with these constants, every x ≥ 1 with
  ℓ = log x ≥ ℓ₀ satisfies
  |M(x)| ≤ (7 + 12e/π) x exp(−(κ/4) ℓ^(3/5) (log ℓ)^(−1/5)).
  The height is u = κ ℓ^(3/5) (log ℓ)^(−1/5), so u⁵ = κ⁵ ℓ³/log ℓ; this gives the width
  condition (after cubing), 2u ≤ ℓ, log x + 2 ≤ e^(u/2) and A(u + 2)² ≤ e^(u/2), and C25
  (`abs_mertens_le_of_perron_height` with a = 1 − u/ℓ) does the rest.
* `vinogradovKorobovMertens_of_region`: `VinogradovKorobovRegion` implies
  `VinogradovKorobovMertens`, with exponent constant c = min(c₀, 1)/8. Orders n < e^ℓ₀ are
  absorbed into the constant through |M(n)| ≤ n.
* `mertensDecay_of_region` and `reconstruction_of_region`: with C17, the region gives
  `MertensDecay` and (3.5), |J_K(X) + V*(X)/√X| ≤ C L^(−K−1/2) for L = log X ≥ 1.

Not proved here: the region itself (C22). Hence the unconditional Vinogradov–Korobov
estimate (C18) and Theorem 3.1 (C3) remain conditional on `VinogradovKorobovRegion` in Lean.
-/

section Region

/-- The C22 inequalities with named constants c₀ and A₀, where λ(t) = log(|t| + 3). -/
def VinogradovKorobovRegionWith (c₀ A₀ : ℝ) : Prop :=
  ∀ σ t : ℝ, contourPoint σ t ≠ 1 →
    1 - c₀ * Real.log (|t| + 3) ^ (-(2 / 3 : ℝ)) *
        Real.log (Real.log (|t| + 3)) ^ (-(1 / 3 : ℝ)) ≤ σ →
      riemannZeta (contourPoint σ t) ≠ 0 ∧
        ‖(riemannZeta (contourPoint σ t))⁻¹‖ ≤
          A₀ * Real.log (|t| + 3) ^ (2 / 3 : ℝ) * Real.log (Real.log (|t| + 3)) ^ (1 / 3 : ℝ)

/-- C22, taken as a hypothesis by C21: the Vinogradov–Korobov zero-free region with the bound
for 1/ζ there, for some c₀ > 0 and some A₀. -/
def VinogradovKorobovRegion : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, VinogradovKorobovRegionWith c₀ A₀

private lemma vk_one_lt_log (t : ℝ) : 1 < Real.log (|t| + 3) := by
  rw [Real.lt_log_iff_exp_lt (show (0 : ℝ) < |t| + 3 by positivity)]
  linarith [Real.exp_one_lt_three, abs_nonneg t]

private lemma vk_log_le {t u : ℝ} (hu : 0 ≤ u) (ht : |t| ≤ Real.exp u) :
    Real.log (|t| + 3) ≤ u + 2 := by
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have h2 : 4 ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.log_le_iff_le_exp (show (0 : ℝ) < |t| + 3 by positivity), Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le]

private lemma vk_regionWith_mono {c₀ c₁ A₀ A : ℝ} (hc : c₀ ≤ c₁) (hA : A₀ ≤ A)
    (h : VinogradovKorobovRegionWith c₁ A₀) : VinogradovKorobovRegionWith c₀ A := by
  intro σ t hne hσ
  have hl1 := vk_one_lt_log t
  have hl0 : 0 < Real.log (Real.log (|t| + 3)) := Real.log_pos hl1
  have hX : 0 ≤ Real.log (|t| + 3) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hY : 0 ≤ Real.log (Real.log (|t| + 3)) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hl0.le _
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hX) hY
  obtain ⟨h0, hb⟩ := h σ t hne (by linarith)
  have hX' : 0 ≤ Real.log (|t| + 3) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hY' : 0 ≤ Real.log (Real.log (|t| + 3)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hl0.le _
  exact ⟨h0, hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hX') hY')⟩

/-- C21. The region gives the C24 rectangle [1 − u/ℓ, c] × [−e^u, e^u] with B = e^(u/2), for
any right edge c, once u Λ^(2/3) (log Λ)^(1/3) ≤ c₀ ℓ and A Λ² ≤ e^(u/2), where Λ = u + 2. -/
theorem perronRectangle_of_region {c₀ A u ℓ c : ℝ} (hc₀ : 0 ≤ c₀) (hA : 0 ≤ A) (hu : 0 ≤ u)
    (hℓ : 0 < ℓ) (hreg : VinogradovKorobovRegionWith c₀ A)
    (hw : u * (u + 2) ^ (2 / 3 : ℝ) * Real.log (u + 2) ^ (1 / 3 : ℝ) ≤ c₀ * ℓ)
    (hz : A * (u + 2) ^ 2 ≤ Real.exp (u / 2)) :
    PerronRectangle (1 - u / ℓ) c (Real.exp u) (Real.exp (u / 2)) := by
  intro σ hσ t ht hne
  have hΛ0 : (0 : ℝ) ≤ u + 2 := by linarith
  have hΛ1 : 1 < u + 2 := by linarith
  have hlΛ : 0 < Real.log (u + 2) := Real.log_pos hΛ1
  have hlt1 := vk_one_lt_log t
  have hltΛ : Real.log (|t| + 3) ≤ u + 2 :=
    vk_log_le hu (abs_le.mpr ⟨ht.1, ht.2⟩)
  have hllt : 0 < Real.log (Real.log (|t| + 3)) := Real.log_pos hlt1
  have hllΛ : Real.log (Real.log (|t| + 3)) ≤ Real.log (u + 2) :=
    Real.log_le_log (by linarith) hltΛ
  have hP : 0 < (u + 2) ^ (2 / 3 : ℝ) * Real.log (u + 2) ^ (1 / 3 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hlΛ _)
  have hfrac : u / ℓ ≤ c₀ * (u + 2) ^ (-(2 / 3 : ℝ)) * Real.log (u + 2) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hΛ0, Real.rpow_neg hlΛ.le, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ hℓ hP, ← mul_assoc]
    exact hw
  have hmono : c₀ * (u + 2) ^ (-(2 / 3 : ℝ)) * Real.log (u + 2) ^ (-(1 / 3 : ℝ)) ≤
      c₀ * Real.log (|t| + 3) ^ (-(2 / 3 : ℝ)) *
        Real.log (Real.log (|t| + 3)) ^ (-(1 / 3 : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) hltΛ (by norm_num)) hc₀)
      (Real.rpow_le_rpow_of_nonpos hllt hllΛ (by norm_num))
      (Real.rpow_nonneg hlΛ.le _) (mul_nonneg hc₀ (Real.rpow_nonneg (by linarith) _))
  obtain ⟨h0, hb⟩ := hreg σ t hne (by linarith [hσ.1])
  refine ⟨h0, hb.trans ?_⟩
  have hb1 : Real.log (|t| + 3) ^ (2 / 3 : ℝ) ≤ u + 2 :=
    calc Real.log (|t| + 3) ^ (2 / 3 : ℝ) ≤ (u + 2) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hltΛ (by norm_num)
      _ ≤ (u + 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ1.le (by norm_num)
      _ = u + 2 := Real.rpow_one _
  have hb2 : Real.log (Real.log (|t| + 3)) ^ (1 / 3 : ℝ) ≤ u + 2 :=
    calc Real.log (Real.log (|t| + 3)) ^ (1 / 3 : ℝ) ≤ (u + 2) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hllt.le (hllΛ.trans (Real.log_le_self hΛ0)) (by norm_num)
      _ ≤ (u + 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ1.le (by norm_num)
      _ = u + 2 := Real.rpow_one _
  calc A * Real.log (|t| + 3) ^ (2 / 3 : ℝ) * Real.log (Real.log (|t| + 3)) ^ (1 / 3 : ℝ)
        ≤ A * (u + 2) * (u + 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 hA) hb2 (Real.rpow_nonneg hllt.le _)
            (mul_nonneg hA hΛ0)
    _ = A * (u + 2) ^ 2 := by ring
    _ ≤ Real.exp (u / 2) := hz

/-- The height u = κ ℓ^(3/5) (log ℓ)^(−1/5), κ = c₀/2, meets every condition of C25 and of
`perronRectangle_of_region` once ℓ ≥ max(e, 11520/κ⁵, (192A)⁵/κ⁵). -/
private lemma vk_height {c₀ A ℓ u : ℝ} (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hA : 1 ≤ A)
    (hℓ : max (Real.exp 1) (max (11520 / (c₀ / 2) ^ 5) ((192 * A) ^ 5 / (c₀ / 2) ^ 5)) ≤ ℓ)
    (hu : u = c₀ / 2 * ℓ ^ (3 / 5 : ℝ) * Real.log ℓ ^ (-(1 / 5 : ℝ))) :
    0 ≤ u ∧ 2 * u ≤ ℓ ∧ ℓ + 2 ≤ Real.exp (u / 2) ∧ A * (u + 2) ^ 2 ≤ Real.exp (u / 2) ∧
      u * (u + 2) ^ (2 / 3 : ℝ) * Real.log (u + 2) ^ (1 / 3 : ℝ) ≤ c₀ * ℓ := by
  have hκ0 : 0 < c₀ / 2 := half_pos hc₀
  have hκ5 : 0 < (c₀ / 2) ^ 5 := pow_pos hκ0 5
  have he1 : Real.exp 1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have h1 : 11520 / (c₀ / 2) ^ 5 ≤ ℓ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have h2 : (192 * A) ^ 5 / (c₀ / 2) ^ 5 ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  have hℓ1 : 1 ≤ ℓ := le_trans (Real.one_le_exp zero_le_one) he1
  have hℓ0 : 0 < ℓ := by linarith
  have hm1 : 1 ≤ Real.log ℓ := (Real.le_log_iff_exp_le hℓ0).mpr he1
  have hm0 : 0 < Real.log ℓ := by linarith
  have hmℓ : Real.log ℓ ≤ ℓ := Real.log_le_self hℓ0.le
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact mul_nonneg (mul_nonneg hκ0.le (Real.rpow_nonneg hℓ0.le _)) (Real.rpow_nonneg hm0.le _)
  have hu5 : u ^ 5 = (c₀ / 2) ^ 5 * ℓ ^ 3 * (Real.log ℓ)⁻¹ := by
    have e1 : (ℓ ^ (3 / 5 : ℝ)) ^ 5 = ℓ ^ 3 := by
      rw [← Real.rpow_natCast (ℓ ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul hℓ0.le,
        ← Real.rpow_natCast ℓ 3]
      congr 1
      norm_num
    have e2 : (Real.log ℓ ^ (-(1 / 5 : ℝ))) ^ 5 = (Real.log ℓ)⁻¹ := by
      rw [← Real.rpow_natCast (Real.log ℓ ^ (-(1 / 5 : ℝ))) 5, ← Real.rpow_mul hm0.le,
        ← Real.rpow_neg_one]
      congr 1
      norm_num
    rw [hu, mul_pow, mul_pow, e1, e2]
  have hκ32 : 32 * (c₀ / 2) ^ 5 ≤ 1 := by
    have h := pow_le_pow_left₀ hκ0.le (show c₀ / 2 ≤ 1 / 2 by linarith) 5
    linarith
  have hB : 0 ≤ (c₀ / 2) ^ 5 * ℓ ^ 3 := mul_nonneg hκ5.le (pow_nonneg hℓ0.le 3)
  have hup : u ^ 5 ≤ (c₀ / 2) ^ 5 * ℓ ^ 3 := by
    rw [hu5]
    exact mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ hm1)
  have hlow : (c₀ / 2) ^ 5 * ℓ ^ 2 ≤ u ^ 5 := by
    rw [hu5]
    calc (c₀ / 2) ^ 5 * ℓ ^ 2 = (c₀ / 2) ^ 5 * ℓ ^ 3 * ℓ⁻¹ := by
          rw [show ℓ ^ 3 = ℓ ^ 2 * ℓ by ring, ← mul_assoc, mul_inv_cancel_right₀ hℓ0.ne']
      _ ≤ (c₀ / 2) ^ 5 * ℓ ^ 3 * (Real.log ℓ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hm0 hmℓ) hB
  have hH : 2 * u ≤ ℓ := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hℓ0.le
    calc (2 * u) ^ 5 = 32 * u ^ 5 := by ring
      _ ≤ 32 * ((c₀ / 2) ^ 5 * ℓ ^ 3) := by linarith
      _ = 32 * (c₀ / 2) ^ 5 * ℓ ^ 3 := by ring
      _ ≤ 1 * ℓ ^ 3 := mul_le_mul_of_nonneg_right hκ32 (pow_nonneg hℓ0.le 3)
      _ = ℓ ^ 3 := one_mul _
      _ ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hU : 192 * A ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hu0
    have h2' : (192 * A) ^ 5 ≤ ℓ * (c₀ / 2) ^ 5 := (div_le_iff₀ hκ5).mp h2
    have hℓℓ : ℓ ≤ ℓ ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hℓℓ hκ5.le]
  have he5 : u ^ 5 / 3840 ≤ Real.exp (u / 2) := by
    have h := Real.pow_div_factorial_le_exp (u / 2) (by linarith) 5
    have hf : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by
      rw [show Nat.factorial 5 = 120 from rfl]; norm_num
    rw [hf] at h
    linarith [show (u / 2) ^ 5 / 120 = u ^ 5 / 3840 by ring]
  have he3 : u ^ 3 / 48 ≤ Real.exp (u / 2) := by
    have h := Real.pow_div_factorial_le_exp (u / 2) (by linarith) 3
    have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by
      rw [show Nat.factorial 3 = 6 from rfl]; norm_num
    rw [hf] at h
    linarith [show (u / 2) ^ 3 / 6 = u ^ 3 / 48 by ring]
  have hu2 : 2 ≤ u := by linarith
  refine ⟨hu0, hH, ?_, ?_, ?_⟩
  · have h1' : 11520 ≤ ℓ * (c₀ / 2) ^ 5 := (div_le_iff₀ hκ5).mp h1
    linarith [mul_le_mul_of_nonneg_right h1' hℓ0.le]
  · calc A * (u + 2) ^ 2 ≤ A * (2 * u) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
            (by linarith)
      _ = 4 * A * u ^ 2 := by ring
      _ ≤ u / 48 * u ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      _ = u ^ 3 / 48 := by ring
      _ ≤ Real.exp (u / 2) := he3
  · have hl0 : 0 ≤ Real.log (u + 2) := Real.log_nonneg (by linarith)
    have hlm : Real.log (u + 2) ≤ Real.log ℓ := Real.log_le_log (by linarith) (by linarith)
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (mul_pos hc₀ hℓ0).le
    have e1 : ((u + 2) ^ (2 / 3 : ℝ)) ^ 3 = (u + 2) ^ 2 := by
      rw [← Real.rpow_natCast ((u + 2) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (show (0 : ℝ) ≤ u + 2 by linarith), ← Real.rpow_natCast (u + 2) 2]
      congr 1
      norm_num
    have e2 : (Real.log (u + 2) ^ (1 / 3 : ℝ)) ^ 3 = Real.log (u + 2) := by
      rw [← Real.rpow_natCast (Real.log (u + 2) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hl0]
      norm_num
    have hc3 : 4 * (c₀ / 2) ^ 5 ≤ c₀ ^ 3 := by
      have h5 : c₀ ^ 5 ≤ c₀ ^ 3 := pow_le_pow_of_le_one hc₀.le hc₀1 (by norm_num)
      have h50 : 0 ≤ c₀ ^ 5 := pow_nonneg hc₀.le 5
      have h4 : 4 * (c₀ / 2) ^ 5 = c₀ ^ 5 / 8 := by ring
      linarith
    rw [mul_pow, mul_pow, mul_pow, e1, e2]
    calc u ^ 3 * (u + 2) ^ 2 * Real.log (u + 2) ≤ u ^ 3 * (2 * u) ^ 2 * Real.log ℓ :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) 2) (pow_nonneg hu0 3)) hlm hl0
            (mul_nonneg (pow_nonneg hu0 3) (sq_nonneg _))
      _ = 4 * (u ^ 5 * Real.log ℓ) := by ring
      _ = 4 * ((c₀ / 2) ^ 5 * ℓ ^ 3) := by
          rw [hu5, mul_assoc ((c₀ / 2) ^ 5 * ℓ ^ 3), inv_mul_cancel₀ hm0.ne', mul_one]
      _ = 4 * (c₀ / 2) ^ 5 * ℓ ^ 3 := by ring
      _ ≤ c₀ ^ 3 * ℓ ^ 3 := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hℓ0.le 3)

/-- C21, explicit form. Let 0 < c₀ ≤ 1, A ≥ 1, κ = c₀/2 and ℓ₀ = max(e, 11520/κ⁵, (192A)⁵/κ⁵).
Under the region with constants c₀ and A, every x ≥ 1 with ℓ = log x ≥ ℓ₀ satisfies
|M(x)| ≤ (7 + 12e/π) x exp(−(κ/4) ℓ^(3/5) (log ℓ)^(−1/5)). -/
theorem abs_mertens_le_of_region {c₀ A x : ℝ} (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hA : 1 ≤ A)
    (hreg : VinogradovKorobovRegionWith c₀ A) (hx : 1 ≤ x)
    (hℓ : max (Real.exp 1) (max (11520 / (c₀ / 2) ^ 5) ((192 * A) ^ 5 / (c₀ / 2) ^ 5)) ≤
      Real.log x) :
    |(mertens ⌊x⌋₊ : ℝ)| ≤ (4 * ((2 * Real.pi)⁻¹ * (2 * Real.pi + 6 * Real.exp 1)) + 3) * x *
      Real.exp (-(c₀ / 2 / 4 * Real.log x ^ (3 / 5 : ℝ) *
        Real.log (Real.log x) ^ (-(1 / 5 : ℝ)))) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ,
      u = c₀ / 2 * Real.log x ^ (3 / 5 : ℝ) * Real.log (Real.log x) ^ (-(1 / 5 : ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨hu0, hH, hL, hZ, hW⟩ := vk_height hc₀ hc₀1 hA hℓ hu
  have hℓ1 : 1 ≤ Real.log x :=
    le_trans (Real.one_le_exp zero_le_one) (le_trans (le_max_left _ _) hℓ)
  have hℓ0 : 0 < Real.log x := by linarith
  have hrect := perronRectangle_of_region (c := 1 + 1 / Real.log x) hc₀.le (by linarith) hu0
    hℓ0 hreg hW hZ
  have hfr : u / Real.log x ≤ 1 / 2 := by
    rw [div_le_iff₀ hℓ0]
    linarith
  have ha : 1 / 2 ≤ 1 - u / Real.log x := by linarith
  have hw : u ≤ (1 - (1 - u / Real.log x)) * Real.log x :=
    le_of_eq (by rw [sub_sub_cancel, div_mul_cancel₀ _ hℓ0.ne'])
  have h := abs_mertens_le_of_perron_height hx hℓ1 ha hu0 hw hL hrect
  have hu4 : u / 4 = c₀ / 2 / 4 * Real.log x ^ (3 / 5 : ℝ) *
      Real.log (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    rw [hu]
    ring
  rw [← hu4]
  exact h

private lemma vk_le_mul_exp_neg {y C E : ℝ} (hy : 0 ≤ y) (hC : Real.exp E ≤ C) :
    y ≤ C * y * Real.exp (-E) := by
  have h1 : Real.exp E * Real.exp (-E) = 1 := by
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos E).ne']
  calc y = Real.exp E * Real.exp (-E) * y := by rw [h1, one_mul]
    _ ≤ C * Real.exp (-E) * y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hy
    _ = C * y * Real.exp (-E) := by ring

private lemma vk_le_max_mul {K S y e : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e) :
    K * y * e ≤ max K S * y * e :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K S) hy) he

/-- C21. The Vinogradov–Korobov region (C22, here a hypothesis) implies the
Vinogradov–Korobov estimate for M used in the proof of Theorem 3.1. -/
theorem vinogradovKorobovMertens_of_region (h : VinogradovKorobovRegion) :
    VinogradovKorobovMertens := by
  obtain ⟨c₁, hc₁, A₀, hreg₀⟩ := h
  unfold VinogradovKorobovMertens
  have hc₀ : 0 < min c₁ 1 := lt_min hc₁ one_pos
  have hreg := vk_regionWith_mono (min_le_left c₁ 1) (le_max_left A₀ 1) hreg₀
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀ : ℝ, ℓ₀ = max (Real.exp 1)
      (max (11520 / (min c₁ 1 / 2) ^ 5) ((192 * max A₀ 1) ^ 5 / (min c₁ 1 / 2) ^ 5)) :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈Real.exp ℓ₀⌉₊ := ⟨_, rfl⟩
  refine ⟨min c₁ 1 / 2 / 4, div_pos (half_pos hc₀) (by norm_num),
    max (4 * ((2 * Real.pi)⁻¹ * (2 * Real.pi + 6 * Real.exp 1)) + 3)
      (∑ k ∈ Finset.range N, Real.exp (min c₁ 1 / 2 / 4 * Real.log k ^ (3 / 5 : ℝ) *
        Real.log (Real.log k) ^ (-(1 / 5 : ℝ)))), fun n _ => ?_⟩
  by_cases hnN : N ≤ n
  · have hx : Real.exp ℓ₀ ≤ (n : ℝ) :=
      calc Real.exp ℓ₀ ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
        _ ≤ n := by exact_mod_cast hnN
    have hℓ0 : 0 < ℓ₀ := by
      rw [hℓ₀]
      exact lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
    have hx1 : 1 ≤ (n : ℝ) := le_trans (Real.one_le_exp hℓ0.le) hx
    have hlog : ℓ₀ ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr hx
    have key := abs_mertens_le_of_region hc₀ (min_le_right c₁ 1) (le_max_right A₀ 1) hreg hx1
      (by rw [← hℓ₀]; exact hlog)
    rw [Nat.floor_natCast] at key
    exact key.trans (vk_le_max_mul n.cast_nonneg (Real.exp_pos _).le)
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hnN)
    have hs := Finset.single_le_sum (f := fun k : ℕ => Real.exp (min c₁ 1 / 2 / 4 *
      Real.log k ^ (3 / 5 : ℝ) * Real.log (Real.log k) ^ (-(1 / 5 : ℝ))))
      (fun k _ => (Real.exp_pos _).le) hmem
    exact (abs_mertens_le n).trans (vk_le_mul_exp_neg n.cast_nonneg (le_max_of_le_right hs))

/-- C21 with C17: the region gives `MertensDecay`. -/
theorem mertensDecay_of_region (h : VinogradovKorobovRegion) : MertensDecay :=
  mertensDecay_of_vinogradovKorobov (vinogradovKorobovMertens_of_region h)

/-- C21 with C17: under the region, (3.5) holds, |J_K(X) + V*(X)/√X| ≤ C L^(−K−1/2) for every
X with L = log X ≥ 1. -/
theorem reconstruction_of_region (h : VinogradovKorobovRegion) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
        C * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) :=
  reconstruction_of_vinogradovKorobov (vinogradovKorobovMertens_of_region h) hK

end Region

end
end Farey
