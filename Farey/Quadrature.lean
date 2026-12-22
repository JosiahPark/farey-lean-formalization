import Farey.Gaussian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# D7 · Entire Gaussian convolution (first step of Lemma 4.1)

Source: arXiv:2612.25953v1, Section 4, Lemma 4.1 (holomorphic quadrature) and the first two
sentences of its proof. For measurable g : ℝ → ℂ with |g(v)| ≤ C eᵛ the paper writes
A(z) = (2π)^(−1/2) ∫ g(v) e^(−(v−z)²/2) dv and states that Gaussian domination makes A entire,
with |A(x + iy)| ≤ C exp(x + 1/2 + y²/2). In the proof of Theorem 4.3 the lemma is applied to
g(v) = V(eᵛ), whose convolution is A(u) = V*(eᵘ).

Notation: `gaussConv g z` is A(z) = (2π)^(−1/2) ∫ g(v) e^(−(v−z)²/2) dv for complex z.

Proved here:

* `norm_gaussConv_le`: if ‖g(v)‖ ≤ C eᵛ for every v, then
  ‖A(x + iy)‖ ≤ C exp(x + 1/2 + y²/2). No measurability is needed for this bound.
* `integrable_gaussIntegrand`: for a.e.-strongly measurable g with that bound, the integrand
  v ↦ g(v) e^(−(v−z)²/2) is integrable for every complex z.
* `differentiable_gaussConv`: under the same hypotheses A is entire (complex differentiable
  everywhere). The derivative is obtained by differentiating under the integral sign; on the
  ball of radius 1 about z₀ the derivative of the integrand is dominated by
  C (3 + R) exp(x₀ + 5/2 + R²/2) exp(−(v − x₀)²/16) with R = |Im z₀| + 1.
* `gaussConv_ofReal`: for real u, A(u) = ∫ g(u + z) dγ(z), where γ is the standard Gaussian
  measure `gaussianReal 0 1`.
* `norm_signedV_exp_le`, `measurable_signedV_exp` and `gaussConv_signedV`: g(v) = V(eᵛ)
  (V is `signedV`) satisfies the hypotheses with C = 1, and its convolution at real u is
  V*(eᵘ) (`smoothV (exp u)`).

Not proved here: Lemma 4.1 itself (item D3), that is, the holomorphic continuation of the
sampled quadrature error ∑ wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su) du to
Re s > 1 − 9π²/(2a³). That needs the cotangent cell identity (D8, with its parts D11 and D12;
all three are proved below), the estimates for p(z) = a z^(2/3) on the staircase region (D9) and
the telescoped continuation (D10).
-/

namespace Farey
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The Gaussian convolution A(z) = (2π)^(−1/2) ∫ g(v) e^(−(v − z)²/2) dv of Lemma 4.1,
for complex z. -/
def gaussConv (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
    ∫ v : ℝ, g v * Complex.exp (-((v : ℂ) - z) ^ 2 / 2)

private lemma re_gaussExponent (v : ℝ) (z : ℂ) :
    (-((v : ℂ) - z) ^ 2 / 2).re = -((v - z.re) ^ 2 - z.im ^ 2) / 2 := by
  rw [Complex.div_ofNat_re, Complex.neg_re, pow_two, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma continuous_gaussKernel (z : ℂ) :
    Continuous (fun v : ℝ => Complex.exp (-((v : ℂ) - z) ^ 2 / 2)) := by
  fun_prop

private lemma continuous_gaussDerivKernel (z : ℂ) :
    Continuous (fun v : ℝ => ((v : ℂ) - z) * Complex.exp (-((v : ℂ) - z) ^ 2 / 2)) := by
  fun_prop

private lemma nonneg_of_bound {g : ℝ → ℂ} {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) :
    0 ≤ C := by
  have h := (norm_nonneg (g 0)).trans (hC 0)
  rwa [Real.exp_zero, mul_one] at h

private lemma integrable_exp_shift {b : ℝ} (hb : 0 < b) (m : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-b * (x - m) ^ 2)) :=
  (integrable_exp_neg_mul_sq hb).comp_sub_right m

private lemma integral_exp_half_shift (m : ℝ) :
    ∫ x : ℝ, Real.exp (-(1 / 2) * (x - m) ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) m,
    integral_gaussian]
  congr 1
  ring

/-- The pointwise Gaussian majorant of the integrand of A(z). -/
private lemma norm_gaussIntegrand_le {g : ℝ → ℂ} {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v)
    (z : ℂ) (v : ℝ) :
    ‖g v * Complex.exp (-((v : ℂ) - z) ^ 2 / 2)‖ ≤
      C * Real.exp (z.re + 1 / 2 + z.im ^ 2 / 2) *
        Real.exp (-(1 / 2) * (v - (z.re + 1)) ^ 2) := by
  rw [norm_mul, Complex.norm_exp, re_gaussExponent]
  calc ‖g v‖ * Real.exp (-((v - z.re) ^ 2 - z.im ^ 2) / 2)
      ≤ C * Real.exp v * Real.exp (-((v - z.re) ^ 2 - z.im ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (hC v) (Real.exp_pos _).le
    _ = C * Real.exp (z.re + 1 / 2 + z.im ^ 2 / 2) *
          Real.exp (-(1 / 2) * (v - (z.re + 1)) ^ 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- Gaussian domination: ‖A(x + iy)‖ ≤ C exp(x + 1/2 + y²/2). -/
theorem norm_gaussConv_le {g : ℝ → ℂ} {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (z : ℂ) :
    ‖gaussConv g z‖ ≤ C * Real.exp (z.re + 1 / 2 + z.im ^ 2 / 2) := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hs' : Real.sqrt (2 * Real.pi) ≠ 0 := hs.ne'
  have hb : Integrable (fun v : ℝ => C * Real.exp (z.re + 1 / 2 + z.im ^ 2 / 2) *
      Real.exp (-(1 / 2) * (v - (z.re + 1)) ^ 2)) :=
    (integrable_exp_shift (b := 1 / 2) (by norm_num) (z.re + 1)).const_mul _
  rw [gaussConv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le hb (ae_of_all _ (norm_gaussIntegrand_le hC z)))
    (inv_pos.2 hs).le).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_half_shift]
  field_simp

/-- The integrand of A(z) is integrable for every complex z. -/
theorem integrable_gaussIntegrand {g : ℝ → ℂ} {C : ℝ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (z : ℂ) :
    Integrable (fun v : ℝ => g v * Complex.exp (-((v : ℂ) - z) ^ 2 / 2)) :=
  ((integrable_exp_shift (b := 1 / 2) (by norm_num) (z.re + 1)).const_mul
    (C * Real.exp (z.re + 1 / 2 + z.im ^ 2 / 2))).mono'
    (hg.fun_mul (continuous_gaussKernel z).aestronglyMeasurable)
    (ae_of_all _ (norm_gaussIntegrand_le hC z))

private lemma hasDerivAt_gaussKernel (v : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (-((v : ℂ) - w) ^ 2 / 2))
      (((v : ℂ) - z) * Complex.exp (-((v : ℂ) - z) ^ 2 / 2)) z := by
  have h0 := (((hasDerivAt_id' z).const_sub (v : ℂ)).fun_pow 2).fun_neg.div_const 2
  have h : HasDerivAt (fun w : ℂ => -((v : ℂ) - w) ^ 2 / 2) ((v : ℂ) - z) z := by
    convert h0 using 1
    norm_num
  convert h.cexp using 1
  ring

/-- On the ball of radius 1 about z₀ the derivative of the integrand is dominated by a fixed
Gaussian in v. -/
private lemma norm_gaussDeriv_le {g : ℝ → ℂ} {C : ℝ} (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v)
    {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) (v : ℝ) :
    ‖g v * (((v : ℂ) - z) * Complex.exp (-((v : ℂ) - z) ^ 2 / 2))‖ ≤
      C * (3 + (|z₀.im| + 1)) * Real.exp (z₀.re + 5 / 2 + (|z₀.im| + 1) ^ 2 / 2) *
        Real.exp (-(1 / 16) * (v - z₀.re) ^ 2) := by
  have hC0 := nonneg_of_bound hC
  have hd : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hx : |z.re - z₀.re| < 1 := by
    have h := Complex.abs_re_le_norm (z - z₀)
    rw [Complex.sub_re] at h
    linarith
  have hy' : |z.im - z₀.im| < 1 := by
    have h := Complex.abs_im_le_norm (z - z₀)
    rw [Complex.sub_im] at h
    linarith
  have hy : |z.im| < |z₀.im| + 1 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy'
    refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [le_abs_self z₀.im, neg_abs_le z₀.im]
  have hR : 0 < |z₀.im| + 1 := by positivity
  -- Bound on ‖v − z‖.
  have hn : ‖(v : ℂ) - z‖ ≤ |v - z.re| + |z.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im ((v : ℂ) - z)
    rwa [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub,
      abs_neg] at h
  have hre : |v - z.re| ≤ |v - z₀.re| + 1 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [le_abs_self (v - z₀.re), neg_abs_le (v - z₀.re)]
  have he1 : 1 ≤ Real.exp ((v - z₀.re) ^ 2 / 16) := Real.one_le_exp (by positivity)
  have he2 : 1 + (v - z₀.re) ^ 2 / 16 ≤ Real.exp ((v - z₀.re) ^ 2 / 16) := by
    linarith [Real.add_one_le_exp ((v - z₀.re) ^ 2 / 16)]
  have habs : |v - z₀.re| ≤ 2 * (1 + (v - z₀.re) ^ 2 / 16) := by
    nlinarith [sq_abs (v - z₀.re), sq_nonneg (|v - z₀.re| - 4)]
  have h2 : ‖(v : ℂ) - z‖ ≤ (3 + (|z₀.im| + 1)) * Real.exp ((v - z₀.re) ^ 2 / 16) := by
    have hm := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ 1 + (|z₀.im| + 1))
    nlinarith
  -- Bound on the exponent.
  have hd2 : (z.re - z₀.re) ^ 2 < 1 := by
    nlinarith [sq_abs (z.re - z₀.re), abs_nonneg (z.re - z₀.re)]
  have hy2 : z.im ^ 2 ≤ (|z₀.im| + 1) ^ 2 := by
    nlinarith [sq_abs z.im, abs_nonneg z.im]
  have h3 : Real.exp (-((v - z.re) ^ 2 - z.im ^ 2) / 2) ≤
      Real.exp (-(v - z₀.re) ^ 2 / 4 + 1 / 2 + (|z₀.im| + 1) ^ 2 / 2) := by
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (v - z₀.re - 2 * (z.re - z₀.re))]
  calc ‖g v * (((v : ℂ) - z) * Complex.exp (-((v : ℂ) - z) ^ 2 / 2))‖
      = ‖g v‖ * (‖(v : ℂ) - z‖ * Real.exp (-((v - z.re) ^ 2 - z.im ^ 2) / 2)) := by
        rw [norm_mul, norm_mul, Complex.norm_exp, re_gaussExponent]
    _ ≤ (C * Real.exp v) * ((3 + (|z₀.im| + 1)) * Real.exp ((v - z₀.re) ^ 2 / 16) *
          Real.exp (-(v - z₀.re) ^ 2 / 4 + 1 / 2 + (|z₀.im| + 1) ^ 2 / 2)) :=
        mul_le_mul (hC v) (mul_le_mul h2 h3 (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = C * (3 + (|z₀.im| + 1)) * Real.exp (v + (v - z₀.re) ^ 2 / 16 +
          (-(v - z₀.re) ^ 2 / 4 + 1 / 2 + (|z₀.im| + 1) ^ 2 / 2)) := by
        simp only [Real.exp_add]
        ring
    _ ≤ C * (3 + (|z₀.im| + 1)) * Real.exp (z₀.re + 5 / 2 + (|z₀.im| + 1) ^ 2 / 2 +
          -(1 / 16) * (v - z₀.re) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg (v - z₀.re - 4)]
    _ = C * (3 + (|z₀.im| + 1)) * Real.exp (z₀.re + 5 / 2 + (|z₀.im| + 1) ^ 2 / 2) *
          Real.exp (-(1 / 16) * (v - z₀.re) ^ 2) := by
        simp only [Real.exp_add]
        ring

/-- Lemma 4.1, first step: the Gaussian convolution of g with ‖g(v)‖ ≤ C eᵛ is entire. -/
theorem differentiable_gaussConv {g : ℝ → ℂ} {C : ℝ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) : Differentiable ℂ (gaussConv g) := by
  intro z₀
  have hmeas : ∀ z : ℂ,
      AEStronglyMeasurable (fun v : ℝ => g v * Complex.exp (-((v : ℂ) - z) ^ 2 / 2)) :=
    fun z => hg.fun_mul (continuous_gaussKernel z).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (z : ℂ) (v : ℝ) => g v * Complex.exp (-((v : ℂ) - z) ^ 2 / 2))
    (F' := fun (z : ℂ) (v : ℝ) => g v * (((v : ℂ) - z) * Complex.exp (-((v : ℂ) - z) ^ 2 / 2)))
    (x₀ := z₀)
    (bound := fun v : ℝ => C * (3 + (|z₀.im| + 1)) *
      Real.exp (z₀.re + 5 / 2 + (|z₀.im| + 1) ^ 2 / 2) *
        Real.exp (-(1 / 16) * (v - z₀.re) ^ 2))
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall hmeas) (integrable_gaussIntegrand hg hC z₀)
    (hg.fun_mul (continuous_gaussDerivKernel z₀).aestronglyMeasurable)
    (ae_of_all _ fun v z hz => norm_gaussDeriv_le hC hz v)
    ((integrable_exp_shift (b := 1 / 16) (by norm_num) z₀.re).const_mul _)
    (ae_of_all _ fun v z _ => (hasDerivAt_gaussKernel v z).const_mul (g v))
  exact (key.2.const_mul (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)).differentiableAt

/-- On the real line A is the Gaussian average: A(u) = ∫ g(u + z) dγ(z). -/
theorem gaussConv_ofReal (g : ℝ → ℂ) (u : ℝ) :
    gaussConv g u = ∫ v, g (u + v) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussConv,
    ← integral_add_left_eq_self (fun w : ℝ => g w * Complex.exp (-((w : ℂ) - (u : ℂ)) ^ 2 / 2)) u,
    ← integral_const_mul]
  congr 1
  ext v
  rw [Complex.real_smul]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  push_cast
  ring_nf

/-- g(v) = V(eᵛ) satisfies the growth hypothesis of Lemma 4.1 with C = 1. -/
theorem norm_signedV_exp_le (v : ℝ) :
    ‖((signedV (Real.exp v) : ℝ) : ℂ)‖ ≤ 1 * Real.exp v := by
  rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
  exact abs_signedV_le (Real.exp_pos v).le

/-- g(v) = V(eᵛ) is measurable. -/
theorem measurable_signedV_exp :
    Measurable (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) :=
  Complex.measurable_ofReal.comp (measurable_signedV.comp Real.measurable_exp)

/-- For g(v) = V(eᵛ) the convolution at real u is V*(eᵘ), as in the proof of Theorem 4.3. -/
theorem gaussConv_signedV (u : ℝ) :
    gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u = (smoothV (Real.exp u) : ℂ) := by
  rw [gaussConv_ofReal, smoothV, ← integral_complex_ofReal]
  simp only [Real.exp_add]

/-!
# D11 · The residual cotangent kernel (Lemma 4.1, contour step)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. The paper integrates π cot(πz) F_s(z)
around the region between the curves x ± icx^(2/3), subtracts the constants −iπ and iπ from the
cotangent kernel on the upper and lower boundary halves, and uses that the residual kernels have
size at most 2π/(e^(2π|y|) − 1), and on half-integer vertical lines at most 2π/(e^(2π|y|) + 1).

Notation: `cotKernel z` is ρ(z) = π cot(πz) + iπ sgn(Im z), with Mathlib's `Complex.cot` and
`Real.sign` (so ρ = π cot(πz) on the real axis). `rectBoundary f a b c d` is the counterclockwise
boundary integral of f over the rectangle [a, b] × [c, d], written exactly as in Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with corners a + ci and b + di.

Proved here (unconditional):

* `cotKernel_add_one`: ρ(z + 1) = ρ(z).
* `cotKernel_of_im_pos`: for Im z > 0, ρ(z) = −2πi q/(1 − q) with q = e^(2πiz).
* `cotKernel_of_im_neg`: for Im z < 0, ρ(z) = 2πi q̄/(1 − q̄) with q̄ = e^(−2πiz).
* `norm_cotKernel_le`: |ρ(z)| ≤ 2π/(e^(2π|Im z|) − 1) whenever Im z ≠ 0.
* `norm_cotKernel_half_le`: |ρ(n + 1/2 + iy)| ≤ 2π/(e^(2π|y|) + 1) for every integer n and every
  real y (on these lines q and q̄ are negative reals).
* `integral_cotKernel_upper`, `integral_cotKernel_lower`: ∫ from a to a + 1 of ρ(x + iy) dx = 0
  for y > 0 and for y < 0, because log(1 − e^(2πiz)) and log(1 − e^(−2πiz)) are 1-periodic
  primitives of ρ on the upper and lower half-planes (their arguments lie in the disc |w − 1| < 1).
* `rectBoundary_cotKernel`: the boundary integral of ρ over [a, a + 1] × [−h, h] vanishes for
  h > 0; the vertical sides cancel by periodicity.

Not proved in this section: Cauchy's theorem on the cell [n − 1/2, n + 1/2] × [−h, h] for
π cot(πz)(F(z) − F(n)) and for sgn(Im z) F(z) (item D12, in the next section), the cell identity
∮ ρF = 2πi (F(n) − ∫ F) (item D8, in the section after it), the staircase estimates (D9) and the
continuation of Lemma 4.1 itself (D10, D3).
-/

/-- The residual cotangent kernel ρ(z) = π cot(πz) + iπ sgn(Im z) of the proof of Lemma 4.1. -/
def cotKernel (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) +
    Complex.I * (Real.pi : ℂ) * ((Real.sign z.im : ℝ) : ℂ)

/-- The counterclockwise boundary integral of f over the rectangle [a, b] × [c, d], in the form
of `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with corners a + ci and b + di. -/
def rectBoundary (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I))

private lemma re_two_pi_I_mul (z : ℂ) :
    (2 * (Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi * z.im) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * z = ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * z) by
    push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

private lemma norm_exp_two_pi_I (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [Complex.norm_exp, re_two_pi_I_mul]

private lemma norm_exp_neg_two_pi_I (z : ℂ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * z))‖ = Real.exp (2 * Real.pi * z.im) := by
  rw [Complex.norm_exp, Complex.neg_re, re_two_pi_I_mul, neg_neg]

private lemma one_sub_exp_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    1 - Complex.exp (2 * Real.pi * Complex.I * z) ≠ 0 := by
  intro h
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = 1 := by
    rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_exp_two_pi_I] at h1
  have h2 : -(2 * Real.pi * z.im) = 0 := Real.exp_injective (h1.trans Real.exp_zero.symm)
  have h3 : 2 * Real.pi * z.im = 0 := by linarith
  exact hz ((mul_eq_zero.mp h3).resolve_left (by positivity))

private lemma one_sub_exp_neg_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    1 - Complex.exp (-(2 * Real.pi * Complex.I * z)) ≠ 0 := by
  have h := one_sub_exp_ne_zero (z := -z) (by rw [Complex.neg_im]; exact neg_ne_zero.2 hz)
  rwa [mul_neg] at h

private lemma cot_mul_eq {z : ℂ} (hq : 1 - Complex.exp (2 * Real.pi * Complex.I * z) ≠ 0) :
    Complex.cot ((Real.pi : ℂ) * z) *
        (Complex.I * (1 - Complex.exp (2 * Real.pi * Complex.I * z))) =
      Complex.exp (2 * Real.pi * Complex.I * z) + 1 := by
  rw [Complex.cot_pi_eq_exp_ratio]
  exact div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hq)

/-- D11. The kernel is 1-periodic: ρ(z + 1) = ρ(z). -/
theorem cotKernel_add_one (z : ℂ) : cotKernel (z + 1) = cotKernel z := by
  have h : Complex.exp (2 * Real.pi * Complex.I * (z + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [cotKernel, Complex.cot_pi_eq_exp_ratio, h, Complex.add_im, Complex.one_im, add_zero]

/-- D11. On the upper half-plane, ρ(z) = −2πi q/(1 − q) with q = e^(2πiz). -/
theorem cotKernel_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    cotKernel z = -(2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z)) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * z)) := by
  have hq := one_sub_exp_ne_zero hz.ne'
  have hc := cot_mul_eq hq
  rw [cotKernel, Real.sign_of_pos hz, Complex.ofReal_one, eq_div_iff hq]
  linear_combination (-(Real.pi : ℂ) * Complex.I) * hc +
    ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) *
      (1 - Complex.exp (2 * Real.pi * Complex.I * z))) * Complex.I_mul_I

/-- D11. On the lower half-plane, ρ(z) = 2πi q̄/(1 − q̄) with q̄ = e^(−2πiz). -/
theorem cotKernel_of_im_neg {z : ℂ} (hz : z.im < 0) :
    cotKernel z = 2 * Real.pi * Complex.I * Complex.exp (-(2 * Real.pi * Complex.I * z)) /
      (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) := by
  have hc := cot_mul_eq (one_sub_exp_ne_zero hz.ne)
  have hq' := one_sub_exp_neg_ne_zero hz.ne
  have hqq : Complex.exp (2 * Real.pi * Complex.I * z) *
      Complex.exp (-(2 * Real.pi * Complex.I * z)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [cotKernel, Real.sign_of_neg hz, Complex.ofReal_neg, Complex.ofReal_one, eq_div_iff hq']
  linear_combination ((Real.pi : ℂ) * Complex.I *
      Complex.exp (-(2 * Real.pi * Complex.I * z))) * hc +
    ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) *
      (1 - Complex.exp (-(2 * Real.pi * Complex.I * z)))) * Complex.I_mul_I +
    ((Real.pi : ℂ) * Complex.I * Complex.I * Complex.cot ((Real.pi : ℂ) * z) +
      (Real.pi : ℂ) * Complex.I) * hqq

private lemma norm_two_pi_I : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_ratio_le {w : ℂ} (hw : ‖w‖ < 1) : ‖w / (1 - w)‖ ≤ ‖w‖ / (1 - ‖w‖) := by
  have h1 : 1 - ‖w‖ ≤ ‖1 - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rwa [norm_one] at h
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg w) (by linarith) h1

private lemma ratio_exp_add {s t : ℝ} (hst : s + t = 0) :
    Real.exp s / (1 + Real.exp s) = 1 / (Real.exp t + 1) := by
  have h : Real.exp s * Real.exp t = 1 := by rw [← Real.exp_add, hst, Real.exp_zero]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h

private lemma ratio_exp_sub {s t : ℝ} (hst : s + t = 0) (ht : 0 < t) :
    Real.exp s / (1 - Real.exp s) = 1 / (Real.exp t - 1) := by
  have h : Real.exp s * Real.exp t = 1 := by rw [← Real.exp_add, hst, Real.exp_zero]
  have hs : Real.exp s < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have ht' : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  rw [div_eq_div_iff (sub_pos.2 hs).ne' (sub_pos.2 ht').ne']
  linear_combination h

/-- D11. The residual kernel bound |ρ(z)| ≤ 2π/(e^(2π|Im z|) − 1) off the real axis. -/
theorem norm_cotKernel_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖cotKernel z‖ ≤ 2 * Real.pi / (Real.exp (2 * Real.pi * |z.im|) - 1) := by
  have ht : 0 < 2 * Real.pi * |z.im| := mul_pos (by positivity) (abs_pos.2 hz)
  obtain ⟨c, w, hρ, hc, hw⟩ : ∃ c w : ℂ, cotKernel z = c * (w / (1 - w)) ∧
      ‖c‖ = 2 * Real.pi ∧ ‖w‖ = Real.exp (-(2 * Real.pi * |z.im|)) := by
    rcases hz.lt_or_gt with h | h
    · refine ⟨2 * Real.pi * Complex.I, Complex.exp (-(2 * Real.pi * Complex.I * z)), ?_,
        norm_two_pi_I, ?_⟩
      · rw [cotKernel_of_im_neg h]
        ring
      · rw [norm_exp_neg_two_pi_I, abs_of_neg h]
        congr 1
        ring
    · refine ⟨-(2 * Real.pi * Complex.I), Complex.exp (2 * Real.pi * Complex.I * z), ?_,
        by rw [norm_neg, norm_two_pi_I], ?_⟩
      · rw [cotKernel_of_im_pos h]
        ring
      · rw [norm_exp_two_pi_I, abs_of_pos h]
  have hw1 : ‖w‖ < 1 := by
    rw [hw]
    exact Real.exp_lt_one_iff.2 (by linarith)
  rw [hρ, norm_mul, hc]
  calc 2 * Real.pi * ‖w / (1 - w)‖ ≤ 2 * Real.pi * (‖w‖ / (1 - ‖w‖)) :=
        mul_le_mul_of_nonneg_left (norm_ratio_le hw1) (by positivity)
    _ = 2 * Real.pi / (Real.exp (2 * Real.pi * |z.im|) - 1) := by
        rw [hw, ratio_exp_sub (s := -(2 * Real.pi * |z.im|)) (by ring) ht, mul_one_div]

private lemma exp_half_line (n : ℤ) (y : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2 + y * Complex.I)) =
      -((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2 + y * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) +
        ((Real.pi : ℂ) * Complex.I + ((-(2 * Real.pi * y) : ℝ) : ℂ)) := by
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_sq
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  ring

private lemma exp_neg_half_line (n : ℤ) (y : ℝ) :
    Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2 + y * Complex.I))) =
      -((Real.exp (2 * Real.pi * y) : ℝ) : ℂ) := by
  have h : -(2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2 + y * Complex.I)) =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        (-((Real.pi : ℂ) * Complex.I) + ((2 * Real.pi * y : ℝ) : ℂ)) := by
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * (y : ℂ))) * Complex.I_sq
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_neg_pi_mul_I, ← Complex.ofReal_exp]
  ring

private lemma norm_mul_neg_ratio {c : ℂ} (hc : ‖c‖ = 2 * Real.pi) {r : ℝ} (hr : 0 ≤ r) :
    ‖c * -(r : ℂ) / (1 - -(r : ℂ))‖ = 2 * Real.pi * (r / (1 + r)) := by
  rw [mul_div_assoc, norm_mul, hc, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hr,
    show (1 : ℂ) - -(r : ℂ) = ((1 + r : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + r)]

/-- D11. On the half-integer vertical lines, |ρ(n + 1/2 + iy)| ≤ 2π/(e^(2π|y|) + 1). -/
theorem norm_cotKernel_half_le (n : ℤ) (y : ℝ) :
    ‖cotKernel ((n : ℂ) + 1 / 2 + y * Complex.I)‖ ≤
      2 * Real.pi / (Real.exp (2 * Real.pi * |y|) + 1) := by
  have hz : ((n : ℂ) + 1 / 2 + y * Complex.I).im = y := by simp
  rcases lt_trichotomy y 0 with h | rfl | h
  · apply le_of_eq
    rw [cotKernel_of_im_neg (by rw [hz]; exact h), exp_neg_half_line,
      norm_mul_neg_ratio norm_two_pi_I (Real.exp_pos _).le,
      ratio_exp_add (s := 2 * Real.pi * y) (t := 2 * Real.pi * |y|)
        (by rw [abs_of_neg h]; ring), mul_one_div]
  · have h0 : cotKernel ((n : ℂ) + 1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      rw [cotKernel, Complex.cot_pi_eq_exp_ratio, exp_half_line, hz, Real.sign_zero]
      simp
    rw [h0, norm_zero]
    positivity
  · apply le_of_eq
    rw [cotKernel_of_im_pos (by rw [hz]; exact h), exp_half_line,
      ← neg_mul (2 * (Real.pi : ℂ) * Complex.I),
      norm_mul_neg_ratio (c := -(2 * (Real.pi : ℂ) * Complex.I))
        (by rw [norm_neg, norm_two_pi_I]) (Real.exp_pos _).le,
      ratio_exp_add (s := -(2 * Real.pi * y)) (t := 2 * Real.pi * |y|)
        (by rw [abs_of_pos h]; ring), mul_one_div]

private lemma slit_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  have h := Complex.mem_slitPlane_of_norm_lt_one (z := -w) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h

/-- log(1 − e^(2πiz)) is a primitive of ρ along each horizontal line in the upper half-plane. -/
private lemma hasDerivAt_upperPrimitive {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.log
        (1 - Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + y * Complex.I))))
      (cotKernel ((x : ℂ) + y * Complex.I)) x := by
  have him : ((x : ℂ) + y * Complex.I).im = y := by simp
  have hlt : ‖Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I))‖ < 1 := by
    rw [norm_exp_two_pi_I, him]
    have hp : 0 < 2 * Real.pi * y := mul_pos (by positivity) hy
    exact Real.exp_lt_one_iff.2 (by linarith)
  have h := ((((hasDerivAt_id' ((x : ℂ))).add_const ((y : ℂ) * Complex.I)).const_mul
    (2 * (Real.pi : ℂ) * Complex.I)).cexp.const_sub 1).clog (slit_of_norm_lt_one hlt)
  refine h.comp_ofReal.congr_deriv ?_
  rw [cotKernel_of_im_pos (by rw [him]; exact hy)]
  ring

/-- log(1 − e^(−2πiz)) is a primitive of ρ along each horizontal line in the lower half-plane. -/
private lemma hasDerivAt_lowerPrimitive {y : ℝ} (hy : y < 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.log
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * ((t : ℂ) + y * Complex.I)))))
      (cotKernel ((x : ℂ) + y * Complex.I)) x := by
  have him : ((x : ℂ) + y * Complex.I).im = y := by simp
  have hlt : ‖Complex.exp (-(2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I)))‖ < 1 := by
    rw [norm_exp_neg_two_pi_I, him]
    exact Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg (by positivity) hy)
  have h := (((((hasDerivAt_id' ((x : ℂ))).add_const ((y : ℂ) * Complex.I)).const_mul
    (2 * (Real.pi : ℂ) * Complex.I)).fun_neg).cexp.const_sub 1).clog (slit_of_norm_lt_one hlt)
  refine h.comp_ofReal.congr_deriv ?_
  rw [cotKernel_of_im_neg (by rw [him]; exact hy)]
  ring

/-- D11. Above the real axis ρ integrates to zero over a period: ∫ from a to a + 1 of ρ(x + iy)
dx = 0 for y > 0. -/
theorem integral_cotKernel_upper {y : ℝ} (hy : 0 < y) (a : ℝ) :
    ∫ x in a..a + 1, cotKernel ((x : ℂ) + y * Complex.I) = 0 := by
  have him : ∀ x : ℝ, ((x : ℂ) + y * Complex.I).im = y := fun x => by simp
  have hcont : Continuous (fun x : ℝ => cotKernel ((x : ℂ) + y * Complex.I)) := by
    have heq : (fun x : ℝ => cotKernel ((x : ℂ) + y * Complex.I)) = fun x : ℝ =>
        -(2 * Real.pi * Complex.I *
            Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I))) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I))) :=
      funext fun x => cotKernel_of_im_pos (by rw [him]; exact hy)
    rw [heq]
    exact Continuous.div₀ (by fun_prop) (by fun_prop)
      fun x => one_sub_exp_ne_zero (by rw [him]; exact hy.ne')
  have hp : Complex.exp (2 * Real.pi * Complex.I * (((a + 1 : ℝ) : ℂ) + y * Complex.I)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) + y * Complex.I)) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((a + 1 : ℝ) : ℂ) + y * Complex.I) =
        2 * Real.pi * Complex.I * ((a : ℂ) + y * Complex.I) + 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_upperPrimitive hy x) (hcont.intervalIntegrable a (a + 1))]
  simp only [hp, sub_self]

/-- D11. Below the real axis ρ integrates to zero over a period: ∫ from a to a + 1 of ρ(x + iy)
dx = 0 for y < 0. -/
theorem integral_cotKernel_lower {y : ℝ} (hy : y < 0) (a : ℝ) :
    ∫ x in a..a + 1, cotKernel ((x : ℂ) + y * Complex.I) = 0 := by
  have him : ∀ x : ℝ, ((x : ℂ) + y * Complex.I).im = y := fun x => by simp
  have hcont : Continuous (fun x : ℝ => cotKernel ((x : ℂ) + y * Complex.I)) := by
    have heq : (fun x : ℝ => cotKernel ((x : ℂ) + y * Complex.I)) = fun x : ℝ =>
        2 * Real.pi * Complex.I *
            Complex.exp (-(2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I))) /
          (1 - Complex.exp (-(2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I)))) :=
      funext fun x => cotKernel_of_im_neg (by rw [him]; exact hy)
    rw [heq]
    exact Continuous.div₀ (by fun_prop) (by fun_prop)
      fun x => one_sub_exp_neg_ne_zero (by rw [him]; exact hy.ne)
  have hp : Complex.exp (-(2 * Real.pi * Complex.I * (((a + 1 : ℝ) : ℂ) + y * Complex.I))) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℂ) + y * Complex.I))) := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (((a + 1 : ℝ) : ℂ) + y * Complex.I)) =
        -(2 * Real.pi * Complex.I * ((a : ℂ) + y * Complex.I)) - 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_lowerPrimitive hy x) (hcont.intervalIntegrable a (a + 1))]
  simp only [hp, sub_self]

/-- D11. ∮ ρ = 0 over the rectangle [a, a + 1] × [−h, h] for h > 0: the horizontal sides vanish
by `integral_cotKernel_upper` and `integral_cotKernel_lower`, the vertical sides cancel by
periodicity. -/
theorem rectBoundary_cotKernel {a b h : ℝ} (hab : b = a + 1) (hh : 0 < h) :
    rectBoundary cotKernel a b (-h) h = 0 := by
  subst hab
  have hv : (∫ y : ℝ in (-h)..h, cotKernel (((a + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (-h)..h, cotKernel ((a : ℂ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    show cotKernel (((a + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      cotKernel ((a : ℂ) + (y : ℂ) * Complex.I)
    rw [show ((a + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I = ((a : ℂ) + (y : ℂ) * Complex.I) + 1 by
      push_cast; ring, cotKernel_add_one]
  rw [rectBoundary, hv, integral_cotKernel_lower (by linarith : -h < 0) a,
    integral_cotKernel_upper hh a]
  simp

/-!
# D12 · Cauchy's theorem on the cotangent cell (Lemma 4.1, contour step)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. Around each cell
[n − 1/2, n + 1/2] × [−h, h] the paper integrates π cot(πz) F(z) and splits off the constants ∓iπ
on the two half-cells; the residue at n and Cauchy's theorem on the halves give the cell identity.
This section proves the two Cauchy statements that identity needs, for F complex differentiable
on the closed cell (in Lean: `DifferentiableOn ℂ F` on `[[n − 1/2, n + 1/2]] ×ℂ [[−h, h]]`).

Proved here (unconditional):

* `rectBoundary_cot_sub`: for an integer n and h > 0, the boundary integral of
  π cot(πz)(F(z) − F(n)) over the cell vanishes. The singularity at n is removable: the function
  agrees off n with π cos(πz) · (dslope F n z)/(dslope sin(π·) n z), which is continuous on the
  closed cell (the denominator is π cos(πn) ≠ 0 at n, and sin(πz) has no other zero there) and
  complex differentiable off n, so Mathlib's
  `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` applies with the
  exceptional set {n}. The four sides avoid n, so the two integrands agree on them.
* `rectBoundary_sign_mul`: for any a, b, h > 0 and F differentiable on [[a, b]] × [[−h, h]], the
  boundary integral of sgn(Im z) F(z) equals −2 ∫ from a to b of F, by Cauchy's theorem on
  [[a, b]] × [0, h] and [[a, b]] × [−h, 0].
* Helpers for the vertical sides, where sgn(Im z) jumps: `intervalIntegrable_sign_mul`
  (y ↦ sgn(y) g(y) is interval integrable whenever g is) and `integral_sign_mul`
  (∫ from −h to h of sgn(y) g(y) dy = ∫ from 0 to h of g − ∫ from −h to 0 of g); and
  `rectBoundary_congr` (boundary integrals of functions that agree on the four sides are equal).

Not proved here: the assembled cell identity 2πi (F(n) − ∫ F) = ∮ ρF with
ρ(z) = π cot(πz) + iπ sgn(Im z) (item D8, proved in the next section by combining this section
with D11 through linearity of the boundary integral), the staircase estimates (D9), the
telescoped continuation (D10) and Lemma 4.1 itself (D3).
-/

/-- D12. Boundary integrals of functions that agree on the four sides of the rectangle are
equal. -/
theorem rectBoundary_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hc : ∀ x : ℝ, f ((x : ℂ) + (c : ℂ) * Complex.I) = g ((x : ℂ) + (c : ℂ) * Complex.I))
    (hd : ∀ x : ℝ, f ((x : ℂ) + (d : ℂ) * Complex.I) = g ((x : ℂ) + (d : ℂ) * Complex.I))
    (hb : ∀ y : ℝ, f ((b : ℂ) + (y : ℂ) * Complex.I) = g ((b : ℂ) + (y : ℂ) * Complex.I))
    (ha : ∀ y : ℝ, f ((a : ℂ) + (y : ℂ) * Complex.I) = g ((a : ℂ) + (y : ℂ) * Complex.I)) :
    rectBoundary f a b c d = rectBoundary g a b c d := by
  simp only [rectBoundary, hc, hd, ha, hb]

private lemma measurable_realSign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r
    rw [Real.sign]
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_realSign_le_one (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> norm_num

/-- D12. sgn(y) g(y) is interval integrable whenever g is. -/
theorem intervalIntegrable_sign_mul {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun y : ℝ => ((Real.sign y : ℝ) : ℂ) * g y) volume a b := by
  refine hg.mono_fun ((Complex.measurable_ofReal.comp measurable_realSign).aestronglyMeasurable.fun_mul
    hg.def'.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  show ‖((Real.sign y : ℝ) : ℂ) * g y‖ ≤ ‖g y‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |Real.sign y| * ‖g y‖ ≤ 1 * ‖g y‖ :=
        mul_le_mul_of_nonneg_right (abs_realSign_le_one y) (norm_nonneg _)
    _ = ‖g y‖ := one_mul _

/-- D12. Splitting a vertical side at the real axis:
∫ from −h to h of sgn(y) g(y) dy = ∫ from 0 to h of g − ∫ from −h to 0 of g. -/
theorem integral_sign_mul {g : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (hg : IntervalIntegrable g volume (-h) h) :
    ∫ y in (-h)..h, ((Real.sign y : ℝ) : ℂ) * g y =
      (∫ y in (0 : ℝ)..h, g y) - ∫ y in (-h)..0, g y := by
  have h0 : (0 : ℝ) ∈ Set.uIcc (-h) h := Set.mem_uIcc.2 (Or.inl ⟨by linarith, hh.le⟩)
  have hi := intervalIntegrable_sign_mul hg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (Set.uIcc_subset_uIcc_left h0)) (hi.mono_set (Set.uIcc_subset_uIcc_right h0))]
  have hpos : ∫ y in (0 : ℝ)..h, ((Real.sign y : ℝ) : ℂ) * g y = ∫ y in (0 : ℝ)..h, g y := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
    rw [Set.uIoc_of_le hh.le] at hy
    simp only [Real.sign_of_pos hy.1, Complex.ofReal_one, one_mul]
  have hneg : ∫ y in (-h)..0, ((Real.sign y : ℝ) : ℂ) * g y = ∫ y in (-h)..0, -g y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with y hy0 hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    simp only [Real.sign_of_neg (lt_of_le_of_ne hy.2 hy0), Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul]
  rw [hpos, hneg, intervalIntegral.integral_neg]
  ring

/-- D12. The boundary integral of sgn(Im z) F(z) over [[a, b]] × [−h, h] is −2 ∫ from a to b of F,
for F complex differentiable on the closed rectangle (Cauchy's theorem on the two halves). -/
theorem rectBoundary_sign_mul {a b h : ℝ} (hh : 0 < h) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Set.uIcc a b ×ℂ Set.uIcc (-h) h)) :
    rectBoundary (fun z => ((Real.sign z.im : ℝ) : ℂ) * F z) a b (-h) h =
      -2 * ∫ x in a..b, F x := by
  have him : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by simp
  have h0 : (0 : ℝ) ∈ Set.uIcc (-h) h := Set.mem_uIcc.2 (Or.inl ⟨by linarith, hh.le⟩)
  have hU : (∫ x : ℝ in a..b, F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, F ((x : ℂ) + (h : ℂ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (0 : ℝ)..h, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (0 : ℝ)..h, F ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, 0⟩ ⟨b, h⟩
      (hF.mono fun z hz => Complex.mem_reProdIm.2 ⟨(Complex.mem_reProdIm.1 hz).1,
        Set.uIcc_subset_uIcc_right h0 (Complex.mem_reProdIm.1 hz).2⟩)
  have hL : (∫ x : ℝ in a..b, F ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-h)..0, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-h)..0, F ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, -h⟩ ⟨b, 0⟩
      (hF.mono fun z hz => Complex.mem_reProdIm.2 ⟨(Complex.mem_reProdIm.1 hz).1,
        Set.uIcc_subset_uIcc_left h0 (Complex.mem_reProdIm.1 hz).2⟩)
  have hvert : ∀ x ∈ Set.uIcc a b,
      IntervalIntegrable (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) volume (-h) h := by
    intro x hx
    have hmaps : Set.MapsTo (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (Set.uIcc (-h) h)
        (Set.uIcc a b ×ℂ Set.uIcc (-h) h) := fun y hy =>
      Complex.mem_reProdIm.2 ⟨by simpa using hx, by simpa using hy⟩
    have hc : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    exact (hF.continuousOn.comp hc.continuousOn hmaps).intervalIntegrable
  have hsn : ((Real.sign (-h) : ℝ) : ℂ) = -1 := by
    rw [Real.sign_of_neg (neg_lt_zero.2 hh), Complex.ofReal_neg, Complex.ofReal_one]
  have hsp : ((Real.sign h : ℝ) : ℂ) = 1 := by rw [Real.sign_of_pos hh, Complex.ofReal_one]
  have e0 : ∀ x : ℝ, (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = x := fun x => by simp
  simp only [e0, smul_eq_mul] at hU hL
  simp only [rectBoundary, him, hsn, hsp, neg_one_mul, one_mul, intervalIntegral.integral_neg,
    smul_eq_mul]
  rw [integral_sign_mul hh (hvert b Set.right_mem_uIcc),
    integral_sign_mul hh (hvert a Set.left_mem_uIcc)]
  linear_combination hU - hL

/-- An interior point of a closed rectangle has the rectangle as a neighbourhood. -/
private lemma rect_mem_nhds {a b c d : ℝ} {z : ℂ}
    (hz : z ∈ Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min c d) (max c d)) :
    Set.uIcc a b ×ℂ Set.uIcc c d ∈ nhds z :=
  Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)
    (Set.inter_subset_inter (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (Set.preimage_mono Set.Ioo_subset_Icc_self))

private lemma sin_pi_intCast (n : ℤ) : Complex.sin ((Real.pi : ℂ) * n) = 0 := by
  rw [mul_comm]
  exact Complex.sin_int_mul_pi n

/-- On the cell, sin(πz) vanishes only at its centre n. -/
private lemma sin_pi_ne_zero_of_re_mem {n : ℤ} {z : ℂ}
    (hre : z.re ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) (hz : z ≠ n) :
    Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hzk : z = k := mul_left_cancel₀ hpi (by rw [hk]; ring)
  have hab : (n : ℝ) - 1 / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  rw [Set.uIcc_of_le hab, Set.mem_Icc, hzk, Complex.intCast_re] at hre
  have h1 : ((k : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [hre.2]
  have h2 : ((n - 1 : ℤ) : ℝ) < ((k : ℤ) : ℝ) := by push_cast; linarith [hre.1]
  have h3 := Int.cast_lt.mp h1
  have h4 := Int.cast_lt.mp h2
  have hkn : k = n := by omega
  exact hz (by rw [hzk, hkn])

/-- π cos(πz) times the quotient of the difference quotients at c of F and of sin(π·); off an
integer c this is π cot(πz)(F(z) − F(c)), and it removes the singularity at c. -/
private def cotQuot (F : ℂ → ℂ) (c : ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) * dslope F c z /
    dslope (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) c z

private lemma cotQuot_eq {F : ℂ → ℂ} {n : ℤ} {z : ℂ} (hz : z ≠ n) :
    cotQuot F n z = (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * (F z - F n) := by
  have hzn : z - n ≠ 0 := sub_ne_zero.2 hz
  have h1 : (z - n) * dslope F (n : ℂ) z = F z - F n := by
    simpa only [smul_eq_mul] using sub_smul_dslope F (n : ℂ) z
  have h2 : (z - n) * dslope (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ) z =
      Complex.sin ((Real.pi : ℂ) * z) := by
    have h := sub_smul_dslope (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ) z
    simp only [smul_eq_mul] at h
    rw [h, sin_pi_intCast, sub_zero]
  rw [cotQuot, Complex.cot_eq_cos_div_sin, ← h1, ← h2]
  generalize dslope F (n : ℂ) z = D1
  generalize dslope (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ) z = D2
  have e : (Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * z) / ((z - n) * D2)) * ((z - n) * D1) =
      (z - n) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) * D1) / ((z - n) * D2) := by
    ring
  rw [e, mul_div_mul_left _ _ hzn]

/-- D12. For an integer n, h > 0 and F complex differentiable on the closed cell
[n − 1/2, n + 1/2] × [−h, h], the boundary integral of π cot(πz)(F(z) − F(n)) over the cell
vanishes: the singularity at n is removable. -/
theorem rectBoundary_cot_sub (n : ℤ) {h : ℝ} (hh : 0 < h) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F
      (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h)) :
    rectBoundary (fun z => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * (F z - F n))
      ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (-h) h = 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hab : (n : ℝ) - 1 / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  have hhh : -h ≤ h := by linarith
  have hRn : Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h ∈ nhds (n : ℂ) := by
    apply rect_mem_nhds
    rw [Complex.mem_reProdIm, Complex.intCast_re, Complex.intCast_im, min_eq_left hab,
      max_eq_right hab, min_eq_left hhh, max_eq_right hhh]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hFn : DifferentiableAt ℂ F n := hF.differentiableAt hRn
  have hSd : ∀ w : ℂ, HasDerivAt (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w))
      (Complex.cos ((Real.pi : ℂ) * w) * (Real.pi : ℂ)) w := fun w => by
    simpa only [mul_one] using ((hasDerivAt_id' w).const_mul (Real.pi : ℂ)).csin
  have hcos : Complex.cos ((Real.pi : ℂ) * n) ≠ 0 := by
    intro h0
    have h1 := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * n)
    rw [sin_pi_intCast, h0] at h1
    norm_num at h1
  have hden : ∀ z ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h,
      dslope (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ) z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z (n : ℂ) with rfl | hzn
    · rw [dslope_same, (hSd _).deriv]
      exact mul_ne_zero hcos hpi
    · rw [dslope_of_ne _ hzn, slope_def_field]
      simp only [sin_pi_intCast, sub_zero]
      exact div_ne_zero (sin_pi_ne_zero_of_re_mem (Complex.mem_reProdIm.1 hz).1 hzn)
        (sub_ne_zero.2 hzn)
  have hcont : ContinuousOn (cotQuot F n)
      (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h) := by
    have h1 : ContinuousOn (dslope F (n : ℂ))
        (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h) :=
      (continuousOn_dslope hRn).2 ⟨hF.continuousOn, hFn⟩
    have h2 : ContinuousOn (dslope (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ))
        (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h) :=
      (continuousOn_dslope hRn).2
        ⟨(by fun_prop : Continuous fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)).continuousOn,
          (hSd (n : ℂ)).differentiableAt⟩
    have h3 : ContinuousOn (fun z : ℂ => (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z))
        (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h) :=
      (by fun_prop : Continuous fun z : ℂ =>
        (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z)).continuousOn
    exact (h3.fun_mul h1).div₀ h2 hden
  have hdiff : ∀ x ∈ Set.Ioo (min ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))
      (max ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) ×ℂ Set.Ioo (min (-h) h) (max (-h) h) \
        {(n : ℂ)}, DifferentiableAt ℂ (cotQuot F n) x := by
    intro x hx
    have hxR := rect_mem_nhds hx.1
    have hxn : x ≠ (n : ℂ) := fun e => hx.2 (Set.mem_singleton_iff.2 e)
    have h1 : DifferentiableAt ℂ (dslope F (n : ℂ)) x :=
      (differentiableAt_dslope_of_ne hxn).2 (hF.differentiableAt hxR)
    have h2 : DifferentiableAt ℂ (dslope (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) (n : ℂ))
        x := (differentiableAt_dslope_of_ne hxn).2 (hSd x).differentiableAt
    have h3 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z))
        x := by fun_prop
    exact (h3.fun_mul h1).fun_div h2 (hden x (mem_of_mem_nhds hxR))
  have hkey : rectBoundary (cotQuot F n) ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (-h) h = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (cotQuot F n)
      ⟨(n : ℝ) - 1 / 2, -h⟩ ⟨(n : ℝ) + 1 / 2, h⟩ {(n : ℂ)} (Set.countable_singleton _) hcont hdiff
  have hne_im : ∀ x y : ℝ, y ≠ 0 → (x : ℂ) + (y : ℂ) * Complex.I ≠ n := fun x y hy e =>
    hy (by simpa using congrArg Complex.im e)
  have hne_re : ∀ x y : ℝ, x ≠ n → (x : ℂ) + (y : ℂ) * Complex.I ≠ n := fun x y hx e =>
    hx (by simpa using congrArg Complex.re e)
  refine Eq.trans ?_ hkey
  apply rectBoundary_congr
  · intro x
    exact (cotQuot_eq (hne_im x (-h) (neg_ne_zero.2 hh.ne'))).symm
  · intro x
    exact (cotQuot_eq (hne_im x h hh.ne')).symm
  · intro y
    exact (cotQuot_eq (hne_re _ y (by intro e; linarith))).symm
  · intro y
    exact (cotQuot_eq (hne_re _ y (by intro e; linarith))).symm

/-!
# D8 · The cotangent cell identity (Lemma 4.1, contour step)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. For each integer n the paper integrates
ρF, with ρ(z) = π cot(πz) + iπ sgn(Im z), around the cell [n − 1/2, n + 1/2] × [−h, h] and reads
off 2πi (F(n) − ∫ from n − 1/2 to n + 1/2 of F): the residue of π cot(πz) F at n is F(n), the
constants ∓iπ contribute −2πi ∫ F by Cauchy's theorem on the two half-cells, and ∮ ρ = 0.

Proved here (unconditional):

* `rectBoundary_cotKernel_mul`: for an integer n, h > 0 and F complex differentiable on the closed
  cell R = [n − 1/2, n + 1/2] × [−h, h], the counterclockwise boundary integral of ρF over R is
  2πi (F(n) − ∫ from n − 1/2 to n + 1/2 of F). The proof writes
  ρF = π cot(πz)(F − F(n)) + iπ sgn(Im z)(F − F(n)) + F(n) ρ, checks that each of the three pieces
  is interval integrable along each of the four sides (π cot(πz) is continuous there because the
  sides avoid the integers; sgn(Im z) is constant on the horizontal sides and is handled by
  `intervalIntegrable_sign_mul` on the vertical ones), and then applies `rectBoundary_cot_sub`,
  `rectBoundary_sign_mul` (with F − F(n)) and `rectBoundary_cotKernel` (D11, D12).
* `cotKernel_cell_quadrature`: the same identity solved for the node value,
  F(n) = ∫ from n − 1/2 to n + 1/2 of F + (2πi)⁻¹ ∮ ρF.

The paper assumes F holomorphic on a neighbourhood of R; the Lean hypothesis (complex
differentiability on the closed rectangle) is weaker, so the Lean statement is at least as strong.
The two kernel bounds stated with the identity, |ρ(x + iy)| ≤ 2π/(e^(2π|y|) − 1) for y ≠ 0 and
|ρ| ≤ 2π/(e^(2π|y|) + 1) on the half-integer lines, are `norm_cotKernel_le` and
`norm_cotKernel_half_le` (D11).

Not proved here: the staircase estimates for F_s(z) = p′(z) A(p(z)) e^(−s p(z)) with
p(z) = a z^(2/3) (item D9), the telescoped continuation (D10) and Lemma 4.1 itself (D3).
-/

/-- Interval integrability of f along the four sides of the rectangle [a, b] × [c, d], in the
parametrisations used by `rectBoundary`. -/
private def SideIntegrable (f : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b ∧
    IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d ∧
    IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d

private lemma integral_lin {f g k : ℝ → ℂ} {a b : ℝ} (α β : ℂ)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hk : IntervalIntegrable k volume a b) :
    ∫ x in a..b, (f x + α * g x + β * k x) =
      (∫ x in a..b, f x) + α * (∫ x in a..b, g x) + β * ∫ x in a..b, k x := by
  rw [intervalIntegral.integral_add (hf.add (hg.const_mul α)) (hk.const_mul β),
    intervalIntegral.integral_add hf (hg.const_mul α)]
  simp only [intervalIntegral.integral_const_mul]

/-- Linearity of the boundary integral for functions integrable along the four sides. -/
private lemma rectBoundary_lin {f g k : ℂ → ℂ} {a b c d : ℝ} (α β : ℂ)
    (hf : SideIntegrable f a b c d) (hg : SideIntegrable g a b c d)
    (hk : SideIntegrable k a b c d) :
    rectBoundary (fun z => f z + α * g z + β * k z) a b c d =
      rectBoundary f a b c d + α * rectBoundary g a b c d + β * rectBoundary k a b c d := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hg
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
  simp only [rectBoundary]
  rw [integral_lin α β hf1 hg1 hk1, integral_lin α β hf2 hg2 hk2, integral_lin α β hf3 hg3 hk3,
    integral_lin α β hf4 hg4 hk4]
  simp only [smul_eq_mul]
  ring

/-- Along a path in the closed cell about n that avoids n, π cot(πz) is continuous. -/
private lemma continuousOn_cot_path {n : ℤ} {γ : ℝ → ℂ} (hγ : Continuous γ) {S : Set ℝ}
    (hre : ∀ u ∈ S, (γ u).re ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))
    (hne : ∀ u ∈ S, γ u ≠ n) :
    ContinuousOn (fun u => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * γ u)) S := by
  have hs : ∀ u ∈ S, Complex.sin ((Real.pi : ℂ) * γ u) ≠ 0 := fun u hu =>
    sin_pi_ne_zero_of_re_mem (hre u hu) (hne u hu)
  have h1 : ContinuousOn (fun u => Complex.cos ((Real.pi : ℂ) * γ u)) S :=
    (by fun_prop : Continuous fun u => Complex.cos ((Real.pi : ℂ) * γ u)).continuousOn
  have h2 : ContinuousOn (fun u => Complex.sin ((Real.pi : ℂ) * γ u)) S :=
    (by fun_prop : Continuous fun u => Complex.sin ((Real.pi : ℂ) * γ u)).continuousOn
  have h3 : ContinuousOn (fun u => (Real.pi : ℂ) *
      (Complex.cos ((Real.pi : ℂ) * γ u) / Complex.sin ((Real.pi : ℂ) * γ u))) S :=
    continuousOn_const.fun_mul (h1.div₀ h2 hs)
  refine h3.congr fun u _ => ?_
  simp only [Complex.cot_eq_cos_div_sin]

/-- π cot(πz)(F(z) − F(n)) is interval integrable along a path in the cell that avoids n. -/
private lemma intervalIntegrable_cot_sub_path {n : ℤ} {R : Set ℂ} {F : ℂ → ℂ}
    (hF : ContinuousOn F R) {γ : ℝ → ℂ} (hγ : Continuous γ) {s t : ℝ}
    (hmaps : Set.MapsTo γ (Set.uIcc s t) R)
    (hre : ∀ u ∈ Set.uIcc s t, (γ u).re ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))
    (hne : ∀ u ∈ Set.uIcc s t, γ u ≠ n) :
    IntervalIntegrable
      (fun u => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * γ u) * (F (γ u) - F n))
      volume s t := by
  have h1 := continuousOn_cot_path hγ hre hne
  have h2 : ContinuousOn (fun u => F (γ u) - F n) (Set.uIcc s t) :=
    (hF.comp hγ.continuousOn hmaps).fun_sub continuousOn_const
  exact (h1.fun_mul h2).intervalIntegrable

/-- ρ is interval integrable along a path in the cell that avoids n, provided the sign of the
imaginary part is. -/
private lemma intervalIntegrable_cotKernel_path {n : ℤ} {γ : ℝ → ℂ} (hγ : Continuous γ)
    {s t : ℝ}
    (hre : ∀ u ∈ Set.uIcc s t, (γ u).re ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))
    (hne : ∀ u ∈ Set.uIcc s t, γ u ≠ n)
    (hsign : IntervalIntegrable (fun u => ((Real.sign (γ u).im : ℝ) : ℂ)) volume s t) :
    IntervalIntegrable (fun u => cotKernel (γ u)) volume s t := by
  have h := (continuousOn_cot_path hγ hre hne).intervalIntegrable.add
    (hsign.const_mul (Complex.I * (Real.pi : ℂ)))
  simp only [cotKernel]
  exact h

private lemma intervalIntegrable_sign_horizontal (c s t : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((Real.sign ((x : ℂ) + (c : ℂ) * Complex.I).im : ℝ) : ℂ))
      volume s t := by
  have him : ∀ x : ℝ, ((x : ℂ) + (c : ℂ) * Complex.I).im = c := fun x => by simp
  simp only [him]
  exact intervalIntegrable_const

private lemma intervalIntegrable_sign_vertical (x s t : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((Real.sign ((x : ℂ) + (y : ℂ) * Complex.I).im : ℝ) : ℂ))
      volume s t := by
  have him : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun y => by simp
  simp only [him]
  simpa only [mul_one] using
    intervalIntegrable_sign_mul (g := fun _ : ℝ => (1 : ℂ)) (a := s) (b := t)
      intervalIntegrable_const

private lemma intervalIntegrable_sign_sub_horizontal {R : Set ℂ} {F : ℂ → ℂ}
    (hF : ContinuousOn F R) {c s t : ℝ}
    (hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) (Set.uIcc s t) R) (w : ℂ) :
    IntervalIntegrable (fun x : ℝ => ((Real.sign ((x : ℂ) + (c : ℂ) * Complex.I).im : ℝ) : ℂ) *
      (F ((x : ℂ) + (c : ℂ) * Complex.I) - w)) volume s t := by
  have him : ∀ x : ℝ, ((x : ℂ) + (c : ℂ) * Complex.I).im = c := fun x => by simp
  have h2 : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (c : ℂ) * Complex.I) - w) (Set.uIcc s t) :=
    (hF.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I).continuousOn
      hmaps).fun_sub continuousOn_const
  simp only [him]
  exact h2.intervalIntegrable.const_mul _

private lemma intervalIntegrable_sign_sub_vertical {R : Set ℂ} {F : ℂ → ℂ}
    (hF : ContinuousOn F R) {x s t : ℝ}
    (hmaps : Set.MapsTo (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (Set.uIcc s t) R) (w : ℂ) :
    IntervalIntegrable (fun y : ℝ => ((Real.sign ((x : ℂ) + (y : ℂ) * Complex.I).im : ℝ) : ℂ) *
      (F ((x : ℂ) + (y : ℂ) * Complex.I) - w)) volume s t := by
  have him : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun y => by simp
  have h2 : ContinuousOn (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I) - w) (Set.uIcc s t) :=
    (hF.comp (by fun_prop : Continuous fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I).continuousOn
      hmaps).fun_sub continuousOn_const
  simp only [him]
  exact intervalIntegrable_sign_mul h2.intervalIntegrable

/-- D8. The cotangent cell identity: for an integer n, h > 0 and F complex differentiable on the
closed cell [n − 1/2, n + 1/2] × [−h, h], the counterclockwise boundary integral of ρF over the
cell, with ρ(z) = π cot(πz) + iπ sgn(Im z), equals 2πi (F(n) − ∫ from n − 1/2 to n + 1/2 of F). -/
theorem rectBoundary_cotKernel_mul (n : ℤ) {h : ℝ} (hh : 0 < h) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F
      (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h)) :
    rectBoundary (fun z => cotKernel z * F z) ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (-h) h =
      2 * Real.pi * Complex.I *
        (F n - ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), F x) := by
  have hFc := hF.continuousOn
  have hhn : -h ≠ 0 := neg_ne_zero.2 hh.ne'
  have hA : (n : ℝ) - 1 / 2 ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := Set.left_mem_uIcc
  have hB : (n : ℝ) + 1 / 2 ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := Set.right_mem_uIcc
  have hAn : (n : ℝ) - 1 / 2 ≠ n := by intro e; linarith
  have hBn : (n : ℝ) + 1 / 2 ≠ n := by intro e; linarith
  have hmh : -h ∈ Set.uIcc (-h) h := Set.left_mem_uIcc
  have hph : h ∈ Set.uIcc (-h) h := Set.right_mem_uIcc
  have h0 : (0 : ℝ) ∈ Set.uIcc (-h) h := Set.mem_uIcc.2 (Or.inl ⟨by linarith, hh.le⟩)
  have hHmaps : ∀ c ∈ Set.uIcc (-h) h,
      Set.MapsTo (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I)
        (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))
        (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h) := fun c hc x hx =>
    Complex.mem_reProdIm.2 ⟨by simpa using hx, by simpa using hc⟩
  have hVmaps : ∀ x ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
      Set.MapsTo (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (Set.uIcc (-h) h)
        (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h) := fun x hx y hy =>
    Complex.mem_reProdIm.2 ⟨by simpa using hx, by simpa using hy⟩
  have hreH : ∀ c : ℝ, ∀ u ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
      ((u : ℂ) + (c : ℂ) * Complex.I).re ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
    fun c u hu => by simpa using hu
  have hreV : ∀ x ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), ∀ y : ℝ,
      ((x : ℂ) + (y : ℂ) * Complex.I).re ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
    fun x hx y => by simpa using hx
  have hneH : ∀ c : ℝ, c ≠ 0 → ∀ u : ℝ, (u : ℂ) + (c : ℂ) * Complex.I ≠ n := fun c hc u e =>
    hc (by simpa using congrArg Complex.im e)
  have hneV : ∀ x : ℝ, x ≠ n → ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ n := fun x hx y e =>
    hx (by simpa using congrArg Complex.re e)
  -- the three pieces of ρF are integrable along the four sides
  have hP1 : SideIntegrable
      (fun z => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * (F z - F n))
      ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (-h) h := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact intervalIntegrable_cot_sub_path hFc (by fun_prop) (hHmaps _ hmh)
        (fun u hu => hreH _ u hu) (fun u _ => hneH _ hhn u)
    · exact intervalIntegrable_cot_sub_path hFc (by fun_prop) (hHmaps _ hph)
        (fun u hu => hreH _ u hu) (fun u _ => hneH _ hh.ne' u)
    · exact intervalIntegrable_cot_sub_path hFc (by fun_prop) (hVmaps _ hB)
        (fun u _ => hreV _ hB u) (fun u _ => hneV _ hBn u)
    · exact intervalIntegrable_cot_sub_path hFc (by fun_prop) (hVmaps _ hA)
        (fun u _ => hreV _ hA u) (fun u _ => hneV _ hAn u)
  have hP2 : SideIntegrable (fun z => ((Real.sign z.im : ℝ) : ℂ) * (F z - F n))
      ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (-h) h :=
    ⟨intervalIntegrable_sign_sub_horizontal hFc (hHmaps _ hmh) _,
      intervalIntegrable_sign_sub_horizontal hFc (hHmaps _ hph) _,
      intervalIntegrable_sign_sub_vertical hFc (hVmaps _ hB) _,
      intervalIntegrable_sign_sub_vertical hFc (hVmaps _ hA) _⟩
  have hP3 : SideIntegrable cotKernel ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (-h) h := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact intervalIntegrable_cotKernel_path (by fun_prop) (fun u hu => hreH _ u hu)
        (fun u _ => hneH _ hhn u) (intervalIntegrable_sign_horizontal _ _ _)
    · exact intervalIntegrable_cotKernel_path (by fun_prop) (fun u hu => hreH _ u hu)
        (fun u _ => hneH _ hh.ne' u) (intervalIntegrable_sign_horizontal _ _ _)
    · exact intervalIntegrable_cotKernel_path (by fun_prop) (fun u _ => hreV _ hB u)
        (fun u _ => hneV _ hBn u) (intervalIntegrable_sign_vertical _ _ _)
    · exact intervalIntegrable_cotKernel_path (by fun_prop) (fun u _ => hreV _ hA u)
        (fun u _ => hneV _ hAn u) (intervalIntegrable_sign_vertical _ _ _)
  -- ρF = π cot(πz)(F − F(n)) + iπ sgn(Im z)(F − F(n)) + F(n) ρ
  have hdecomp : (fun z => cotKernel z * F z) = fun z =>
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) * (F z - F n) +
        (Complex.I * (Real.pi : ℂ)) * (((Real.sign z.im : ℝ) : ℂ) * (F z - F n)) +
        F n * cotKernel z := by
    funext z
    simp only [cotKernel]
    ring
  have hFint : IntervalIntegrable (fun x : ℝ => F (x : ℂ)) volume ((n : ℝ) - 1 / 2)
      ((n : ℝ) + 1 / 2) := by
    have hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ)) (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))
        (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h) := fun x hx =>
      Complex.mem_reProdIm.2 ⟨by simpa using hx, by simpa using h0⟩
    exact (hFc.comp Complex.continuous_ofReal.continuousOn hmaps).intervalIntegrable
  have hint : ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), (F (x : ℂ) - F n) =
      (∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), F (x : ℂ)) - F n := by
    have hBA : (n : ℝ) + 1 / 2 - ((n : ℝ) - 1 / 2) = 1 := by ring
    rw [intervalIntegral.integral_sub hFint intervalIntegrable_const,
      intervalIntegral.integral_const, hBA, one_smul]
  have e1 := rectBoundary_lin (Complex.I * (Real.pi : ℂ)) (F n) hP1 hP2 hP3
  have e2 := rectBoundary_cot_sub n hh hF
  have e3 := rectBoundary_sign_mul hh (hF.sub_const (F n))
  have e4 := rectBoundary_cotKernel (a := (n : ℝ) - 1 / 2) (b := (n : ℝ) + 1 / 2) (by ring) hh
  rw [hdecomp, e1, e2, e3, e4, hint]
  ring

/-- D8. The cell identity solved for the node value:
F(n) = ∫ from n − 1/2 to n + 1/2 of F + (2πi)⁻¹ ∮ ρF over [n − 1/2, n + 1/2] × [−h, h]. -/
theorem cotKernel_cell_quadrature (n : ℤ) {h : ℝ} (hh : 0 < h) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F
      (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ×ℂ Set.uIcc (-h) h)) :
    F n = (∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), F x) +
      (2 * Real.pi * Complex.I)⁻¹ *
        rectBoundary (fun z => cotKernel z * F z) ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) (-h) h := by
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [rectBoundary_cotKernel_mul n hh hF, inv_mul_cancel_left₀ hne]
  ring


/-!
# D13 · Phase estimates (Lemma 4.1, estimates)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. With p(z) = a z^(2/3) on Re z > 0
(principal branch), uₙ = a n^(2/3) and wₙ = (2a/3) n^(−1/3), the paper states that for x ≥ 1 and
|y| ≤ c x^(2/3) vertical integration and Taylor's theorem give |Im p(x + iy)| ≤ (2a/3) x^(−1/3)|y|,
Re p(x + iy) = a x^(2/3) + O_{a,c}(1) and |p′(x + iy)| ≤ (2a/3) x^(−1/3).

Notation: `samplePhase a z` is p(z) = a z^(2/3) and `samplePhaseDeriv a z` is
p′(z) = (2a/3) z^(−1/3), both with Mathlib's principal-branch `Complex.cpow`.

Proved here (unconditional; a ≥ 0, x > 0 and y real where they occur):

* `hasDerivAt_samplePhase`: p has complex derivative p′(z) at every z of the slit plane, in
  particular on Re z > 0.
* `samplePhase_ofReal`, `samplePhaseDeriv_ofReal`: p(x) = a x^(2/3) and p′(x) = (2a/3) x^(−1/3)
  for real x ≥ 0, so p(n) = uₙ and p′(n) = wₙ.
* `norm_samplePhaseDeriv_le`: ‖p′(z)‖ ≤ (2a/3) (Re z)^(−1/3) for Re z > 0.
* `abs_im_samplePhase_le`: |Im p(x + iy)| ≤ (2a/3) x^(−1/3)|y| (mean value inequality on the
  half-plane Re w ≥ x, since p(x) is real).
* `abs_re_samplePhase_sub_le`: |Re p(x + iy) − a x^(2/3)| ≤ (2a/9) x^(−4/3) y² (mean value
  inequality on the vertical segment for p(w) − (w − x) p′(x), whose derivative p′(w) − p′(x) is
  at most (2a/9) x^(−4/3)|w − x| by the bound on p″; Re((iy) p′(x)) = 0).
* `abs_re_samplePhase_sub_le_of_stair`: if |y| ≤ c x^(2/3), then
  |Re p(x + iy) − a x^(2/3)| ≤ 2ac²/9, the paper's O_{a,c}(1).
* `sq_im_samplePhase_le_of_stair`: if |y| ≤ c x^(2/3), then (Im p(x + iy))²/2 ≤ (2a²c/9)|y|;
  for c = 9π/(2a²) the right side is π|y|.

Lean proves these for every x > 0, which covers the paper's x ≥ 1 and the staircase from x = 1/2.
The Taylor constant 2a/9 is twice the sharp one; only the O(1) changes. Nothing in the paper was
contradicted.

Not proved here: the bounds for ρF_s on the stair edges (D14, in the next section), their
summable majorants (D15),
the right edge (D16), the packaging on compact sets (D9), the telescoped continuation (D10) and
Lemma 4.1 itself (D3).
-/

/-- The sampling phase p(z) = a z^(2/3) of Lemma 4.1 (principal branch). -/
def samplePhase (a : ℝ) (z : ℂ) : ℂ := (a : ℂ) * z ^ (2 / 3 : ℂ)

/-- The derivative p′(z) = (2a/3) z^(−1/3) of the sampling phase. -/
def samplePhaseDeriv (a : ℝ) (z : ℂ) : ℂ := 2 * (a : ℂ) / 3 * z ^ (-(1 / 3) : ℂ)

private lemma mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl hz)

/-- D13. p′ is the complex derivative of p on the slit plane. -/
theorem hasDerivAt_samplePhase (a : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (samplePhase a) (samplePhaseDeriv a z) z := by
  have h := ((Complex.hasStrictDerivAt_cpow_const (c := (2 / 3 : ℂ)) hz).hasDerivAt).const_mul
    (a : ℂ)
  have e : (2 / 3 : ℂ) - 1 = -(1 / 3) := by norm_num
  rw [e] at h
  show HasDerivAt (fun w : ℂ => (a : ℂ) * w ^ (2 / 3 : ℂ))
    (2 * (a : ℂ) / 3 * z ^ (-(1 / 3) : ℂ)) z
  convert h using 1
  ring

private lemma hasDerivAt_samplePhaseDeriv (a : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (samplePhaseDeriv a) (-(2 * (a : ℂ) / 9) * z ^ (-(4 / 3) : ℂ)) z := by
  have h := ((Complex.hasStrictDerivAt_cpow_const (c := (-(1 / 3) : ℂ)) hz).hasDerivAt).const_mul
    (2 * (a : ℂ) / 3)
  have e : (-(1 / 3) : ℂ) - 1 = -(4 / 3) := by norm_num
  rw [e] at h
  show HasDerivAt (fun w : ℂ => 2 * (a : ℂ) / 3 * w ^ (-(1 / 3) : ℂ))
    (-(2 * (a : ℂ) / 9) * z ^ (-(4 / 3) : ℂ)) z
  convert h using 1
  ring

/-- D13. On the real axis p(x) = a x^(2/3); in particular p(n) = uₙ. -/
theorem samplePhase_ofReal (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    samplePhase a x = ((a * x ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [samplePhase, Complex.ofReal_mul, Complex.ofReal_cpow hx]
  norm_num

/-- D13. On the real axis p′(x) = (2a/3) x^(−1/3); in particular p′(n) = wₙ. -/
theorem samplePhaseDeriv_ofReal (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    samplePhaseDeriv a x = ((2 * a / 3 * x ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) := by
  rw [samplePhaseDeriv, Complex.ofReal_mul, Complex.ofReal_cpow hx]
  norm_num

private lemma norm_two_mul_div {a k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) :
    ‖2 * (a : ℂ) / (k : ℂ)‖ = 2 * a / k := by
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma norm_cpow_le_re_rpow {z : ℂ} (hz : 0 < z.re) {r : ℝ} (hr : r ≤ 0) :
    ‖z ^ (r : ℂ)‖ ≤ z.re ^ r := by
  rw [Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos hz (Complex.re_le_norm z) hr

/-- D13. ‖p′(z)‖ ≤ (2a/3) (Re z)^(−1/3) on Re z > 0. -/
theorem norm_samplePhaseDeriv_le {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : 0 < z.re) :
    ‖samplePhaseDeriv a z‖ ≤ 2 * a / 3 * z.re ^ (-(1 / 3) : ℝ) := by
  have e : (-(1 / 3) : ℂ) = ((-(1 / 3) : ℝ) : ℂ) := by norm_num
  have h3 : ‖2 * (a : ℂ) / 3‖ = 2 * a / 3 := by
    have h := norm_two_mul_div ha (k := 3) (by norm_num)
    exact_mod_cast h
  rw [samplePhaseDeriv, norm_mul, e, h3]
  exact mul_le_mul_of_nonneg_left (norm_cpow_le_re_rpow hz (by norm_num)) (by positivity)

private lemma norm_second_le {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : x ≤ w.re) :
    ‖-(2 * (a : ℂ) / 9) * w ^ (-(4 / 3) : ℂ)‖ ≤ 2 * a / 9 * x ^ (-(4 / 3) : ℝ) := by
  have e : (-(4 / 3) : ℂ) = ((-(4 / 3) : ℝ) : ℂ) := by norm_num
  have h9 : ‖2 * (a : ℂ) / 9‖ = 2 * a / 9 := by
    have h := norm_two_mul_div ha (k := 9) (by norm_num)
    exact_mod_cast h
  rw [norm_mul, norm_neg, e, h9, Complex.norm_cpow_real]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx (hw.trans (Complex.re_le_norm w)) (by norm_num))
    (by positivity)

private lemma mem_re_ge_vertical (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ {w : ℂ | x ≤ w.re} := by
  simp

private lemma norm_vertical (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * Complex.I - x‖ = |y| := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma norm_samplePhase_sub_le {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I) - samplePhase a x‖ ≤
      2 * a / 3 * x ^ (-(1 / 3) : ℝ) * |y| := by
  have hpos : ∀ w ∈ {w : ℂ | x ≤ w.re}, 0 < w.re := fun w hw => lt_of_lt_of_le hx hw
  have h := (convex_halfSpace_re_ge x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := samplePhase a) (f' := samplePhaseDeriv a) (C := 2 * a / 3 * x ^ (-(1 / 3) : ℝ))
    (fun w hw =>
      (hasDerivAt_samplePhase a (mem_slitPlane_of_re_pos (hpos w hw))).hasDerivWithinAt)
    (fun w hw => (norm_samplePhaseDeriv_le ha (hpos w hw)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx (show x ≤ w.re from hw) (by norm_num))
        (by positivity)))
    (x := (x : ℂ)) (y := (x : ℂ) + (y : ℂ) * Complex.I) (by simp) (mem_re_ge_vertical x y)
  rwa [norm_vertical] at h

/-- D13. |Im p(x + iy)| ≤ (2a/3) x^(−1/3)|y| for x > 0. -/
theorem abs_im_samplePhase_le {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    |(samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I)).im| ≤
      2 * a / 3 * x ^ (-(1 / 3) : ℝ) * |y| := by
  have him : (samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I) - samplePhase a x).im =
      (samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I)).im := by
    rw [Complex.sub_im, samplePhase_ofReal a hx.le, Complex.ofReal_im, sub_zero]
  rw [← him]
  exact (Complex.abs_im_le_norm _).trans (norm_samplePhase_sub_le ha hx y)

private lemma norm_samplePhaseDeriv_sub_le {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : 0 < x) {w : ℂ}
    (hw : x ≤ w.re) :
    ‖samplePhaseDeriv a w - samplePhaseDeriv a x‖ ≤
      2 * a / 9 * x ^ (-(4 / 3) : ℝ) * ‖w - x‖ := by
  have hpos : ∀ v ∈ {v : ℂ | x ≤ v.re}, 0 < v.re := fun v hv => lt_of_lt_of_le hx hv
  exact (convex_halfSpace_re_ge x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := samplePhaseDeriv a) (f' := fun v => -(2 * (a : ℂ) / 9) * v ^ (-(4 / 3) : ℂ))
    (C := 2 * a / 9 * x ^ (-(4 / 3) : ℝ))
    (fun v hv =>
      (hasDerivAt_samplePhaseDeriv a (mem_slitPlane_of_re_pos (hpos v hv))).hasDerivWithinAt)
    (fun v hv => norm_second_le ha hx hv) (x := (x : ℂ)) (y := w) (by simp) hw

/-- D13. |Re p(x + iy) − a x^(2/3)| ≤ (2a/9) x^(−4/3) y² for x > 0. -/
theorem abs_re_samplePhase_sub_le {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    |(samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I)).re - a * x ^ (2 / 3 : ℝ)| ≤
      2 * a / 9 * x ^ (-(4 / 3) : ℝ) * y ^ 2 := by
  have hsub : segment ℝ (x : ℂ) ((x : ℂ) + (y : ℂ) * Complex.I) ⊆ {w : ℂ | x ≤ w.re} :=
    (convex_halfSpace_re_ge x).segment_subset (by simp) (mem_re_ge_vertical x y)
  have hderiv : ∀ w ∈ segment ℝ (x : ℂ) ((x : ℂ) + (y : ℂ) * Complex.I),
      HasDerivWithinAt (fun w : ℂ => samplePhase a w - (w - x) * samplePhaseDeriv a x)
        (samplePhaseDeriv a w - samplePhaseDeriv a x)
        (segment ℝ (x : ℂ) ((x : ℂ) + (y : ℂ) * Complex.I)) w := by
    intro w hw
    have hw' : 0 < w.re := lt_of_lt_of_le hx (hsub hw)
    have h1 := hasDerivAt_samplePhase a (mem_slitPlane_of_re_pos hw')
    have h2 : HasDerivAt (fun w : ℂ => (w - x) * samplePhaseDeriv a x)
        (samplePhaseDeriv a x) w := by
      have h3 := ((hasDerivAt_id' w).sub_const (x : ℂ)).mul_const (samplePhaseDeriv a x)
      rwa [one_mul] at h3
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ w ∈ segment ℝ (x : ℂ) ((x : ℂ) + (y : ℂ) * Complex.I),
      ‖samplePhaseDeriv a w - samplePhaseDeriv a x‖ ≤ 2 * a / 9 * x ^ (-(4 / 3) : ℝ) * |y| := by
    intro w hw
    refine (norm_samplePhaseDeriv_sub_le ha hx (hsub hw)).trans ?_
    have hn : ‖w - x‖ ≤ |y| := (norm_sub_le_of_mem_segment hw).trans (norm_vertical x y).le
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have h : ‖(samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I) -
        ((x : ℂ) + (y : ℂ) * Complex.I - x) * samplePhaseDeriv a x) -
      (samplePhase a x - ((x : ℂ) - x) * samplePhaseDeriv a x)‖ ≤
      2 * a / 9 * x ^ (-(4 / 3) : ℝ) * |y| * ‖(x : ℂ) + (y : ℂ) * Complex.I - x‖ :=
    (convex_segment _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [norm_vertical] at h
  have hre : ((samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I) -
        ((x : ℂ) + (y : ℂ) * Complex.I - x) * samplePhaseDeriv a x) -
      (samplePhase a x - ((x : ℂ) - x) * samplePhaseDeriv a x)).re =
      (samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I)).re - a * x ^ (2 / 3 : ℝ) := by
    rw [samplePhaseDeriv_ofReal a hx.le, samplePhase_ofReal a hx.le]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [← hre]
  refine (Complex.abs_re_le_norm _).trans (h.trans (le_of_eq ?_))
  rw [← sq_abs y]
  ring

private lemma rpow_cancel {x : ℝ} (hx : 0 < x) {r t : ℝ} (h : r + t * 2 = 0) :
    x ^ r * (x ^ t) ^ 2 = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
    show r + t * ((2 : ℕ) : ℝ) = 0 by push_cast; linarith]
  exact Real.rpow_zero x

/-- D13. On the stair region |y| ≤ c x^(2/3): |Re p(x + iy) − a x^(2/3)| ≤ 2ac²/9. -/
theorem abs_re_samplePhase_sub_le_of_stair {a c : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hx : 0 < x)
    (hy : |y| ≤ c * x ^ (2 / 3 : ℝ)) :
    |(samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I)).re - a * x ^ (2 / 3 : ℝ)| ≤
      2 * a * c ^ 2 / 9 := by
  refine (abs_re_samplePhase_sub_le ha hx y).trans ?_
  have hy2 : y ^ 2 ≤ (c * x ^ (2 / 3 : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rwa [sq_abs] at h
  have hxx : x ^ (-(4 / 3) : ℝ) * (x ^ (2 / 3 : ℝ)) ^ 2 = 1 := rpow_cancel hx (by norm_num)
  calc 2 * a / 9 * x ^ (-(4 / 3) : ℝ) * y ^ 2
      ≤ 2 * a / 9 * x ^ (-(4 / 3) : ℝ) * (c * x ^ (2 / 3 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
    _ = 2 * a * c ^ 2 / 9 * (x ^ (-(4 / 3) : ℝ) * (x ^ (2 / 3 : ℝ)) ^ 2) := by ring
    _ = 2 * a * c ^ 2 / 9 := by rw [hxx, mul_one]

/-- D13. On the stair region |y| ≤ c x^(2/3): (Im p(x + iy))²/2 ≤ (2a²c/9)|y|, which is π|y|
for c = 9π/(2a²). -/
theorem sq_im_samplePhase_le_of_stair {a c : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hx : 0 < x)
    (hy : |y| ≤ c * x ^ (2 / 3 : ℝ)) :
    (samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I)).im ^ 2 / 2 ≤ 2 * a ^ 2 * c / 9 * |y| := by
  have h := abs_im_samplePhase_le ha hx y
  have h2 : (samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I)).im ^ 2 ≤
      (2 * a / 3 * x ^ (-(1 / 3) : ℝ) * |y|) ^ 2 := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at h'
  have hxx : x ^ (2 / 3 : ℝ) * (x ^ (-(1 / 3) : ℝ)) ^ 2 = 1 := rpow_cancel hx (by norm_num)
  have hc : (x ^ (-(1 / 3) : ℝ)) ^ 2 * |y| ≤ c := by
    calc (x ^ (-(1 / 3) : ℝ)) ^ 2 * |y| ≤ (x ^ (-(1 / 3) : ℝ)) ^ 2 * (c * x ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = c * (x ^ (2 / 3 : ℝ) * (x ^ (-(1 / 3) : ℝ)) ^ 2) := by ring
      _ = c := by rw [hxx, mul_one]
  calc (samplePhase a ((x : ℂ) + (y : ℂ) * Complex.I)).im ^ 2 / 2
      ≤ (2 * a / 3 * x ^ (-(1 / 3) : ℝ) * |y|) ^ 2 / 2 := by linarith
    _ = 2 * a ^ 2 / 9 * ((x ^ (-(1 / 3) : ℝ)) ^ 2 * |y|) * |y| := by ring
    _ ≤ 2 * a ^ 2 / 9 * c * |y| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (abs_nonneg y)
    _ = 2 * a ^ 2 * c / 9 * |y| := by ring

/-!
# D14 · Stair integrand bound (Lemma 4.1, estimates)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. The paper sets
F_s(z) = p′(z) A(p(z)) e^(−s p(z)) with p(z) = a z^(2/3) and A the Gaussian convolution of g,
integrates π cot(πz) F_s(z) around the region between the curves x ± i c x^(2/3), and bounds the
residual integrand on a curved edge by a constant times
x^(−1/3) exp{[a(1 − σ) + 2a²c²/9 − 2πc] x^(2/3) + (2ac/3)|τ| x^(1/3)}, with c = 9π/(2a²).

Notation: `stairConst a` is c = 9π/(2a²). `stairIntegrand a g s z` is F_s(z), with
A = `gaussConv g`, p = `samplePhase a` and p′ = `samplePhaseDeriv a`. For s = σ + iτ,
`stairMajorant a C s x` is
(2a/3) x^(−1/3) C exp((1 − σ) a x^(2/3) + |1 − σ| 2ac²/9 + 1/2 + (2ac/3)|τ| x^(1/3)).

Proved here (unconditional; a > 0, ‖g(v)‖ ≤ C eᵛ for every real v, x > 0 and |y| ≤ c x^(2/3)
where they occur):

* `stairConst_pos`, `stairConst_eq_pi`: c > 0 and 2a²c/9 = π.
* `differentiableAt_stairIntegrand`, `differentiableOn_stairIntegrand`: for a.e.-strongly
  measurable g (and any real a), F_s is complex differentiable at every point of the slit plane,
  in particular on Re z > 0.
* `norm_stairIntegrand_le`: ‖F_s(x + iy)‖ ≤ `stairMajorant a C s x` · e^(π|y|). This combines
  ‖A(w)‖ ≤ C exp(Re w + 1/2 + (Im w)²/2) (D7), |e^(−sw)| = exp(−σ Re w + τ Im w) and the phase
  estimates of D13: (1 − σ) Re p ≤ (1 − σ) a x^(2/3) + |1 − σ| 2ac²/9, (Im p)²/2 ≤ π|y| and
  τ Im p ≤ (2ac/3)|τ| x^(1/3).
* `norm_cotKernel_mul_stairIntegrand_le`: if moreover 0 < h ≤ |y|, then
  ‖ρ(z) F_s(z)‖ ≤ 2π/(1 − e^(−2πh)) · `stairMajorant a C s x` · e^(−π|y|) at z = x + iy, since
  |ρ(z)| ≤ 2π/(e^(2π|y|) − 1) ≤ 2π e^(−2π|y|)/(1 − e^(−2πh)) (D11).
* `norm_cotKernel_mul_stairIntegrand_half_le`: on a half-integer line x = n + 1/2,
  ‖ρ(z) F_s(z)‖ ≤ 2π · `stairMajorant a C s x` · e^(−π|y|), since
  |ρ(n + 1/2 + iy)| ≤ 2π/(e^(2π|y|) + 1) ≤ 2π e^(−2π|y|) (D11).

The paper works with x ≥ 1 and the roadmap item with x ≥ 1/2; Lean proves the bounds for every
x > 0. Nothing in the paper was contradicted.

Not proved here: the summable majorants of the edge integrals for s in boxes (D15), the right
edge (D16), the passage to compact sets (D9), the telescoped continuation (D10) and Lemma 4.1
itself (D3).
-/

/-- The staircase constant c = 9π/(2a²) of the proof of Lemma 4.1. -/
def stairConst (a : ℝ) : ℝ := 9 * Real.pi / (2 * a ^ 2)

/-- The contour integrand F_s(z) = p′(z) A(p(z)) e^(−s p(z)) of Lemma 4.1, with A the Gaussian
convolution of g and p(z) = a z^(2/3). -/
def stairIntegrand (a : ℝ) (g : ℝ → ℂ) (s z : ℂ) : ℂ :=
  samplePhaseDeriv a z * gaussConv g (samplePhase a z) * Complex.exp (-(s * samplePhase a z))

/-- The x-dependent factor of the D14 bound: for s = σ + iτ and c = `stairConst a`,
(2a/3) x^(−1/3) C exp((1 − σ) a x^(2/3) + |1 − σ| 2ac²/9 + 1/2 + (2ac/3)|τ| x^(1/3)). -/
def stairMajorant (a C : ℝ) (s : ℂ) (x : ℝ) : ℝ :=
  2 * a / 3 * x ^ (-(1 / 3) : ℝ) * C *
    Real.exp ((1 - s.re) * (a * x ^ (2 / 3 : ℝ)) + |1 - s.re| * (2 * a * stairConst a ^ 2 / 9) +
      1 / 2 + 2 * a * stairConst a / 3 * |s.im| * x ^ (1 / 3 : ℝ))

/-- D14. The staircase constant is positive. -/
theorem stairConst_pos {a : ℝ} (ha : 0 < a) : 0 < stairConst a := by
  rw [stairConst]
  positivity

/-- D14. With c = 9π/(2a²), the Gaussian factor (Im p)²/2 ≤ (2a²c/9)|y| of D13 is π|y|. -/
theorem stairConst_eq_pi {a : ℝ} (ha : a ≠ 0) : 2 * a ^ 2 * stairConst a / 9 = Real.pi := by
  have h : stairConst a * (2 * a ^ 2) = 9 * Real.pi := by
    rw [stairConst]
    exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha))
  linear_combination h / 9

/-- D14. F_s is complex differentiable on the slit plane. -/
theorem differentiableAt_stairIntegrand (a : ℝ) {g : ℝ → ℂ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : DifferentiableAt ℂ (stairIntegrand a g s) z := by
  have h1 : DifferentiableAt ℂ (samplePhaseDeriv a) z :=
    (hasDerivAt_samplePhaseDeriv a hz).differentiableAt
  have h2 : DifferentiableAt ℂ (samplePhase a) z :=
    (hasDerivAt_samplePhase a hz).differentiableAt
  have h3 : DifferentiableAt ℂ (fun w => gaussConv g (samplePhase a w)) z :=
    (differentiable_gaussConv hg hC (samplePhase a z)).comp z h2
  have h4 : DifferentiableAt ℂ (fun w => Complex.exp (-(s * samplePhase a w))) z :=
    (h2.const_mul s).fun_neg.cexp
  have h5 : DifferentiableAt ℂ
      (fun w => samplePhaseDeriv a w * gaussConv g (samplePhase a w)) z := h1.mul h3
  have h6 : DifferentiableAt ℂ (fun w => samplePhaseDeriv a w * gaussConv g (samplePhase a w) *
      Complex.exp (-(s * samplePhase a w))) z := h5.mul h4
  exact h6

/-- D14. F_s is complex differentiable on the half-plane Re z > 0. -/
theorem differentiableOn_stairIntegrand (a : ℝ) {g : ℝ → ℂ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) :
    DifferentiableOn ℂ (stairIntegrand a g s) {z : ℂ | 0 < z.re} := fun _ hz =>
  (differentiableAt_stairIntegrand a hg hC s
    (mem_slitPlane_of_re_pos hz)).differentiableWithinAt

/-- The exponent of the D14 bound, for an arbitrary point w obeying the phase estimates. -/
private lemma stair_exponent_le {a c x y K : ℝ} (s w : ℂ) (hx : 0 < x) (ha : 0 ≤ a)
    (hre : |w.re - a * x ^ (2 / 3 : ℝ)| ≤ K)
    (him : |w.im| ≤ 2 * a / 3 * x ^ (-(1 / 3) : ℝ) * |y|)
    (hy : |y| ≤ c * x ^ (2 / 3 : ℝ))
    (hsq : w.im ^ 2 / 2 ≤ 2 * a ^ 2 * c / 9 * |y|) :
    w.re + 1 / 2 + w.im ^ 2 / 2 + (-(s * w)).re ≤
      (1 - s.re) * (a * x ^ (2 / 3 : ℝ)) + |1 - s.re| * K + 1 / 2 +
        2 * a * c / 3 * |s.im| * x ^ (1 / 3 : ℝ) + 2 * a ^ 2 * c / 9 * |y| := by
  have hA : (1 - s.re) * (w.re - a * x ^ (2 / 3 : ℝ)) ≤ |1 - s.re| * K := by
    calc (1 - s.re) * (w.re - a * x ^ (2 / 3 : ℝ))
        ≤ |(1 - s.re) * (w.re - a * x ^ (2 / 3 : ℝ))| := le_abs_self _
      _ = |1 - s.re| * |w.re - a * x ^ (2 / 3 : ℝ)| := abs_mul _ _
      _ ≤ |1 - s.re| * K := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
  have hxx : x ^ (-(1 / 3) : ℝ) * x ^ (2 / 3 : ℝ) = x ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  have hB : s.im * w.im ≤ 2 * a * c / 3 * |s.im| * x ^ (1 / 3 : ℝ) := by
    have hy' : 2 * a / 3 * x ^ (-(1 / 3) : ℝ) * |y| ≤
        2 * a / 3 * x ^ (-(1 / 3) : ℝ) * (c * x ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    calc s.im * w.im ≤ |s.im * w.im| := le_abs_self _
      _ = |s.im| * |w.im| := abs_mul _ _
      _ ≤ |s.im| * (2 * a / 3 * x ^ (-(1 / 3) : ℝ) * (c * x ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (him.trans hy') (abs_nonneg _)
      _ = 2 * a * c / 3 * |s.im| * (x ^ (-(1 / 3) : ℝ) * x ^ (2 / 3 : ℝ)) := by ring
      _ = 2 * a * c / 3 * |s.im| * x ^ (1 / 3 : ℝ) := by rw [hxx]
  have e : w.re + 1 / 2 + w.im ^ 2 / 2 + (-(s * w)).re =
      (1 - s.re) * (a * x ^ (2 / 3 : ℝ)) + (1 - s.re) * (w.re - a * x ^ (2 / 3 : ℝ)) + 1 / 2 +
        s.im * w.im + w.im ^ 2 / 2 := by
    rw [Complex.neg_re, Complex.mul_re]
    ring
  rw [e]
  linarith

/-- The product bound ‖d A(w) e^(−sw)‖ ≤ B C e^E from ‖d‖ ≤ B, D7 and a bound E for the
exponent Re w + 1/2 + (Im w)²/2 + Re(−sw). -/
private lemma norm_stairProduct_le {g : ℝ → ℂ} {C B E : ℝ} (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v)
    {d w s : ℂ} (hd : ‖d‖ ≤ B) (hB : 0 ≤ B)
    (hE : w.re + 1 / 2 + w.im ^ 2 / 2 + (-(s * w)).re ≤ E) :
    ‖d * gaussConv g w * Complex.exp (-(s * w))‖ ≤ B * C * Real.exp E := by
  have hC0 : 0 ≤ C := nonneg_of_bound hC
  rw [norm_mul, norm_mul, Complex.norm_exp]
  calc ‖d‖ * ‖gaussConv g w‖ * Real.exp (-(s * w)).re
      ≤ B * (C * Real.exp (w.re + 1 / 2 + w.im ^ 2 / 2)) * Real.exp (-(s * w)).re :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hd (norm_gaussConv_le hC w) (norm_nonneg _) hB) (Real.exp_pos _).le
    _ = B * C * Real.exp (w.re + 1 / 2 + w.im ^ 2 / 2 + (-(s * w)).re) := by
        rw [Real.exp_add (w.re + 1 / 2 + w.im ^ 2 / 2)]
        ring
    _ ≤ B * C * Real.exp E :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hE) (mul_nonneg hB hC0)

/-- The D14 bound for an arbitrary stair constant c: the Gaussian factor is (2a²c/9)|y|. -/
private lemma norm_stairIntegrand_le_aux {a c C : ℝ} (ha : 0 ≤ a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {x y : ℝ} (hx : 0 < x)
    (hy : |y| ≤ c * x ^ (2 / 3 : ℝ)) :
    ‖stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * a / 3 * x ^ (-(1 / 3) : ℝ) * C *
        Real.exp ((1 - s.re) * (a * x ^ (2 / 3 : ℝ)) + |1 - s.re| * (2 * a * c ^ 2 / 9) + 1 / 2 +
          2 * a * c / 3 * |s.im| * x ^ (1 / 3 : ℝ) + 2 * a ^ 2 * c / 9 * |y|) := by
  have hz : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have h1 : ‖samplePhaseDeriv a ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * a / 3 * x ^ (-(1 / 3) : ℝ) := by
    have h := norm_samplePhaseDeriv_le ha (z := (x : ℂ) + (y : ℂ) * Complex.I)
      (by rw [hz]; exact hx)
    rwa [hz] at h
  rw [stairIntegrand]
  exact norm_stairProduct_le hC h1 (by positivity)
    (stair_exponent_le s _ hx ha (abs_re_samplePhase_sub_le_of_stair ha hx hy)
      (abs_im_samplePhase_le ha hx y) hy (sq_im_samplePhase_le_of_stair ha hx hy))

/-- D14. On the stair region |y| ≤ c x^(2/3), c = 9π/(2a²):
‖F_s(x + iy)‖ ≤ (2a/3) x^(−1/3) C exp((1 − σ) a x^(2/3) + |1 − σ| 2ac²/9 + 1/2 +
(2ac/3)|τ| x^(1/3)) · e^(π|y|). -/
theorem norm_stairIntegrand_le {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {x y : ℝ} (hx : 0 < x)
    (hy : |y| ≤ stairConst a * x ^ (2 / 3 : ℝ)) :
    ‖stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      stairMajorant a C s x * Real.exp (Real.pi * |y|) := by
  have h := norm_stairIntegrand_le_aux ha.le hC s hx hy
  rw [stairConst_eq_pi ha.ne', Real.exp_add] at h
  refine h.trans (le_of_eq ?_)
  rw [stairMajorant]
  ring

/-- The residual kernel off the strip |Im z| < h: |ρ(z)| ≤ 2π/(1 − e^(−2πh)) · e^(−2π|Im z|). -/
private lemma norm_cotKernel_le_exp {z : ℂ} {h : ℝ} (hh : 0 < h) (hz : h ≤ |z.im|) :
    ‖cotKernel z‖ ≤ 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) *
      Real.exp (-(2 * Real.pi * |z.im|)) := by
  have him : z.im ≠ 0 := abs_pos.1 (hh.trans_le hz)
  have ht : 0 < 2 * Real.pi * |z.im| := mul_pos Real.two_pi_pos (hh.trans_le hz)
  have hq : Real.exp (-(2 * Real.pi * h)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.two_pi_pos hh))
  have hqe : Real.exp (-(2 * Real.pi * |z.im|)) ≤ Real.exp (-(2 * Real.pi * h)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hz Real.two_pi_pos.le))
  have hE : 0 < Real.exp (2 * Real.pi * |z.im|) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 ht)
  have hprod : Real.exp (2 * Real.pi * |z.im|) * Real.exp (-(2 * Real.pi * |z.im|)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hK : 0 ≤ 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) :=
    div_nonneg Real.two_pi_pos.le (sub_pos.2 hq).le
  refine (norm_cotKernel_le him).trans ?_
  rw [div_le_iff₀ hE]
  calc 2 * Real.pi
      = 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) *
          (1 - Real.exp (-(2 * Real.pi * h))) :=
        (div_mul_cancel₀ _ (sub_pos.2 hq).ne').symm
    _ ≤ 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) *
          (1 - Real.exp (-(2 * Real.pi * |z.im|))) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
    _ = 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) * Real.exp (-(2 * Real.pi * |z.im|)) *
          (Real.exp (2 * Real.pi * |z.im|) - 1) := by
        linear_combination (-(2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))))) * hprod

/-- The residual kernel on a half-integer line: |ρ(n + 1/2 + iy)| ≤ 2π e^(−2π|y|). -/
private lemma norm_cotKernel_half_le_exp (n : ℤ) (y : ℝ) :
    ‖cotKernel ((n : ℂ) + 1 / 2 + y * Complex.I)‖ ≤
      2 * Real.pi * Real.exp (-(2 * Real.pi * |y|)) := by
  have hprod : Real.exp (2 * Real.pi * |y|) * Real.exp (-(2 * Real.pi * |y|)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine (norm_cotKernel_half_le n y).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have e : 2 * Real.pi * Real.exp (-(2 * Real.pi * |y|)) * (Real.exp (2 * Real.pi * |y|) + 1) =
      2 * Real.pi + 2 * Real.pi * Real.exp (-(2 * Real.pi * |y|)) := by
    linear_combination (2 * Real.pi) * hprod
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

/-- D14. On the stair region, away from the axis (0 < h ≤ |y|):
‖ρ(z) F_s(z)‖ ≤ 2π/(1 − e^(−2πh)) · `stairMajorant a C s x` · e^(−π|y|) at z = x + iy. -/
theorem norm_cotKernel_mul_stairIntegrand_le {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {x y h : ℝ} (hx : 0 < x)
    (hy : |y| ≤ stairConst a * x ^ (2 / 3 : ℝ)) (hh : 0 < h) (hhy : h ≤ |y|) :
    ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I) *
        stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) * stairMajorant a C s x *
        Real.exp (-(Real.pi * |y|)) := by
  have hz : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have hρ : ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) * Real.exp (-(2 * Real.pi * |y|)) := by
    have h0 := norm_cotKernel_le_exp (z := (x : ℂ) + (y : ℂ) * Complex.I) hh
      (by rw [hz]; exact hhy)
    rwa [hz] at h0
  have hF := norm_stairIntegrand_le ha hC s hx hy
  rw [norm_mul]
  calc ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
        ‖stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) * Real.exp (-(2 * Real.pi * |y|)) *
          (stairMajorant a C s x * Real.exp (Real.pi * |y|)) :=
        mul_le_mul hρ hF (norm_nonneg _) ((norm_nonneg _).trans hρ)
    _ = 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) * stairMajorant a C s x *
          (Real.exp (-(2 * Real.pi * |y|)) * Real.exp (Real.pi * |y|)) := by ring
    _ = 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * h))) * stairMajorant a C s x *
          Real.exp (-(Real.pi * |y|)) := by
        rw [← Real.exp_add, show -(2 * Real.pi * |y|) + Real.pi * |y| = -(Real.pi * |y|) by ring]

/-- D14. On a half-integer line x = n + 1/2 of the stair region:
‖ρ(z) F_s(z)‖ ≤ 2π · `stairMajorant a C s x` · e^(−π|y|) at z = x + iy. -/
theorem norm_cotKernel_mul_stairIntegrand_half_le {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {n : ℤ} {x y : ℝ} (hxn : x = (n : ℝ) + 1 / 2)
    (hx : 0 < x) (hy : |y| ≤ stairConst a * x ^ (2 / 3 : ℝ)) :
    ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I) *
        stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * stairMajorant a C s x * Real.exp (-(Real.pi * |y|)) := by
  have hpt : (x : ℂ) + (y : ℂ) * Complex.I = (n : ℂ) + 1 / 2 + (y : ℂ) * Complex.I := by
    rw [hxn]
    push_cast
    try ring
  have hρ : ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * Real.exp (-(2 * Real.pi * |y|)) := by
    rw [hpt]
    exact norm_cotKernel_half_le_exp n y
  have hF := norm_stairIntegrand_le ha hC s hx hy
  rw [norm_mul]
  calc ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
        ‖stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ 2 * Real.pi * Real.exp (-(2 * Real.pi * |y|)) *
          (stairMajorant a C s x * Real.exp (Real.pi * |y|)) :=
        mul_le_mul hρ hF (norm_nonneg _) (by positivity)
    _ = 2 * Real.pi * stairMajorant a C s x *
          (Real.exp (-(2 * Real.pi * |y|)) * Real.exp (Real.pi * |y|)) := by ring
    _ = 2 * Real.pi * stairMajorant a C s x * Real.exp (-(Real.pi * |y|)) := by
        rw [← Real.exp_add, show -(2 * Real.pi * |y|) + Real.pi * |y| = -(Real.pi * |y|) by ring]

/-!
# D15 · Summable stair majorants (Lemma 4.1, estimates)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. The contour of the proof is a
staircase: the cell [n − 1/2, n + 1/2] carries the rectangle of height h_n = c(n − 1/2)^(2/3),
c = 9π/(2a²), so that after summing the cell identities (D8) the remaining pieces are the
horizontal edges [n − 1/2, n + 1/2] × {±h_n} and the vertical pieces {n + 1/2} × ±[h_n, h_(n+1)].
The paper bounds ρF_s on these pieces by a constant times
exp([a(1 − σ) − 9π²/(2a²)] x^(2/3) + β x^(1/3)) and sums over n.

Notation: `stairHeight a n` is h_n = c(n − 1/2)^(2/3) with c = `stairConst a`.

Proved here (unconditional; a > 0 and ‖g(v)‖ ≤ C eᵛ for every real v):

* `stairHeight_pos`, `stairHeight_mono`, `stairHeight_succ`, `stairHeight_le_rpow` and
  `stairHeight_succ_sub_le`: for n ≥ 1, h_n > 0, h_m ≤ h_n for 1 ≤ m ≤ n,
  h_(n+1) = c(n + 1/2)^(2/3), h_n ≤ c x^(2/3) for x ≥ n − 1/2, and |h_(n+1) − h_n| ≤ c
  (by subadditivity of t ↦ t^(2/3)). So the horizontal edges and the vertical pieces lie in the
  stair region |y| ≤ c x^(2/3) of D14.
* `stairMajorant_nonneg`: the D14 factor is nonnegative.
* `stairMajorant_box_le`: if σ₁ > 1 − 9π²/(2a³), there are K ≥ 0 and μ > 0 such that for every
  s with σ₁ ≤ Re s ≤ σ₂, |Im s| ≤ T, every n ≥ 1 and every x ∈ [n − 1/2, n + 1/2],
  `stairMajorant a C s x` · e^(−π h_n) ≤ K exp(−μ (n − 1/2)^(2/3)). Here
  μ = (π c − max(a(1 − σ₁), 0))/2, and π c = 9π²/(2a²) > a(1 − σ₁) is exactly the hypothesis
  on σ₁; the term β x^(1/3) is absorbed by βu ≤ (κ/2)u² + β²/(2κ).
* `norm_stair_horizontal_le` and `norm_stair_vertical_le`: the pointwise bounds for ρF_s on a
  horizontal edge (with the kernel constant 2π/(1 − e^(−2π h₁)), since |y| = h_n ≥ h₁) and on a
  vertical piece (with the kernel constant 2π of the half-integer line), each times
  `stairMajorant a C s x` · e^(−π h_n).
* `stair_edge_majorant`: if σ₁ > 1 − 9π²/(2a³), there are M_n ≥ 0 with ∑ M_n < ∞ such that for
  every s with σ₁ ≤ Re s ≤ σ₂ and |Im s| ≤ T and every n ≥ 1, the integrals of ρF_s along both
  horizontal edges [n − 1/2, n + 1/2] × {±h_n} and along both vertical pieces
  {n + 1/2} × [h_n, h_(n+1)] and {n + 1/2} × [−h_(n+1), −h_n] have norm at most M_n. The
  integrals are written as in `rectBoundary` (interval integrals in x, respectively y, of
  ρ(x + iy) F_s(x + iy)). Summability comes from exp(−μ t^(2/3)) ≤ 6/(μ³ t²).

The roadmap item asks for σ₂ ≥ σ₁ and T ≥ 0; Lean needs neither (otherwise the box is empty).
Nothing in the paper was contradicted or weakened.

Not proved here: the right edge (D16), the passage from boxes to compact sets (D9), the
telescoped continuation (D10) and Lemma 4.1 itself (D3).
-/

/-- The stair heights h_n = c(n − 1/2)^(2/3), c = 9π/(2a²), of the contour in the proof of
Lemma 4.1. -/
def stairHeight (a : ℝ) (n : ℕ) : ℝ := stairConst a * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)

/-- D15. The stair heights are positive for n ≥ 1. -/
theorem stairHeight_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) : 0 < stairHeight a n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [stairHeight]
  exact mul_pos (stairConst_pos ha) (Real.rpow_pos_of_pos (by linarith) _)

/-- D15. The stair heights increase from n = 1 on. -/
theorem stairHeight_mono {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    stairHeight a m ≤ stairHeight a n := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  simp only [stairHeight]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
    (stairConst_pos ha).le

/-- D15. h_(n+1) = c(n + 1/2)^(2/3). -/
theorem stairHeight_succ (a : ℝ) (n : ℕ) :
    stairHeight a (n + 1) = stairConst a * ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) := by
  rw [stairHeight, Nat.cast_add, Nat.cast_one,
    show (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 by ring]

/-- D15. The height h_n lies below the stair curve c x^(2/3) for x ≥ n − 1/2. -/
theorem stairHeight_le_rpow {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : (n : ℝ) - 1 / 2 ≤ x) : stairHeight a n ≤ stairConst a * x ^ (2 / 3 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [stairHeight]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hx (by norm_num))
    (stairConst_pos ha).le

/-- D15. Consecutive stair heights differ by at most c: |h_(n+1) − h_n| ≤ c. -/
theorem stairHeight_succ_sub_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    |stairHeight a (n + 1) - stairHeight a n| ≤ stairConst a := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ (n : ℝ) - 1 / 2 := by linarith
  have hc := stairConst_pos ha
  have h1 : ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ) + 1 := by
    calc ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) = ((n : ℝ) - 1 / 2 + 1) ^ (2 / 3 : ℝ) := by
          rw [show (n : ℝ) - 1 / 2 + 1 = (n : ℝ) + 1 / 2 by ring]
      _ ≤ ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ) + 1 ^ (2 / 3 : ℝ) :=
          Real.rpow_add_le_add_rpow ht zero_le_one (by norm_num) (by norm_num)
      _ = ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ) + 1 := by rw [Real.one_rpow]
  have h2 : ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow ht (by linarith) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h1 hc.le
  have h4 := mul_le_mul_of_nonneg_left h2 hc.le
  rw [stairHeight_succ, stairHeight, abs_of_nonneg (sub_nonneg.2 h4)]
  linarith

/-- D15. The D14 factor `stairMajorant` is nonnegative. -/
theorem stairMajorant_nonneg {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ stairMajorant a C s x := by
  have hx' : 0 ≤ x ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hx _
  rw [stairMajorant]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hx') hC) (Real.exp_pos _).le

/-- x^(−1/3) ≤ 2 for x ≥ 1/2. -/
private lemma rpow_neg_third_le_two {x : ℝ} (hx : 1 / 2 ≤ x) : x ^ (-(1 / 3) : ℝ) ≤ 2 := by
  have h2 : (1 / 2 : ℝ) ^ (-(1 / 3) : ℝ) = 2 ^ (1 / 3 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  calc x ^ (-(1 / 3) : ℝ) ≤ (1 / 2 : ℝ) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
    _ = 2 ^ (1 / 3 : ℝ) := h2
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

/-- The D14 factor bounded through constants γ, β, L for the three s-dependent terms. -/
private lemma stairMajorant_le_of_bounds {a C γ β L : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) {s : ℂ}
    {x : ℝ} (hx : 1 / 2 ≤ x) (hγ : a * (1 - s.re) ≤ γ)
    (hβ : 2 * a * stairConst a / 3 * |s.im| ≤ β)
    (hL : |1 - s.re| * (2 * a * stairConst a ^ 2 / 9) + 1 / 2 ≤ L) :
    stairMajorant a C s x ≤
      4 * a / 3 * C * Real.exp (γ * x ^ (2 / 3 : ℝ) + L + β * x ^ (1 / 3 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h23 : 0 ≤ x ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have h13 : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have hE : (1 - s.re) * (a * x ^ (2 / 3 : ℝ)) + |1 - s.re| * (2 * a * stairConst a ^ 2 / 9) +
      1 / 2 + 2 * a * stairConst a / 3 * |s.im| * x ^ (1 / 3 : ℝ) ≤
      γ * x ^ (2 / 3 : ℝ) + L + β * x ^ (1 / 3 : ℝ) := by
    have h1 : (1 - s.re) * (a * x ^ (2 / 3 : ℝ)) ≤ γ * x ^ (2 / 3 : ℝ) := by
      calc (1 - s.re) * (a * x ^ (2 / 3 : ℝ)) = a * (1 - s.re) * x ^ (2 / 3 : ℝ) := by ring
        _ ≤ γ * x ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right hγ h23
    have h3 : 2 * a * stairConst a / 3 * |s.im| * x ^ (1 / 3 : ℝ) ≤ β * x ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hβ h13
    linarith
  have hxr := rpow_neg_third_le_two hx
  have hA : 0 ≤ 2 * a / 3 := by positivity
  rw [stairMajorant]
  calc _ ≤ 2 * a / 3 * 2 * C * Real.exp (γ * x ^ (2 / 3 : ℝ) + L + β * x ^ (1 / 3 : ℝ)) := by
        refine mul_le_mul ?_ (Real.exp_le_exp.2 hE) (Real.exp_pos _).le ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxr hA) hC
        · exact mul_nonneg (mul_nonneg hA zero_le_two) hC
    _ = 4 * a / 3 * C * Real.exp (γ * x ^ (2 / 3 : ℝ) + L + β * x ^ (1 / 3 : ℝ)) := by ring

/-- The exponent on a stair cell: for t ≤ x ≤ t + 1, 0 ≤ γ < P and β ≥ 0,
γ x^(2/3) + β x^(1/3) − P t^(2/3) ≤ γ + β + β²/(2(P − γ)) − ((P − γ)/2) t^(2/3). -/
private lemma stair_box_exponent_le {γ β P t x : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγP : γ < P)
    (ht : 0 ≤ t) (hxt : t ≤ x) (hx : x ≤ t + 1) :
    γ * x ^ (2 / 3 : ℝ) + β * x ^ (1 / 3 : ℝ) - P * t ^ (2 / 3 : ℝ) ≤
      γ + β + β ^ 2 / (2 * (P - γ)) - (P - γ) / 2 * t ^ (2 / 3 : ℝ) := by
  have hx0 : 0 ≤ x := ht.trans hxt
  have hκ : 0 < P - γ := sub_pos.2 hγP
  have hκ' : P - γ ≠ 0 := hκ.ne'
  have hsub : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → x ^ r ≤ t ^ r + 1 := fun r hr0 hr1 =>
    calc x ^ r ≤ (t + 1) ^ r := Real.rpow_le_rpow hx0 hx hr0
      _ ≤ t ^ r + 1 ^ r := Real.rpow_add_le_add_rpow ht zero_le_one hr0 hr1
      _ = t ^ r + 1 := by rw [Real.one_rpow]
  have h2 := hsub (2 / 3) (by norm_num) (by norm_num)
  have h1 := hsub (1 / 3) (by norm_num) (by norm_num)
  have hsq : (t ^ (1 / 3 : ℝ)) ^ 2 = t ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast ht]
    norm_num
  have hamgm : β * t ^ (1 / 3 : ℝ) ≤
      (P - γ) / 2 * t ^ (2 / 3 : ℝ) + β ^ 2 / (2 * (P - γ)) := by
    rw [← hsq]
    have h0 : 0 ≤ (P - γ) / 2 * (t ^ (1 / 3 : ℝ) - β / (P - γ)) ^ 2 := by positivity
    have e : (P - γ) / 2 * (t ^ (1 / 3 : ℝ) - β / (P - γ)) ^ 2 =
        (P - γ) / 2 * (t ^ (1 / 3 : ℝ)) ^ 2 + β ^ 2 / (2 * (P - γ)) - β * t ^ (1 / 3 : ℝ) := by
      field_simp <;> ring
    linarith
  have hA : γ * x ^ (2 / 3 : ℝ) ≤ γ * (t ^ (2 / 3 : ℝ) + 1) := mul_le_mul_of_nonneg_left h2 hγ
  have hB : β * x ^ (1 / 3 : ℝ) ≤ β * (t ^ (1 / 3 : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 hβ
  have e2 : (P - γ) / 2 * t ^ (2 / 3 : ℝ) =
      (P - γ) * t ^ (2 / 3 : ℝ) - (P - γ) / 2 * t ^ (2 / 3 : ℝ) := by ring
  linarith

/-- D15. A uniform bound on boxes: for σ₁ > 1 − 9π²/(2a³) there are K ≥ 0 and μ > 0 with
`stairMajorant a C s x` · e^(−π h_n) ≤ K exp(−μ (n − 1/2)^(2/3)) for σ₁ ≤ Re s ≤ σ₂,
|Im s| ≤ T, n ≥ 1 and n − 1/2 ≤ x ≤ n + 1/2. -/
theorem stairMajorant_box_le {a C σ₁ σ₂ T : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hσ₁ : 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < σ₁) :
    ∃ K μ : ℝ, 0 ≤ K ∧ 0 < μ ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → |s.im| ≤ T →
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (n : ℝ) - 1 / 2 ≤ x → x ≤ (n : ℝ) + 1 / 2 →
        stairMajorant a C s x * Real.exp (-(Real.pi * stairHeight a n)) ≤
          K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ))) := by
  have hc := stairConst_pos ha
  have ha0 : a ≠ 0 := ha.ne'
  have hP : a * (1 - σ₁) < Real.pi * stairConst a := by
    have e : Real.pi * stairConst a = a * (9 * Real.pi ^ 2 / (2 * a ^ 3)) := by
      rw [stairConst]
      field_simp <;> ring
    rw [e]
    exact mul_lt_mul_of_pos_left (by linarith) ha
  obtain ⟨γ, hγ0, hγ1, hγP⟩ : ∃ γ : ℝ, 0 ≤ γ ∧ a * (1 - σ₁) ≤ γ ∧ γ < Real.pi * stairConst a :=
    ⟨max (a * (1 - σ₁)) 0, le_max_right _ _, le_max_left _ _,
      max_lt hP (mul_pos Real.pi_pos hc)⟩
  obtain ⟨β, hβ0, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ 2 * a * stairConst a / 3 * T ≤ β :=
    ⟨max (2 * a * stairConst a / 3 * T) 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
      L = (|1 - σ₁| + |1 - σ₂|) * (2 * a * stairConst a ^ 2 / 9) + 1 / 2 := ⟨_, rfl⟩
  refine ⟨4 * a / 3 * C * Real.exp (L + (γ + β + β ^ 2 / (2 * (Real.pi * stairConst a - γ)))),
    (Real.pi * stairConst a - γ) / 2, by positivity, half_pos (sub_pos.2 hγP), ?_⟩
  intro s hs₁ hs₂ hT n hn x hx₁ hx₂
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ (n : ℝ) - 1 / 2 := by linarith
  have hx : 1 / 2 ≤ x := by linarith
  have hc0 : 0 ≤ 2 * a * stairConst a / 3 := by positivity
  have hK0 : 0 ≤ 2 * a * stairConst a ^ 2 / 9 := by positivity
  have habs : |1 - s.re| ≤ |1 - σ₁| + |1 - σ₂| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (1 - σ₂), le_abs_self (1 - σ₁), abs_nonneg (1 - σ₁),
      abs_nonneg (1 - σ₂)]
  have hγs : a * (1 - s.re) ≤ γ :=
    (mul_le_mul_of_nonneg_left (by linarith : 1 - s.re ≤ 1 - σ₁) ha.le).trans hγ1
  have hβs : 2 * a * stairConst a / 3 * |s.im| ≤ β :=
    (mul_le_mul_of_nonneg_left hT hc0).trans hβ
  have hLs : |1 - s.re| * (2 * a * stairConst a ^ 2 / 9) + 1 / 2 ≤ L := by
    rw [hL]
    linarith [mul_le_mul_of_nonneg_right habs hK0]
  have hbox := stairMajorant_le_of_bounds ha.le hC hx hγs hβs hLs
  have hexp := stair_box_exponent_le hγ0 hβ0 hγP ht hx₁ (by linarith)
  have hh : Real.pi * stairHeight a n =
      Real.pi * stairConst a * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ) := by
    rw [stairHeight]
    ring
  refine (mul_le_mul_of_nonneg_right hbox (Real.exp_pos _).le).trans ?_
  rw [mul_assoc (4 * a / 3 * C), mul_assoc (4 * a / 3 * C), ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  linarith [hexp, hh]

/-- D15. ρF_s on a horizontal edge: for n ≥ 1, x ≥ n − 1/2 and |y| = h_n,
‖ρ(z) F_s(z)‖ ≤ 2π/(1 − e^(−2π h₁)) · `stairMajorant a C s x` · e^(−π h_n) at z = x + iy. -/
theorem norm_stair_horizontal_le {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : (n : ℝ) - 1 / 2 ≤ x) (hy : |y| = stairHeight a n) :
    ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I) *
        stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * stairHeight a 1))) * stairMajorant a C s x *
        Real.exp (-(Real.pi * stairHeight a n)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hreg : |y| ≤ stairConst a * x ^ (2 / 3 : ℝ) := by
    rw [hy]
    exact stairHeight_le_rpow ha hn hx
  have hh1 : stairHeight a 1 ≤ |y| := by
    rw [hy]
    exact stairHeight_mono ha le_rfl hn
  have h1 := norm_cotKernel_mul_stairIntegrand_le ha hC s hx0 hreg (stairHeight_pos ha le_rfl) hh1
  rwa [hy] at h1

/-- D15. ρF_s on a vertical piece: for n ≥ 1 and h_n ≤ |y| ≤ h_(n+1),
‖ρ(z) F_s(z)‖ ≤ 2π · `stairMajorant a C s (n + 1/2)` · e^(−π h_n) at z = n + 1/2 + iy. -/
theorem norm_stair_vertical_le {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy₁ : stairHeight a n ≤ |y|) (hy₂ : |y| ≤ stairHeight a (n + 1)) :
    ‖cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * stairMajorant a C s ((n : ℝ) + 1 / 2) *
        Real.exp (-(Real.pi * stairHeight a n)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) + 1 / 2 := by linarith
  have hreg : |y| ≤ stairConst a * ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) := by
    rw [← stairHeight_succ]
    exact hy₂
  have h1 := norm_cotKernel_mul_stairIntegrand_half_le ha hC s (n := (n : ℤ))
    (x := (n : ℝ) + 1 / 2) (by simp) hx0 hreg
  refine h1.trans ?_
  have hM : 0 ≤ stairMajorant a C s ((n : ℝ) + 1 / 2) :=
    stairMajorant_nonneg ha.le (nonneg_of_bound hC) s hx0.le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg Real.two_pi_pos.le hM)
  have := mul_le_mul_of_nonneg_left hy₁ Real.pi_pos.le
  linarith

/-- e^(−v) ≤ 6/v³ for v > 0. -/
private lemma exp_neg_le_six_div {v : ℝ} (hv : 0 < v) : Real.exp (-v) ≤ 6 / v ^ 3 := by
  have h := Real.pow_div_factorial_le_exp v hv.le 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos v) (pow_pos hv 3)]
  linarith

/-- ∑ₙ exp(−μ (n − 1/2)^(2/3)) converges for μ > 0. -/
private lemma summable_exp_neg_stair {μ : ℝ} (hμ : 0 < μ) :
    Summable fun n : ℕ => Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ))) := by
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (24 / μ ^ 3)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  show ‖Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))‖ ≤ 24 / μ ^ 3 * (1 / (n : ℝ) ^ 2)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < (n : ℝ) - 1 / 2 := by linarith
  have hu : 0 < ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  have hcube : (((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)) ^ 3 = ((n : ℝ) - 1 / 2) ^ 2 := by
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hn0 : (0 : ℝ) < n := by linarith
  have hX : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1 / 2) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * n - 1) (by linarith : (0 : ℝ) ≤ n - 1)]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (exp_neg_le_six_div (mul_pos hμ hu)).trans ?_
  rw [mul_pow, hcube, div_mul_div_comm, mul_one,
    div_le_div_iff₀ (mul_pos (pow_pos hμ 3) (pow_pos ht 2))
      (mul_pos (pow_pos hμ 3) (pow_pos hn0 2))]
  nlinarith [mul_le_mul_of_nonneg_left hX (pow_pos hμ 3).le]

/-- D15. Summable stair majorants. Let σ₁ > 1 − 9π²/(2a³). There are M_n ≥ 0 with ∑ M_n < ∞
such that for every s with σ₁ ≤ Re s ≤ σ₂, |Im s| ≤ T and every n ≥ 1 the integrals of ρF_s
along the horizontal edges [n − 1/2, n + 1/2] × {±h_n} and along the vertical pieces
{n + 1/2} × [h_n, h_(n+1)] and {n + 1/2} × [−h_(n+1), −h_n] have norm at most M_n. -/
theorem stair_edge_majorant {a C σ₁ σ₂ T : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (hσ₁ : 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < σ₁) :
    ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ Summable M ∧
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → |s.im| ≤ T → ∀ n : ℕ, 1 ≤ n →
        (∀ y : ℝ, |y| = stairHeight a n →
          ‖∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2),
              cotKernel ((x : ℂ) + (y : ℂ) * Complex.I) *
                stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M n) ∧
        ‖∫ y in (stairHeight a n)..(stairHeight a (n + 1)),
            cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M n ∧
        ‖∫ y in (-stairHeight a (n + 1))..(-stairHeight a n),
            cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          M n := by
  have hC0 : 0 ≤ C := nonneg_of_bound hC
  obtain ⟨K, μ, hK, hμ, hbound⟩ := stairMajorant_box_le (σ₂ := σ₂) (T := T) ha hC0 hσ₁
  have hh1 : 0 < stairHeight a 1 := stairHeight_pos ha le_rfl
  have hq : Real.exp (-(2 * Real.pi * stairHeight a 1)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.two_pi_pos hh1))
  have hK₁ : 0 ≤ 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * stairHeight a 1))) :=
    div_nonneg Real.two_pi_pos.le (sub_pos.2 hq).le
  have hc := stairConst_pos ha
  have h2c : 0 ≤ 2 * Real.pi * stairConst a := mul_nonneg Real.two_pi_pos.le hc.le
  refine ⟨fun n => (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * stairHeight a 1))) +
      2 * Real.pi * stairConst a) * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))),
    fun n => mul_nonneg (add_nonneg hK₁ h2c) (mul_nonneg hK (Real.exp_pos _).le),
    ((summable_exp_neg_stair hμ).mul_left K).mul_left _, ?_⟩
  intro s hs₁ hs₂ hT n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : 0 ≤ K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ))) :=
    mul_nonneg hK (Real.exp_pos _).le
  have hmono : stairHeight a n ≤ stairHeight a (n + 1) :=
    stairHeight_mono ha hn (Nat.le_add_right n 1)
  have hpos : 0 < stairHeight a n := stairHeight_pos ha hn
  have hvert : ∀ y : ℝ, stairHeight a n ≤ |y| → |y| ≤ stairHeight a (n + 1) →
      ‖cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        2 * Real.pi * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))) := by
    intro y hy₁ hy₂
    refine (norm_stair_vertical_le ha hC s hn hy₁ hy₂).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hbound s hs₁ hs₂ hT n hn ((n : ℝ) + 1 / 2) (by linarith) le_rfl) Real.two_pi_pos.le
  have hvfin : 2 * Real.pi * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))) *
      |stairHeight a (n + 1) - stairHeight a n| ≤
      (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * stairHeight a 1))) +
        2 * Real.pi * stairConst a) * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))) := by
    calc 2 * Real.pi * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))) *
          |stairHeight a (n + 1) - stairHeight a n|
        ≤ 2 * Real.pi * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))) *
            stairConst a :=
          mul_le_mul_of_nonneg_left (stairHeight_succ_sub_le ha hn)
            (mul_nonneg Real.two_pi_pos.le hE)
      _ = 2 * Real.pi * stairConst a * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))) := by
          ring
      _ ≤ (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * stairHeight a 1))) +
            2 * Real.pi * stairConst a) * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁) hE
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * stairHeight a 1))) *
        (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ))))) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      refine (norm_stair_horizontal_le ha hC s hn hx.1.le hy).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbound s hs₁ hs₂ hT n hn x hx.1.le hx.2) hK₁
    · rw [show (n : ℝ) + 1 / 2 - ((n : ℝ) - 1 / 2) = 1 by ring, abs_one, mul_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h2c) hE
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * Real.pi * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ))))) ?_).trans hvfin
    intro y hy
    rw [Set.uIoc_of_le hmono] at hy
    have hy0 : 0 < y := hpos.trans hy.1
    exact hvert y (by rw [abs_of_pos hy0]; exact hy.1.le) (by rw [abs_of_pos hy0]; exact hy.2)
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * Real.pi * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ))))) ?_).trans ?_
    · intro y hy
      rw [Set.uIoc_of_le (neg_le_neg hmono)] at hy
      have hy0 : y < 0 := hy.2.trans_lt (neg_lt_zero.2 hpos)
      exact hvert y (by rw [abs_of_neg hy0]; linarith [hy.2])
        (by rw [abs_of_neg hy0]; linarith [hy.1])
    · rw [show -stairHeight a n - -stairHeight a (n + 1) =
          stairHeight a (n + 1) - stairHeight a n by ring]
      exact hvfin

/-!
# D16 · Right edge (Lemma 4.1, estimates)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. When the cells 1 ≤ n ≤ N are summed, one
full vertical side is left over at B = N + 1/2, |y| ≤ h_N = c(N − 1/2)^(2/3). The paper bounds its
residual integral for σ = Re s > 1 by a constant times
B^(−1/3) e^(−a(σ−1)B^(2/3)) ∫ e^(−π|y|/2) dy, which tends to 0.

Proved here (unconditional; a > 0 and ‖g(v)‖ ≤ C eᵛ for every real v):

* `stairMajorant_le_exp_of_one_lt`: if σ = Re s > 1, there is K ≥ 0 with
  `stairMajorant a C s x` ≤ K exp(−(a(σ − 1)/2) x^(2/3)) for every x ≥ 1/2. The D14 term
  (2ac/3)|τ| x^(1/3) is absorbed by βu ≤ (κ/2)u² + β²/(2κ), κ = a(σ − 1), at the cost of half the
  exponent.
* `norm_stair_right_edge_le`: for every complex s and n ≥ 1 the integral of ρF_s over
  {n + 1/2} × [−h_n, h_n] has norm at most 4π h_n · `stairMajorant a C s (n + 1/2)`: the kernel
  constant 2π of the half-integer line (D14) times the length 2h_n.
* `tendsto_stair_right_edge`: for Re s > 1 that integral tends to 0 as n → ∞.

The rate obtained this way, a constant times x^(2/3) exp(−(a(σ − 1)/2) x^(2/3)) at x = n + 1/2, is
weaker than the paper's, which keeps the decay in y inside the integral. The proof of Lemma 4.1 uses
only the limit. Nothing in the paper was contradicted.

Not proved here: the telescoped continuation (D10) and Lemma 4.1 itself (D3).
-/

/-- D16. For σ = Re s > 1 the D14 factor decays: there is K ≥ 0 with
`stairMajorant a C s x` ≤ K exp(−(a(σ − 1)/2) x^(2/3)) for every x ≥ 1/2. -/
theorem stairMajorant_le_exp_of_one_lt {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {s : ℂ}
    (hs : 1 < s.re) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 / 2 ≤ x →
      stairMajorant a C s x ≤ K * Real.exp (-(a * (s.re - 1) / 2 * x ^ (2 / 3 : ℝ))) := by
  have hc := stairConst_pos ha
  have hκ : 0 < a * (s.re - 1) := mul_pos ha (sub_pos.2 hs)
  obtain ⟨β, hβ0, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ 2 * a * stairConst a / 3 * |s.im| ≤ β :=
    ⟨2 * a * stairConst a / 3 * |s.im|, by positivity, le_rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, |1 - s.re| * (2 * a * stairConst a ^ 2 / 9) + 1 / 2 ≤ L :=
    ⟨_, le_rfl⟩
  refine ⟨4 * a / 3 * C *
    Real.exp (L + (0 + β + β ^ 2 / (2 * (a * (s.re - 1) - 0)))), by positivity, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hbox := stairMajorant_le_of_bounds (s := s) (γ := a * (1 - s.re)) ha.le hC hx le_rfl hβ hL
  have hexp := stair_box_exponent_le (γ := 0) (P := a * (s.re - 1)) (t := x) (x := x)
    le_rfl hβ0 hκ hx0 le_rfl (by linarith)
  have e1 : a * (1 - s.re) * x ^ (2 / 3 : ℝ) = -(a * (s.re - 1) * x ^ (2 / 3 : ℝ)) := by ring
  have e2 : (a * (s.re - 1) - 0) / 2 * x ^ (2 / 3 : ℝ) =
      a * (s.re - 1) / 2 * x ^ (2 / 3 : ℝ) := by ring
  refine hbox.trans ?_
  rw [mul_assoc (4 * a / 3 * C), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [e2, zero_mul, zero_add] at hexp
  rw [e1]
  linarith

/-- D16. The right edge left over after n cells: for n ≥ 1 and every complex s, the integral of ρF_s
over {n + 1/2} × [−h_n, h_n] has norm at most 4π h_n · `stairMajorant a C s (n + 1/2)`. -/
theorem norm_stair_right_edge_le {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖∫ y in (-stairHeight a n)..(stairHeight a n),
        cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      4 * Real.pi * stairHeight a n * stairMajorant a C s ((n : ℝ) + 1 / 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) + 1 / 2 := by linarith
  have hpos : 0 < stairHeight a n := stairHeight_pos ha hn
  have hle : -stairHeight a n ≤ stairHeight a n := by linarith
  have hM : 0 ≤ stairMajorant a C s ((n : ℝ) + 1 / 2) :=
    stairMajorant_nonneg ha.le (nonneg_of_bound hC) s hx0.le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * Real.pi * stairMajorant a C s ((n : ℝ) + 1 / 2)) ?_).trans ?_
  · intro y hy
    rw [Set.uIoc_of_le hle] at hy
    have hyn : |y| ≤ stairHeight a n := abs_le.2 ⟨hy.1.le, hy.2⟩
    have hreg : |y| ≤ stairConst a * ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) :=
      hyn.trans (stairHeight_le_rpow ha hn (by linarith))
    refine (norm_cotKernel_mul_stairIntegrand_half_le ha hC s (n := (n : ℤ))
      (x := (n : ℝ) + 1 / 2) (by simp) hx0 hreg).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg Real.two_pi_pos.le hM)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (abs_nonneg y))))
  · rw [sub_neg_eq_add, abs_of_pos (add_pos hpos hpos)]
    exact le_of_eq (by ring)

/-- D16. For Re s > 1 the integral of ρF_s along the full right edge {n + 1/2} × [−h_n, h_n],
h_n = c(n − 1/2)^(2/3), tends to 0 as n → ∞. -/
theorem tendsto_stair_right_edge {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto (fun n : ℕ => ∫ y in (-stairHeight a n)..(stairHeight a n),
        cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
  have hC0 : 0 ≤ C := nonneg_of_bound hC
  have hc := stairConst_pos ha
  obtain ⟨K, hK, hbound⟩ := stairMajorant_le_exp_of_one_lt ha hC0 hs
  have hκ : 0 < a * (s.re - 1) / 2 := half_pos (mul_pos ha (sub_pos.2 hs))
  have hv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h0 : Filter.Tendsto (fun v : ℝ => v * Real.exp (-(a * (s.re - 1) / 2 * v)))
      Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a * (s.re - 1) / 2) hκ
    simpa only [Real.rpow_one, neg_mul] using h
  have hlim : Filter.Tendsto (fun n : ℕ => 4 * Real.pi * stairConst a * K *
      (((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) *
        Real.exp (-(a * (s.re - 1) / 2 * ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)))))
      Filter.atTop (nhds 0) := by
    have h := (h0.comp hv).const_mul (4 * Real.pi * stairConst a * K)
    rw [mul_zero] at h
    exact h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  have hM : 0 ≤ stairMajorant a C s ((n : ℝ) + 1 / 2) :=
    stairMajorant_nonneg ha.le hC0 s (by linarith)
  have hh : stairHeight a n ≤ stairConst a * ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) :=
    stairHeight_le_rpow ha hn (by linarith)
  refine (norm_stair_right_edge_le ha hC s hn).trans ?_
  calc 4 * Real.pi * stairHeight a n * stairMajorant a C s ((n : ℝ) + 1 / 2)
      ≤ 4 * Real.pi * (stairConst a * ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)) *
          (K * Real.exp (-(a * (s.re - 1) / 2 * ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) (hbound _ hx) hM
          (by positivity)
    _ = 4 * Real.pi * stairConst a * K * (((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ) *
          Real.exp (-(a * (s.re - 1) / 2 * ((n : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)))) := by ring

/-!
# D9 · Staircase estimates on compact sets (Lemma 4.1, estimates)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1: with c = 9π/(2a²) the leading coefficient
a(1 − σ) − 9π²/(2a²) is strictly negative on compact subsets of the half-plane
Re s > 1 − 9π²/(2a³), which gives a summable majorant and locally uniform convergence of the
residual integrals. The parts are D13 (the phase p(z) = a z^(2/3)), D14 (the pointwise bound for
ρF_s), D15 (summable majorants for s in boxes) and D16 (the right edge for Re s > 1).

Proved here (unconditional; a > 0 and ‖g(v)‖ ≤ C eᵛ for every real v):

* `stair_integrand_majorant`: the pointwise companion of `stair_edge_majorant`. If
  σ₁ > 1 − 9π²/(2a³), there are M_n ≥ 0 with ∑ M_n < ∞ such that ‖ρ(z)F_s(z)‖ ≤ M_n for every s with
  σ₁ ≤ Re s ≤ σ₂ and |Im s| ≤ T, every n ≥ 1 and every z on the horizontal edges
  [n − 1/2, n + 1/2] × {±h_n} or on the vertical pieces {n + 1/2} × ±[h_n, h_(n+1)].
* `stair_integrand_compact_majorant` and `stair_edge_compact_majorant`: the same bound for the
  integrand, and the bound of D15 for the four edge integrals, uniformly for s in a compact subset
  of Re s > 1 − 9π²/(2a³). A compact subset lies in a box: the continuous function Re s has a lower
  bound σ₁ > 1 − 9π²/(2a³) on it, and |Re s| and |Im s| are at most a bound for ‖s‖.

For Re s > 1 the full right edge tends to 0 by D16 (`tendsto_stair_right_edge`). Nothing in the
paper was contradicted or weakened. The paper's contour follows the curves x ± i c x^(2/3); the
rectangles used here are a staircase inside that region.

Not proved here: the telescoped continuation (D10) and Lemma 4.1 itself (D3).
-/

/-- D9. Summable majorant for the integrand on boxes. Let σ₁ > 1 − 9π²/(2a³). There are M_n ≥ 0 with
∑ M_n < ∞ such that for σ₁ ≤ Re s ≤ σ₂, |Im s| ≤ T and n ≥ 1, ‖ρ(z)F_s(z)‖ ≤ M_n at every point z of
the horizontal edges [n − 1/2, n + 1/2] × {±h_n} and of the vertical pieces
{n + 1/2} × ±[h_n, h_(n+1)]. -/
theorem stair_integrand_majorant {a C σ₁ σ₂ T : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (hσ₁ : 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < σ₁) :
    ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ Summable M ∧
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → |s.im| ≤ T → ∀ n : ℕ, 1 ≤ n →
        (∀ x y : ℝ, (n : ℝ) - 1 / 2 ≤ x → x ≤ (n : ℝ) + 1 / 2 → |y| = stairHeight a n →
          ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I) *
              stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M n) ∧
        ∀ y : ℝ, stairHeight a n ≤ |y| → |y| ≤ stairHeight a (n + 1) →
          ‖cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            M n := by
  have hC0 : 0 ≤ C := nonneg_of_bound hC
  obtain ⟨K, μ, hK, hμ, hbound⟩ := stairMajorant_box_le (σ₂ := σ₂) (T := T) ha hC0 hσ₁
  have hh1 : 0 < stairHeight a 1 := stairHeight_pos ha le_rfl
  have hq : Real.exp (-(2 * Real.pi * stairHeight a 1)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.two_pi_pos hh1))
  have hK₁ : 0 ≤ 2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * stairHeight a 1))) :=
    div_nonneg Real.two_pi_pos.le (sub_pos.2 hq).le
  have h2π : 0 ≤ 2 * Real.pi := Real.two_pi_pos.le
  refine ⟨fun n => (2 * Real.pi / (1 - Real.exp (-(2 * Real.pi * stairHeight a 1))) +
      2 * Real.pi) * (K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))),
    fun n => mul_nonneg (add_nonneg hK₁ h2π) (mul_nonneg hK (Real.exp_pos _).le),
    ((summable_exp_neg_stair hμ).mul_left K).mul_left _, ?_⟩
  intro s hs₁ hs₂ hT n hn
  have hE : 0 ≤ K * Real.exp (-(μ * ((n : ℝ) - 1 / 2) ^ (2 / 3 : ℝ))) :=
    mul_nonneg hK (Real.exp_pos _).le
  refine ⟨fun x y hx₁ hx₂ hy => ?_, fun y hy₁ hy₂ => ?_⟩
  · refine (norm_stair_horizontal_le ha hC s hn hx₁ hy).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hbound s hs₁ hs₂ hT n hn x hx₁ hx₂) hK₁).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h2π) hE)
  · refine (norm_stair_vertical_le ha hC s hn hy₁ hy₂).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (hbound s hs₁ hs₂ hT n hn ((n : ℝ) + 1 / 2) (by linarith) le_rfl) h2π).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁) hE)

/-- A compact subset of {Re s > θ} lies in a box σ₁ ≤ Re s ≤ R, |Im s| ≤ R with σ₁ > θ. -/
private lemma exists_box_of_isCompact {S : Set ℂ} (hS : IsCompact S) {θ : ℝ}
    (hθ : ∀ s ∈ S, θ < s.re) :
    ∃ σ₁ R : ℝ, θ < σ₁ ∧ ∀ s ∈ S, σ₁ ≤ s.re ∧ s.re ≤ R ∧ |s.im| ≤ R := by
  obtain ⟨σ₁, hσ₁, hre⟩ := hS.exists_forall_le' Complex.continuous_re.continuousOn hθ
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  exact ⟨σ₁, R, hσ₁, fun s hs => ⟨hre s hs, (Complex.re_le_norm s).trans (hR s hs),
    (Complex.abs_im_le_norm s).trans (hR s hs)⟩⟩

/-- D9. Summable majorant for the integrand on compact sets. For a compact subset S of the
half-plane Re s > 1 − 9π²/(2a³) there are M_n ≥ 0 with ∑ M_n < ∞ such that for s ∈ S and n ≥ 1,
‖ρ(z)F_s(z)‖ ≤ M_n at every point z of the horizontal edges [n − 1/2, n + 1/2] × {±h_n} and of the
vertical pieces {n + 1/2} × ±[h_n, h_(n+1)]. -/
theorem stair_integrand_compact_majorant {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {S : Set ℂ} (hS : IsCompact S)
    (hSre : ∀ s ∈ S, 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re) :
    ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ Summable M ∧ ∀ s ∈ S, ∀ n : ℕ, 1 ≤ n →
        (∀ x y : ℝ, (n : ℝ) - 1 / 2 ≤ x → x ≤ (n : ℝ) + 1 / 2 → |y| = stairHeight a n →
          ‖cotKernel ((x : ℂ) + (y : ℂ) * Complex.I) *
              stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M n) ∧
        ∀ y : ℝ, stairHeight a n ≤ |y| → |y| ≤ stairHeight a (n + 1) →
          ‖cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            M n := by
  obtain ⟨σ₁, R, hσ₁, hbox⟩ := exists_box_of_isCompact hS hSre
  obtain ⟨M, hM0, hMs, hM⟩ := stair_integrand_majorant (σ₂ := R) (T := R) ha hC hσ₁
  exact ⟨M, hM0, hMs, fun s hs => hM s (hbox s hs).1 (hbox s hs).2.1 (hbox s hs).2.2⟩

/-- D9. Summable majorant for the edge integrals on compact sets. For a compact subset S of the
half-plane Re s > 1 − 9π²/(2a³) there are M_n ≥ 0 with ∑ M_n < ∞ such that for s ∈ S and n ≥ 1 the
integrals of ρF_s along the horizontal edges [n − 1/2, n + 1/2] × {±h_n} and along the vertical
pieces {n + 1/2} × [h_n, h_(n+1)] and {n + 1/2} × [−h_(n+1), −h_n] have norm at most M_n. -/
theorem stair_edge_compact_majorant {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {S : Set ℂ} (hS : IsCompact S)
    (hSre : ∀ s ∈ S, 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re) :
    ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ Summable M ∧ ∀ s ∈ S, ∀ n : ℕ, 1 ≤ n →
        (∀ y : ℝ, |y| = stairHeight a n →
          ‖∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2),
              cotKernel ((x : ℂ) + (y : ℂ) * Complex.I) *
                stairIntegrand a g s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M n) ∧
        ‖∫ y in (stairHeight a n)..(stairHeight a (n + 1)),
            cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M n ∧
        ‖∫ y in (-stairHeight a (n + 1))..(-stairHeight a n),
            cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          M n := by
  obtain ⟨σ₁, R, hσ₁, hbox⟩ := exists_box_of_isCompact hS hSre
  obtain ⟨M, hM0, hMs, hM⟩ := stair_edge_majorant (σ₂ := R) (T := R) ha hC hσ₁
  exact ⟨M, hM0, hMs, fun s hs => hM s (hbox s hs).1 (hbox s hs).2.1 (hbox s hs).2.2⟩

/-!
# D18 · Telescoped cell sum (Lemma 4.1, assembly)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. The paper integrates π cot(πz) F_s(z)
once around the whole region 1/2 ≤ x ≤ N + 1/2 between the curves x ± i c x^(2/3). Mathlib has
Cauchy's theorem only for rectangles, so the roadmap replaces that region by a staircase of cells
[n − 1/2, n + 1/2] × [−h_n, h_n], 1 ≤ n ≤ N, applies the cell identity of D8 to each and adds. Two
neighbouring cells share part of the vertical line x = n + 1/2; what is left of it are the two
vertical pieces {n + 1/2} × [h_n, h_(n+1)] and {n + 1/2} × [−h_(n+1), −h_n].

Notation, for F : ℂ → ℂ and heights h : ℕ → ℝ (ρ is `cotKernel`):

* `stairEdge F x h` is ∫ from −h to h of ρ(x + iy) F(x + iy) dy (the vertical segment
  {x} × [−h, h], upwards);
* `stairHorizontal h F n` is ∫ρF along the bottom edge [n − 1/2, n + 1/2] × {−h_n} minus ∫ρF along
  the top edge [n − 1/2, n + 1/2] × {h_n}, both integrated in x from n − 1/2 to n + 1/2;
* `stairResidual h F n` is `stairHorizontal h F n` minus i times the integrals of ρF(n + 1/2 + iy)
  over y from h_n to h_(n+1) and from −h_(n+1) to −h_n.

Proved here (unconditional):

* `stair_cell_identity`: for F complex differentiable on Re z > 0, n ≥ 1 and h_n > 0,
  F(n) = ∫ from n − 1/2 to n + 1/2 of F + (2πi)⁻¹ (H_n + i E(n + 1/2, h_n) − i E(n − 1/2, h_n)),
  with H_n = `stairHorizontal h F n` and E = `stairEdge F` (D8 in this notation).
* `stairEdge_succ`: E(n + 1/2, h_(n+1)) = E(n + 1/2, h_n) plus the two vertical pieces at n + 1/2
  (for F continuous on Re z > 0; ρ is interval integrable on the half-integer lines).
* `stair_telescope`: for F complex differentiable on Re z > 0, h_n > 0 for n ≥ 1 and N ≥ 1,
  ∑_{n=1}^N F(n) = ∫ from 1/2 to N + 1/2 of F
    + (2πi)⁻¹ (∑_{n=1}^{N−1} R_n + H_N + i E(N + 1/2, h_N) − i E(1/2, h_1)),
  with R_n = `stairResidual h F n`. The right edge has the height h_N of the last cell, as in D16.
* `stair_telescope_residual`: the same with ∑_{n=1}^N R_n and the right edge E(N + 1/2, h_(N+1)).
* `stairIntegrand_telescope`: `stair_telescope` for F_s(z) = p′(z) A(p(z)) e^(−s p(z)) (D14) and
  h_n = c(n − 1/2)^(2/3) (`stairHeight`, D15), for every complex s.

Nothing in the paper was contradicted or weakened; the staircase replaces the paper's curved
contour, as in D9.

Not proved here: that the residuals and the left edge are holomorphic in s and that ∑ R_n(s)
converges locally uniformly on Re s > 1 − 9π²/(2a³) (D19), the identification on Re s > 1 by the
substitution u = p(x) and the limit N → ∞ (D20), the telescoped continuation itself (D10) and
Lemma 4.1 (D3).
-/

/-- The integral of ρF up the vertical segment {x} × [−h, h]:
∫ from −h to h of ρ(x + iy) F(x + iy) dy, with ρ = `cotKernel`. -/
def stairEdge (F : ℂ → ℂ) (x h : ℝ) : ℂ :=
  ∫ y in (-h)..h, cotKernel ((x : ℂ) + (y : ℂ) * Complex.I) * F ((x : ℂ) + (y : ℂ) * Complex.I)

/-- The horizontal edges of the n-th stair cell: ∫ρF along [n − 1/2, n + 1/2] × {−h_n} minus ∫ρF
along [n − 1/2, n + 1/2] × {h_n}, both integrated in x from n − 1/2 to n + 1/2. -/
def stairHorizontal (h : ℕ → ℝ) (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  (∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2),
      cotKernel ((x : ℂ) + ((-h n : ℝ) : ℂ) * Complex.I) *
        F ((x : ℂ) + ((-h n : ℝ) : ℂ) * Complex.I)) -
    ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2),
      cotKernel ((x : ℂ) + ((h n : ℝ) : ℂ) * Complex.I) *
        F ((x : ℂ) + ((h n : ℝ) : ℂ) * Complex.I)

/-- The residual of the n-th stair cell: its horizontal edges (`stairHorizontal`) minus i times the
integrals of ρF along the vertical pieces {n + 1/2} × [h_n, h_(n+1)] and
{n + 1/2} × [−h_(n+1), −h_n]. -/
def stairResidual (h : ℕ → ℝ) (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  stairHorizontal h F n - Complex.I *
    ((∫ y in (h n)..(h (n + 1)),
        cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          F ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      ∫ y in (-h (n + 1))..(-h n),
        cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          F ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))

/-- D18. The cell identity of D8 for the n-th stair cell, n ≥ 1, with h_n > 0 and F complex
differentiable on Re z > 0: F(n) = ∫ from n − 1/2 to n + 1/2 of F
+ (2πi)⁻¹ (H_n + i E(n + 1/2, h_n) − i E(n − 1/2, h_n)). -/
theorem stair_cell_identity {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (hh : 0 < h n) :
    F n = (∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), F x) +
      (2 * Real.pi * Complex.I)⁻¹ * (stairHorizontal h F n +
        Complex.I * stairEdge F ((n : ℝ) + 1 / 2) (h n) -
        Complex.I * stairEdge F ((n : ℝ) - 1 / 2) (h n)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n : ℝ) - 1 / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  have hsub : Set.uIcc (((n : ℤ) : ℝ) - 1 / 2) (((n : ℤ) : ℝ) + 1 / 2) ×ℂ
      Set.uIcc (-h n) (h n) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    have hre := (Complex.mem_reProdIm.1 hz).1
    rw [Int.cast_natCast, Set.uIcc_of_le hle] at hre
    show 0 < z.re
    linarith [hre.1]
  have key := cotKernel_cell_quadrature (n : ℤ) hh (hF.mono hsub)
  simp only [Int.cast_natCast] at key
  rw [key]
  simp only [rectBoundary, stairHorizontal, stairEdge, smul_eq_mul]

/-- On the line x = n + 1/2, ρF is interval integrable in y over every interval, for F continuous
on Re z > 0. -/
private lemma intervalIntegrable_stair_vertical {F : ℂ → ℂ}
    (hF : ContinuousOn F {z : ℂ | 0 < z.re}) (n : ℕ) (s t : ℝ) :
    IntervalIntegrable (fun y : ℝ =>
      cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        F ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume s t := by
  have hγ : Continuous fun y : ℝ => ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    fun_prop
  have hre : ∀ y : ℝ,
      ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = (n : ℝ) + 1 / 2 := fun y => by
    simp
  have hle : (n : ℝ) - 1 / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  have hnre : ((n : ℤ) : ℂ).re = (n : ℝ) := by simp
  have hk : IntervalIntegrable
      (fun y : ℝ => cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume s t := by
    refine intervalIntegrable_cotKernel_path (n := (n : ℤ)) hγ (fun y _ => ?_) (fun y _ => ?_)
      (intervalIntegrable_sign_vertical _ s t)
    · show ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ∈
        Set.uIcc (((n : ℤ) : ℝ) - 1 / 2) (((n : ℤ) : ℝ) + 1 / 2)
      rw [hre, Int.cast_natCast, Set.uIcc_of_le hle]
      exact ⟨by linarith, le_rfl⟩
    · intro e
      have e' : ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = ((n : ℤ) : ℂ).re :=
        congrArg Complex.re e
      rw [hre, hnre] at e'
      linarith
  have hmaps : Set.MapsTo (fun y : ℝ => ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (Set.uIcc s t) {z : ℂ | 0 < z.re} := fun y _ => by
    show 0 < ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re
    rw [hre]
    positivity
  exact hk.mul_continuousOn (hF.comp hγ.continuousOn hmaps)

/-- D18. On the line x = n + 1/2 the side of height h_(n+1) is the side of height h_n plus the two
vertical pieces {n + 1/2} × [h_n, h_(n+1)] and {n + 1/2} × [−h_(n+1), −h_n], for F continuous on
Re z > 0. -/
theorem stairEdge_succ {F : ℂ → ℂ} (hF : ContinuousOn F {z : ℂ | 0 < z.re}) (h : ℕ → ℝ)
    (n : ℕ) :
    stairEdge F ((n : ℝ) + 1 / 2) (h (n + 1)) =
      stairEdge F ((n : ℝ) + 1 / 2) (h n) +
        ((∫ y in (h n)..(h (n + 1)),
            cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              F ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
          ∫ y in (-h (n + 1))..(-h n),
            cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              F ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
  have hI := intervalIntegrable_stair_vertical hF n
  simp only [stairEdge]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI (-h (n + 1)) (-h n))
      (hI (-h n) (h (n + 1))),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (-h n) (h n)) (hI (h n) (h (n + 1)))]
  ring

/-- D18. The telescoped cell sum. For F complex differentiable on Re z > 0, heights h_n > 0 for
n ≥ 1 and N ≥ 1: ∑_{n=1}^N F(n) = ∫ from 1/2 to N + 1/2 of F
+ (2πi)⁻¹ (∑_{n=1}^{N−1} R_n + H_N + i E(N + 1/2, h_N) − i E(1/2, h_1)), with R_n =
`stairResidual h F n`, H_N = `stairHorizontal h F N` and E = `stairEdge F`. -/
theorem stair_telescope {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    {h : ℕ → ℝ} (hh : ∀ n, 1 ≤ n → 0 < h n) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, F n = (∫ x in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), F x) +
      (2 * Real.pi * Complex.I)⁻¹ * (∑ n ∈ Finset.Ico 1 N, stairResidual h F n +
        stairHorizontal h F N + Complex.I * stairEdge F ((N : ℝ) + 1 / 2) (h N) -
        Complex.I * stairEdge F (1 / 2) (h 1)) := by
  have hFc := hF.continuousOn
  have hreal : ∀ s t : ℝ, 0 < s → 0 < t →
      IntervalIntegrable (fun x : ℝ => F (x : ℂ)) volume s t := by
    intro s t hs ht
    have hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ)) (Set.uIcc s t) {z : ℂ | 0 < z.re} :=
      fun x hx => by
        show 0 < (x : ℂ).re
        rw [Complex.ofReal_re]
        rcases Set.mem_uIcc.1 hx with h' | h'
        · linarith [h'.1]
        · linarith [h'.1]
    exact (hFc.comp Complex.continuous_ofReal.continuousOn hmaps).intervalIntegrable
  induction N, hN using Nat.le_induction with
  | base =>
    have key := stair_cell_identity hF h (n := 1) le_rfl (hh 1 le_rfl)
    rw [show ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 by norm_num] at key
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, key]
    ring
  | succ N hN ih =>
    have key := stair_cell_identity hF h (n := N + 1) (by omega) (hh (N + 1) (by omega))
    have e : ((N + 1 : ℕ) : ℝ) - 1 / 2 = (N : ℝ) + 1 / 2 := by push_cast; ring
    rw [e] at key
    have hab : 1 ≤ N + 1 := by omega
    have h1 : (0 : ℝ) < 1 / 2 := by norm_num
    have h2 : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
    have h3 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
    rw [Finset.sum_Icc_succ_top hab, Finset.sum_Ico_succ_top hN, ih, key, stairEdge_succ hFc h N,
      ← intervalIntegral.integral_add_adjacent_intervals (hreal _ _ h1 h2) (hreal _ _ h2 h3)]
    simp only [stairResidual]
    ring

/-- D18. The telescoped cell sum with every residual: for F complex differentiable on Re z > 0,
heights h_n > 0 for n ≥ 1 and N ≥ 1, ∑_{n=1}^N F(n) = ∫ from 1/2 to N + 1/2 of F
+ (2πi)⁻¹ (∑_{n=1}^N R_n + i E(N + 1/2, h_(N+1)) − i E(1/2, h_1)). -/
theorem stair_telescope_residual {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    {h : ℕ → ℝ} (hh : ∀ n, 1 ≤ n → 0 < h n) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, F n = (∫ x in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), F x) +
      (2 * Real.pi * Complex.I)⁻¹ * (∑ n ∈ Finset.Icc 1 N, stairResidual h F n +
        Complex.I * stairEdge F ((N : ℝ) + 1 / 2) (h (N + 1)) -
        Complex.I * stairEdge F (1 / 2) (h 1)) := by
  have hsum : ∑ n ∈ Finset.Icc 1 N, stairResidual h F n =
      ∑ n ∈ Finset.Ico 1 N, stairResidual h F n + stairResidual h F N := by
    rw [← Finset.Ico_add_one_right_eq_Icc 1 N, Finset.sum_Ico_succ_top hN]
  rw [stair_telescope hF hh hN, hsum, stairEdge_succ hF.continuousOn h N]
  simp only [stairResidual]
  ring

/-- D18 for Lemma 4.1. The telescoped cell sum for F_s(z) = p′(z) A(p(z)) e^(−s p(z)), with A the
Gaussian convolution of g and p(z) = a z^(2/3), on the stair heights h_n = c(n − 1/2)^(2/3),
c = 9π/(2a²), for every complex s and N ≥ 1. -/
theorem stairIntegrand_telescope {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {N : ℕ}
    (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, stairIntegrand a g s n =
      (∫ x in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), stairIntegrand a g s x) +
      (2 * Real.pi * Complex.I)⁻¹ *
        (∑ n ∈ Finset.Ico 1 N, stairResidual (stairHeight a) (stairIntegrand a g s) n +
          stairHorizontal (stairHeight a) (stairIntegrand a g s) N +
          Complex.I * stairEdge (stairIntegrand a g s) ((N : ℝ) + 1 / 2) (stairHeight a N) -
          Complex.I * stairEdge (stairIntegrand a g s) (1 / 2) (stairHeight a 1)) :=
  stair_telescope (differentiableOn_stairIntegrand a hg hC s)
    (fun _ hn => stairHeight_pos ha hn) hN

/-!
# D19 · Holomorphic residual (Lemma 4.1, assembly)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. After the cells are summed (D18), the
continuation of the quadrature error is built from the residual integrals R_n(s), the left edge
E(1/2, h₁)(s) and the integral of A(u) e^(−su) over [0, p(1/2)]. The paper uses that these are
holomorphic in s and that the residual series converges locally uniformly on
Re s > 1 − 9π²/(2a³) (the summable majorant of D9), so its sum is holomorphic there.

Notation as in D14, D15 and D18: F_s(z) = p′(z) A(p(z)) e^(−s p(z)) is `stairIntegrand a g s`,
h_n = c(n − 1/2)^(2/3) is `stairHeight a n`, E(x, h) is `stairEdge`, H_n is `stairHorizontal` and
R_n is `stairResidual`; ρ is `cotKernel`. The residual series is ∑_{n ≥ 1} R_n(s), written
∑' n, R_(n+1)(s) over n : ℕ.

Proved here (unconditional; g a.e.-strongly measurable with ‖g(v)‖ ≤ C eᵛ where it occurs):

* `hasDerivAt_integral_mul_exp`, `differentiable_integral_mul_exp`: if k is interval integrable on
  [α, β] and q is continuous on [α, β], then s ↦ ∫ from α to β of k(y) e^(−s q(y)) dy is entire,
  with derivative ∫ from α to β of k(y) e^(−s q(y)) (−q(y)) dy. On the unit ball about s₀ the
  derivative of the integrand is at most ‖k(y)‖ e^((‖s₀‖ + 1) B) B, with B a bound for |q| on
  [α, β], so the integral may be differentiated under the integral sign.
* `stairIntegrand_eq_mul_exp`: F_s(z) = F_0(z) e^(−s p(z)), so on every edge
  ρ(z)F_s(z) = [ρ(z)F_0(z)] e^(−s p(z)) has the form above, with q = p along the edge.
* `differentiable_stairEdge`: for every natural n and real h, s ↦ E(n + 1/2, h)(s) is entire
  (any real a); `differentiable_stairEdge_left`: the left edge s ↦ E(1/2, h)(s) is entire, in
  particular for h = h₁. The jump of sgn(Im z) at y = 0 is harmless, since only interval
  integrability of ρF_0 along the edge is used.
* `differentiable_stairHorizontal`, `differentiable_stairResidual`: for n ≥ 1 and h_n ≠ 0 (any
  heights h and any real a), s ↦ H_n(s) and s ↦ R_n(s) are entire; for h = `stairHeight a` with
  a > 0 the condition h_n ≠ 0 holds for every n ≥ 1.
* `differentiable_integral_gaussConv_mul_exp`: for all real α, β, s ↦ ∫ from α to β of
  A(u) e^(−su) du is entire; with α = 0 and β = a (1/2)^(2/3) = p(1/2) this is the third term.
* `stairResidual_compact_majorant`: for a > 0 and a compact set S in Re s > 1 − 9π²/(2a³) there
  are M_n ≥ 0 with ∑ M_n < ∞ and ‖R_n(s)‖ ≤ M_n for s ∈ S and n ≥ 1 (four times the edge majorant
  of D9, `stair_edge_compact_majorant`).
* `summable_stairResidual`: for Re s > 1 − 9π²/(2a³), ∑_{n ≥ 1} ‖R_n(s)‖ converges.
* `tendstoUniformlyOn_stairResidual`: the partial sums ∑_{n < N} R_(n+1)(s) converge to
  ∑_{n ≥ 1} R_n(s) uniformly on every such compact set S (Weierstrass M-test), that is, locally
  uniformly on the half-plane.
* `differentiableOn_tsum_stairResidual`: s ↦ ∑_{n ≥ 1} R_n(s) is holomorphic on
  Re s > 1 − 9π²/(2a³) (`Complex.differentiableOn_tsum_of_summable_norm` on the open disc of radius
  (Re s₀ − 1 + 9π²/(2a³))/2 about each s₀, whose closure lies in the half-plane).

Nothing in the paper was contradicted or weakened.

Not proved here: the identification on Re s > 1 by the substitution u = p(x) and the limit
N → ∞ (D20), the telescoped continuation itself (D10) and Lemma 4.1 (D3).
-/

/-- D19. Differentiation under the integral sign for an exponential factor: if k is interval
integrable on [α, β] and q is continuous on [α, β], then s ↦ ∫ from α to β of k(y) e^(−s q(y)) dy
has complex derivative ∫ from α to β of k(y) (e^(−s₀ q(y)) · (−q(y))) dy at every s₀. -/
theorem hasDerivAt_integral_mul_exp {k q : ℝ → ℂ} {α β : ℝ}
    (hk : IntervalIntegrable k volume α β) (hq : ContinuousOn q (Set.uIcc α β)) (s₀ : ℂ) :
    HasDerivAt (fun s : ℂ => ∫ y in α..β, k y * Complex.exp (-(s * q y)))
      (∫ y in α..β, k y * (Complex.exp (-(s₀ * q y)) * -q y)) s₀ := by
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hq
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB α Set.left_mem_uIcc)
  have hexp : ∀ s : ℂ, ContinuousOn (fun y => Complex.exp (-(s * q y))) (Set.uIcc α β) :=
    fun s => (continuousOn_const.fun_mul hq).fun_neg.cexp
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun y => Complex.exp (-(s * q y)))
      (volume.restrict (Set.uIoc α β)) := fun s =>
    ((hexp s).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hkm : AEStronglyMeasurable k (volume.restrict (Set.uIoc α β)) :=
    (intervalIntegrable_iff.1 hk).aestronglyMeasurable
  have hderiv : ContinuousOn (fun y => Complex.exp (-(s₀ * q y)) * -q y) (Set.uIcc α β) :=
    (hexp s₀).fun_mul hq.fun_neg
  have hbound : ∀ y ∈ Set.uIcc α β, ∀ s ∈ Metric.ball s₀ 1,
      ‖k y * (Complex.exp (-(s * q y)) * -q y)‖ ≤
        ‖k y‖ * (Real.exp ((‖s₀‖ + 1) * B) * B) := by
    intro y hy s hs
    have hqy := hB y hy
    have hs' : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have h1 := norm_sub_norm_le s s₀
      rw [Metric.mem_ball, dist_eq_norm] at hs
      linarith
    have hre : (-(s * q y)).re ≤ (‖s₀‖ + 1) * B := by
      calc (-(s * q y)).re ≤ ‖-(s * q y)‖ := Complex.re_le_norm _
        _ = ‖s‖ * ‖q y‖ := by rw [norm_neg, norm_mul]
        _ ≤ (‖s₀‖ + 1) * B := mul_le_mul hs' hqy (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.2 hre) hqy (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (s : ℂ) (y : ℝ) => k y * Complex.exp (-(s * q y)))
    (F' := fun (s : ℂ) (y : ℝ) => k y * (Complex.exp (-(s * q y)) * -q y))
    (x₀ := s₀) (bound := fun y : ℝ => ‖k y‖ * (Real.exp ((‖s₀‖ + 1) * B) * B))
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => hkm.fun_mul (hmeas s))
    (hk.mul_continuousOn (hexp s₀))
    (hkm.fun_mul ((hderiv.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc))
    (ae_of_all _ fun y hy s hs => hbound y (Set.uIoc_subset_uIcc hy) s hs)
    (hk.norm.mul_const _)
    (ae_of_all _ fun y _ s _ => ((hasDerivAt_mul_const (q y)).fun_neg.cexp).const_mul (k y))
  exact key.2

/-- D19. If k is interval integrable on [α, β] and q is continuous on [α, β], then
s ↦ ∫ from α to β of k(y) e^(−s q(y)) dy is entire. -/
theorem differentiable_integral_mul_exp {k q : ℝ → ℂ} {α β : ℝ}
    (hk : IntervalIntegrable k volume α β) (hq : ContinuousOn q (Set.uIcc α β)) :
    Differentiable ℂ (fun s : ℂ => ∫ y in α..β, k y * Complex.exp (-(s * q y))) := fun s₀ =>
  (hasDerivAt_integral_mul_exp hk hq s₀).differentiableAt

/-- D19. The dependence of F_s on s is the factor e^(−s p(z)): F_s(z) = F_0(z) e^(−s p(z)). -/
theorem stairIntegrand_eq_mul_exp (a : ℝ) (g : ℝ → ℂ) (s z : ℂ) :
    stairIntegrand a g s z =
      stairIntegrand a g 0 z * Complex.exp (-(s * samplePhase a z)) := by
  simp only [stairIntegrand, zero_mul, neg_zero, Complex.exp_zero, mul_one]

/-- Along a continuous path γ in Re z > 0 on which ρF_0 is interval integrable,
s ↦ ∫ ρ(γ(y)) F_s(γ(y)) dy is entire. -/
private lemma differentiable_integral_cotKernel_stair (a : ℝ) {g : ℝ → ℂ} {γ : ℝ → ℂ}
    (hγ : Continuous γ) {α β : ℝ} (hre : ∀ y ∈ Set.uIcc α β, 0 < (γ y).re)
    (hk : IntervalIntegrable (fun y => cotKernel (γ y) * stairIntegrand a g 0 (γ y)) volume α β) :
    Differentiable ℂ (fun s : ℂ => ∫ y in α..β, cotKernel (γ y) * stairIntegrand a g s (γ y)) := by
  have hp : ContinuousOn (fun y => samplePhase a (γ y)) (Set.uIcc α β) := by
    have hc : ContinuousOn (samplePhase a) {z : ℂ | 0 < z.re} := fun z hz =>
      (hasDerivAt_samplePhase a (mem_slitPlane_of_re_pos hz)).continuousAt.continuousWithinAt
    exact hc.comp hγ.continuousOn (fun y hy => hre y hy)
  have h := differentiable_integral_mul_exp hk hp
  have e : (fun s : ℂ => ∫ y in α..β, cotKernel (γ y) * stairIntegrand a g s (γ y)) =
      fun s : ℂ => ∫ y in α..β, cotKernel (γ y) * stairIntegrand a g 0 (γ y) *
        Complex.exp (-(s * samplePhase a (γ y))) := by
    funext s
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [stairIntegrand_eq_mul_exp a g s (γ y), mul_assoc]
  rw [e]
  exact h

/-- On the line x = n + 1/2, s ↦ ∫ from α to β of ρF_s(n + 1/2 + iy) dy is entire. -/
private lemma differentiable_stair_vertical (a : ℝ) {g : ℝ → ℂ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (n : ℕ) (α β : ℝ) :
    Differentiable ℂ (fun s : ℂ => ∫ y in α..β,
      cotKernel ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        stairIntegrand a g s ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
  refine differentiable_integral_cotKernel_stair a (g := g)
    (γ := fun y : ℝ => ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (by fun_prop)
    (fun y _ => ?_)
    (intervalIntegrable_stair_vertical (differentiableOn_stairIntegrand a hg hC 0).continuousOn
      n α β)
  show 0 < ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re
  have hre : ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = (n : ℝ) + 1 / 2 := by
    simp
  rw [hre]
  positivity

/-- On a horizontal line Im z = c ≠ 0, ρF is interval integrable in x over [n − 1/2, n + 1/2]
for n ≥ 1 and F continuous on Re z > 0. -/
private lemma intervalIntegrable_stair_horizontal {F : ℂ → ℂ}
    (hF : ContinuousOn F {z : ℂ | 0 < z.re}) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    IntervalIntegrable (fun x : ℝ => cotKernel ((x : ℂ) + (c : ℂ) * Complex.I) *
        F ((x : ℂ) + (c : ℂ) * Complex.I)) volume ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n : ℝ) - 1 / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  have hγ : Continuous fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by fun_prop
  have hre : ∀ x : ℝ, ((x : ℂ) + (c : ℂ) * Complex.I).re = x := fun x => by simp
  have him : ∀ x : ℝ, ((x : ℂ) + (c : ℂ) * Complex.I).im = c := fun x => by simp
  have hk : IntervalIntegrable (fun x : ℝ => cotKernel ((x : ℂ) + (c : ℂ) * Complex.I)) volume
      ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
    refine intervalIntegrable_cotKernel_path (n := (n : ℤ)) hγ (fun x hx => ?_) (fun x _ => ?_)
      (intervalIntegrable_sign_horizontal c _ _)
    · show ((x : ℂ) + (c : ℂ) * Complex.I).re ∈
        Set.uIcc (((n : ℤ) : ℝ) - 1 / 2) (((n : ℤ) : ℝ) + 1 / 2)
      rw [hre, Int.cast_natCast]
      exact hx
    · intro e
      have e' : ((x : ℂ) + (c : ℂ) * Complex.I).im = ((n : ℤ) : ℂ).im := congrArg Complex.im e
      rw [him] at e'
      exact hc (by simpa using e')
  have hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I)
      (Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) {z : ℂ | 0 < z.re} := fun x hx => by
    show 0 < ((x : ℂ) + (c : ℂ) * Complex.I).re
    rw [hre]
    rw [Set.uIcc_of_le hle] at hx
    linarith [hx.1]
  exact hk.mul_continuousOn (hF.comp hγ.continuousOn hmaps)

/-- D19. For every natural n and real h, the vertical side E(n + 1/2, h)(s) =
∫ from −h to h of ρF_s(n + 1/2 + iy) dy is an entire function of s. -/
theorem differentiable_stairEdge (a : ℝ) {g : ℝ → ℂ} {C : ℝ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (n : ℕ) (h : ℝ) :
    Differentiable ℂ (fun s : ℂ => stairEdge (stairIntegrand a g s) ((n : ℝ) + 1 / 2) h) :=
  differentiable_stair_vertical a hg hC n (-h) h

/-- D19. The left edge E(1/2, h)(s) = ∫ from −h to h of ρF_s(1/2 + iy) dy is an entire function
of s, for every real h (in Lemma 4.1, h = h₁). -/
theorem differentiable_stairEdge_left (a : ℝ) {g : ℝ → ℂ} {C : ℝ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (h : ℝ) :
    Differentiable ℂ (fun s : ℂ => stairEdge (stairIntegrand a g s) (1 / 2) h) := by
  have e : ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
  have key := differentiable_stairEdge a hg hC 0 h
  rwa [e] at key

/-- D19. For n ≥ 1 and h_n ≠ 0, the horizontal edges H_n(s) of the n-th stair cell form an entire
function of s. -/
theorem differentiable_stairHorizontal (a : ℝ) {g : ℝ → ℂ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (h : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hh : h n ≠ 0) :
    Differentiable ℂ (fun s : ℂ => stairHorizontal h (stairIntegrand a g s) n) := by
  have hF0 := (differentiableOn_stairIntegrand a hg hC 0).continuousOn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n : ℝ) - 1 / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  have edge : ∀ c : ℝ, c ≠ 0 → Differentiable ℂ (fun s : ℂ =>
      ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2),
        cotKernel ((x : ℂ) + (c : ℂ) * Complex.I) *
          stairIntegrand a g s ((x : ℂ) + (c : ℂ) * Complex.I)) := by
    intro c hc
    refine differentiable_integral_cotKernel_stair a (g := g)
      (γ := fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) (by fun_prop) (fun x hx => ?_)
      (intervalIntegrable_stair_horizontal hF0 hn hc)
    show 0 < ((x : ℂ) + (c : ℂ) * Complex.I).re
    have hre : ((x : ℂ) + (c : ℂ) * Complex.I).re = x := by simp
    rw [hre]
    rw [Set.uIcc_of_le hle] at hx
    linarith [hx.1]
  exact (edge (-h n) (neg_ne_zero.2 hh)).fun_sub (edge (h n) hh)

/-- D19. For n ≥ 1 and h_n ≠ 0, the residual R_n(s) of the n-th stair cell (its horizontal edges
minus i times the two vertical pieces at n + 1/2) is an entire function of s. -/
theorem differentiable_stairResidual (a : ℝ) {g : ℝ → ℂ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (h : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hh : h n ≠ 0) :
    Differentiable ℂ (fun s : ℂ => stairResidual h (stairIntegrand a g s) n) :=
  (differentiable_stairHorizontal a hg hC h hn hh).fun_sub
    (((differentiable_stair_vertical a hg hC n (h n) (h (n + 1))).fun_add
      (differentiable_stair_vertical a hg hC n (-h (n + 1)) (-h n))).const_mul Complex.I)

/-- D19. For all real α and β, s ↦ ∫ from α to β of A(u) e^(−su) du is entire, where A is the
Gaussian convolution of g (D7). With α = 0 and β = a (1/2)^(2/3) = p(1/2) this is the integral
over [0, p(1/2)] in Lemma 4.1. -/
theorem differentiable_integral_gaussConv_mul_exp {g : ℝ → ℂ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (α β : ℝ) :
    Differentiable ℂ (fun s : ℂ => ∫ u in α..β, gaussConv g u * Complex.exp (-(s * u))) := by
  have hA : Continuous fun u : ℝ => gaussConv g (u : ℂ) :=
    (differentiable_gaussConv hg hC).continuous.comp Complex.continuous_ofReal
  exact differentiable_integral_mul_exp (k := fun u : ℝ => gaussConv g (u : ℂ))
    (q := fun u : ℝ => (u : ℂ)) (hA.intervalIntegrable α β)
    Complex.continuous_ofReal.continuousOn

/-- ‖b − t − i(v + w)‖ ≤ 4M when each of b, t, v, w has norm at most M. -/
private lemma norm_residual_le {b t v w : ℂ} {M : ℝ} (hb : ‖b‖ ≤ M) (ht : ‖t‖ ≤ M)
    (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) : ‖b - t - Complex.I * (v + w)‖ ≤ 4 * M := by
  have h1 : ‖b - t‖ ≤ ‖b‖ + ‖t‖ := norm_sub_le _ _
  have h2 : ‖Complex.I * (v + w)‖ ≤ ‖v‖ + ‖w‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_add_le _ _
  have h3 := norm_sub_le (b - t) (Complex.I * (v + w))
  linarith

/-- D19. Summable majorant for the residuals on compact sets: for a > 0 and a compact subset S of
the half-plane Re s > 1 − 9π²/(2a³) there are M_n ≥ 0 with ∑ M_n < ∞ such that
‖R_n(s)‖ ≤ M_n for every s ∈ S and n ≥ 1 (heights h_n = c(n − 1/2)^(2/3)). -/
theorem stairResidual_compact_majorant {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {S : Set ℂ} (hS : IsCompact S)
    (hSre : ∀ s ∈ S, 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re) :
    ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ Summable M ∧ ∀ s ∈ S, ∀ n : ℕ, 1 ≤ n →
      ‖stairResidual (stairHeight a) (stairIntegrand a g s) n‖ ≤ M n := by
  obtain ⟨M, hM0, hMs, hM⟩ := stair_edge_compact_majorant ha hC hS hSre
  refine ⟨fun n => 4 * M n, fun n => mul_nonneg (by norm_num) (hM0 n), hMs.mul_left 4, ?_⟩
  intro s hs n hn
  obtain ⟨hH, hV1, hV2⟩ := hM s hs n hn
  have hpos := stairHeight_pos ha hn
  have hb := hH (-stairHeight a n) (by rw [abs_neg, abs_of_pos hpos])
  have ht := hH (stairHeight a n) (abs_of_pos hpos)
  simp only [stairResidual, stairHorizontal]
  exact norm_residual_le hb ht hV1 hV2

/-- D19. For a > 0 and Re s > 1 − 9π²/(2a³) the residual series converges absolutely:
∑_{n ≥ 1} ‖R_n(s)‖ < ∞. -/
theorem summable_stairResidual {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ}
    (hs : 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re) :
    Summable fun n : ℕ => ‖stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1)‖ := by
  obtain ⟨M, -, hMs, hM⟩ := stairResidual_compact_majorant ha hC (isCompact_singleton (x := s))
    (fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact hs)
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => hM s (Set.mem_singleton s) (n + 1) (by omega)) ((summable_nat_add_iff 1).2 hMs)

/-- D19. Locally uniform convergence: for a > 0 and a compact subset S of the half-plane
Re s > 1 − 9π²/(2a³), the partial sums ∑_{n < N} R_(n+1)(s) converge to ∑_{n ≥ 1} R_n(s)
uniformly on S. -/
theorem tendstoUniformlyOn_stairResidual {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {S : Set ℂ} (hS : IsCompact S)
    (hSre : ∀ s ∈ S, 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re) :
    TendstoUniformlyOn
      (fun (N : ℕ) (s : ℂ) => ∑ n ∈ Finset.range N,
        stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1))
      (fun s : ℂ => ∑' n : ℕ, stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1))
      Filter.atTop S := by
  obtain ⟨M, -, hMs, hM⟩ := stairResidual_compact_majorant ha hC hS hSre
  exact tendstoUniformlyOn_tsum_nat
    (f := fun (n : ℕ) (s : ℂ) => stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1))
    ((summable_nat_add_iff 1).2 hMs) (fun n s hs => hM s hs (n + 1) (by omega))

/-- D19. The residual series is holomorphic: for a > 0, s ↦ ∑_{n ≥ 1} R_n(s) is complex
differentiable on the half-plane Re s > 1 − 9π²/(2a³). -/
theorem differentiableOn_tsum_stairResidual {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∑' n : ℕ, stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1))
      {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} := by
  intro s₀ hs₀
  have hs₀' : 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s₀.re := hs₀
  have hr0 : 0 < (s₀.re - (1 - 9 * Real.pi ^ 2 / (2 * a ^ 3))) / 2 := by linarith
  have hball : ∀ s ∈ Metric.closedBall s₀ ((s₀.re - (1 - 9 * Real.pi ^ 2 / (2 * a ^ 3))) / 2),
      1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have h1 := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at h1
    have h2 := (abs_le.1 (h1.trans hs)).1
    linarith
  obtain ⟨M, -, hMs, hM⟩ := stairResidual_compact_majorant ha hC (isCompact_closedBall _ _) hball
  have hD : DifferentiableOn ℂ
      (fun s : ℂ => ∑' n : ℕ, stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1))
      (Metric.ball s₀ ((s₀.re - (1 - 9 * Real.pi ^ 2 / (2 * a ^ 3))) / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (n : ℕ) (s : ℂ) => stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1))
      ((summable_nat_add_iff 1).2 hMs)
      (fun n => (differentiable_stairResidual a hg hC (stairHeight a) (n := n + 1) (by omega)
        (stairHeight_pos ha (by omega)).ne').differentiableOn)
      Metric.isOpen_ball
      (fun n s hs => hM s (Metric.ball_subset_closedBall hs) (n + 1) (by omega))
  exact (hD.differentiableAt (Metric.ball_mem_nhds s₀ hr0)).differentiableWithinAt

/-!
# D20 · Real-axis identification (Lemma 4.1, assembly)

Source: arXiv:2612.25953v1, Section 4, proof of Lemma 4.1. For Re s > 1 the sampled sum
∑ wₙ A(uₙ) e^(−s uₙ), with uₙ = a n^(2/3) and wₙ = (2a/3) n^(−1/3), and the integral
∫₀^∞ A(u) e^(−su) du both converge. The paper identifies their difference with the contour
expression: on the real axis F_s(x) = p′(x) A(p(x)) e^(−s p(x)), so the substitution u = p(x)
turns ∫ F_s along [1/2, N + 1/2] into ∫ A(u) e^(−su) du along [p(1/2), p(N + 1/2)], and the
contour terms are controlled as N → ∞.

Notation as in D14, D15, D18 and D19: F_s(z) = p′(z) A(p(z)) e^(−s p(z)) is
`stairIntegrand a g s`, A is `gaussConv g`, p(z) = a z^(2/3), h_n = c(n − 1/2)^(2/3) is
`stairHeight a n`, E(x, h) is `stairEdge` and R_n is `stairResidual`; the residual series
∑_{n ≥ 1} R_n(s) is written ∑' n, R_(n+1)(s) over n : ℕ, and ∫₀^∞ is the Lebesgue integral over
(0, ∞) (`Set.Ioi 0`).

Proved here (unconditional; g a.e.-strongly measurable with ‖g(v)‖ ≤ C eᵛ where it occurs):

* `stairIntegrand_ofReal`, `stairIntegrand_natCast`: for real x ≥ 0,
  F_s(x) = (2a/3) x^(−1/3) A(a x^(2/3)) e^(−s a x^(2/3)); at x = n this is wₙ A(uₙ) e^(−s uₙ).
* `integral_stairIntegrand_eq`: for α, β > 0 and every complex s, the substitution u = a x^(2/3)
  gives ∫ from α to β of F_s(x) dx = ∫ from a α^(2/3) to a β^(2/3) of A(u) e^(−su) du.
* `integrableOn_gaussConv_mul_exp`: for Re s > 1 and every real α, u ↦ A(u) e^(−su) is integrable
  on (α, ∞), since ‖A(u) e^(−su)‖ ≤ C e^(1/2) e^(−(Re s − 1)u) by D7.
* `summable_norm_stairIntegrand_nat`: for a > 0 and Re s > 1, ∑_{n ≥ 1} ‖F_s(n)‖ < ∞ (the D14
  bound on the real axis and the decay of D16).
* `tendsto_sum_stairIntegrand`: for a > 0 and Re s > 1 the partial sums ∑_{n=1}^N F_s(n) converge
  to ∫₀^∞ A(u) e^(−su) du + (2πi)⁻¹ (∑_{n ≥ 1} R_n(s) − i E(1/2, h₁)(s)) − ∫ from 0 to p(1/2) of
  A(u) e^(−su) du, with p(1/2) = a (1/2)^(2/3). This is D18 (`stair_telescope_residual`) with
  N → ∞: the residual series converges (D19, `summable_stairResidual`), the right edge
  E(N + 1/2, h_N) tends to 0 (D16, `tendsto_stair_right_edge`), the two vertical pieces between
  h_N and h_(N+1) tend to 0 (their summable majorant from D9, `stair_edge_compact_majorant`) and
  ∫ from 0 to p(N + 1/2) of A(u) e^(−su) du tends to ∫₀^∞.
* `hasSum_quadrature_stair`: the series ∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) converges absolutely, with
  that sum.
* `quadrature_error_eq_stair`: hence for a > 0 and Re s > 1
  ∑ wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su) du
    = (2πi)⁻¹ (∑_{n ≥ 1} R_n(s) − i E(1/2, h₁)(s)) − ∫ from 0 to p(1/2) of A(u) e^(−su) du.

The paper lets the horizontal edge of the last cell go to 0; Lean uses the equivalent form of D18
with every residual R_1, …, R_N and the right edge of height h_(N+1), so only the vertical pieces
and the right edge of height h_N need to vanish. Nothing in the paper was contradicted or weakened.

Not proved here: the telescoped continuation itself (D10: the right-hand side above is holomorphic
on Re s > 1 − 9π²/(2a³), which follows from D19) and Lemma 4.1 (D3).
-/

/-- ∑_{n=1}^N f(n) = ∑_{n<N} f(n + 1) for complex-valued f. -/
private lemma stair_sum_Icc_eq_range (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun n _ => by rw [add_comm]

/-- u ↦ A(u) e^(−su) is continuous on the real line. -/
private lemma continuous_gaussConv_mul_exp {g : ℝ → ℂ} {C : ℝ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) :
    Continuous fun u : ℝ => gaussConv g u * Complex.exp (-(s * u)) := by
  have hA : Continuous fun u : ℝ => gaussConv g (u : ℂ) :=
    (differentiable_gaussConv hg hC).continuous.comp Complex.continuous_ofReal
  have hE : Continuous fun u : ℝ => Complex.exp (-(s * (u : ℂ))) := by fun_prop
  exact hA.mul hE

/-- D20. On the real axis, for x ≥ 0: F_s(x) = (2a/3) x^(−1/3) A(a x^(2/3)) e^(−s a x^(2/3)). -/
theorem stairIntegrand_ofReal (a : ℝ) (g : ℝ → ℂ) (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    stairIntegrand a g s x =
      ((2 * a / 3 * x ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) * gaussConv g ((a * x ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * x ^ (2 / 3 : ℝ) : ℝ) : ℂ))) := by
  rw [stairIntegrand, samplePhase_ofReal a hx, samplePhaseDeriv_ofReal a hx]

/-- D20. At a natural number n, F_s(n) = wₙ A(uₙ) e^(−s uₙ) with uₙ = a n^(2/3) and
wₙ = (2a/3) n^(−1/3). -/
theorem stairIntegrand_natCast (a : ℝ) (g : ℝ → ℂ) (s : ℂ) (n : ℕ) :
    stairIntegrand a g s n =
      ((2 * a / 3 * (n : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
        gaussConv g ((a * (n : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * (n : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ))) := by
  rw [← stairIntegrand_ofReal a g s (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- D20. The substitution u = p(x) = a x^(2/3) on the real axis: for α, β > 0 and every complex s,
∫ from α to β of F_s(x) dx = ∫ from a α^(2/3) to a β^(2/3) of A(u) e^(−su) du. -/
theorem integral_stairIntegrand_eq (a : ℝ) {g : ℝ → ℂ} {C : ℝ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) (s : ℂ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in α..β, stairIntegrand a g s x =
      ∫ u in (a * α ^ (2 / 3 : ℝ))..(a * β ^ (2 / 3 : ℝ)),
        gaussConv g u * Complex.exp (-(s * u)) := by
  have hpos : ∀ x ∈ Set.uIcc α β, 0 < x := by
    intro x hx
    rcases Set.mem_uIcc.1 hx with h | h
    · linarith [h.1]
    · linarith [h.1]
  have hderiv : ∀ x ∈ Set.uIcc α β, HasDerivAt (fun x : ℝ => a * x ^ (2 / 3 : ℝ))
      (2 * a / 3 * x ^ (-(1 / 3) : ℝ)) x := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl (hpos x hx).ne')).const_mul a
    rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num] at h
    convert h using 1
    ring
  have hcont : ContinuousOn (fun x : ℝ => 2 * a / 3 * x ^ (-(1 / 3) : ℝ)) (Set.uIcc α β) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne')
  have key := intervalIntegral.integral_deriv_smul_comp
    (f := fun x : ℝ => a * x ^ (2 / 3 : ℝ)) (f' := fun x : ℝ => 2 * a / 3 * x ^ (-(1 / 3) : ℝ))
    (g := fun u : ℝ => gaussConv g u * Complex.exp (-(s * u))) hderiv hcont
    (continuous_gaussConv_mul_exp hg hC s)
  refine (intervalIntegral.integral_congr fun x hx => ?_).trans key
  dsimp only [Function.comp_apply]
  rw [stairIntegrand_ofReal a g s (hpos x hx).le]
  simp only [Complex.real_smul]
  ring

/-- D20. For Re s > 1 and every real α, u ↦ A(u) e^(−su) is integrable on (α, ∞):
‖A(u) e^(−su)‖ ≤ C e^(1/2) e^(−(Re s − 1)u) by D7. -/
theorem integrableOn_gaussConv_mul_exp {g : ℝ → ℂ} {C : ℝ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ} (hs : 1 < s.re) (α : ℝ) :
    IntegrableOn (fun u : ℝ => gaussConv g u * Complex.exp (-(s * u))) (Set.Ioi α) := by
  have hb : 0 < s.re - 1 := sub_pos.2 hs
  refine Integrable.mono' (Integrable.const_mul (exp_neg_integrableOn_Ioi α hb)
    (C * Real.exp (1 / 2))) (continuous_gaussConv_mul_exp hg hC s).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  show ‖gaussConv g u * Complex.exp (-(s * u))‖ ≤
    C * Real.exp (1 / 2) * Real.exp (-(s.re - 1) * u)
  have h1 := norm_gaussConv_le hC (u : ℂ)
  rw [Complex.ofReal_re, Complex.ofReal_im] at h1
  have hre : (-(s * (u : ℂ))).re = -(s.re * u) := by simp
  rw [norm_mul, Complex.norm_exp, hre]
  calc ‖gaussConv g u‖ * Real.exp (-(s.re * u))
      ≤ C * Real.exp (u + 1 / 2 + 0 ^ 2 / 2) * Real.exp (-(s.re * u)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C * Real.exp (1 / 2) * Real.exp (-(s.re - 1) * u) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- D20. For a > 0 and Re s > 1 the samples converge absolutely: ∑_{n ≥ 1} ‖F_s(n)‖ < ∞. -/
theorem summable_norm_stairIntegrand_nat {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => ‖stairIntegrand a g s ((n + 1 : ℕ) : ℂ)‖ := by
  have hC0 : 0 ≤ C := nonneg_of_bound hC
  obtain ⟨K, hK, hbound⟩ := stairMajorant_le_exp_of_one_lt ha hC0 hs
  have hμ : 0 < a * (s.re - 1) / 2 := half_pos (mul_pos ha (sub_pos.2 hs))
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (((summable_nat_add_iff 1).2 (summable_exp_neg_stair hμ)).mul_left K)
  have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hy : |(0 : ℝ)| ≤ stairConst a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    rw [abs_zero]
    exact mul_nonneg (stairConst_pos ha).le (Real.rpow_nonneg hx.le _)
  have h1 := norm_stairIntegrand_le ha hC s hx hy
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero, Real.exp_zero,
    mul_one, Complex.ofReal_natCast] at h1
  have h2 := hbound ((n + 1 : ℕ) : ℝ) (by linarith)
  have h3 : (((n + 1 : ℕ) : ℝ) - 1 / 2) ^ (2 / 3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h4 : Real.exp (-(a * (s.re - 1) / 2 * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) ≤
      Real.exp (-(a * (s.re - 1) / 2 * (((n + 1 : ℕ) : ℝ) - 1 / 2) ^ (2 / 3 : ℝ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h3 hμ.le))
  show ‖stairIntegrand a g s ((n + 1 : ℕ) : ℂ)‖ ≤
    K * Real.exp (-(a * (s.re - 1) / 2 * (((n + 1 : ℕ) : ℝ) - 1 / 2) ^ (2 / 3 : ℝ)))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 hK))

/-- D20. For a > 0 and Re s > 1 the partial sums ∑_{n=1}^N F_s(n) converge to
∫₀^∞ A(u) e^(−su) du + (2πi)⁻¹ (∑_{n ≥ 1} R_n(s) − i E(1/2, h₁)(s)) − ∫ from 0 to p(1/2) of
A(u) e^(−su) du, with p(1/2) = a (1/2)^(2/3): the telescoped cell sum of D18 with N → ∞. -/
theorem tendsto_sum_stairIntegrand {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, stairIntegrand a g s n) Filter.atTop
      (nhds ((∫ u in Set.Ioi (0 : ℝ), gaussConv g u * Complex.exp (-(s * u))) +
        ((2 * Real.pi * Complex.I)⁻¹ *
            (∑' n : ℕ, stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1) -
              Complex.I * stairEdge (stairIntegrand a g s) (1 / 2) (stairHeight a 1)) -
          ∫ u in (0 : ℝ)..(a * (1 / 2 : ℝ) ^ (2 / 3 : ℝ)),
            gaussConv g u * Complex.exp (-(s * u))))) := by
  have hF := differentiableOn_stairIntegrand a hg hC s
  have hs' : 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re := by
    have : 0 < 9 * Real.pi ^ 2 / (2 * a ^ 3) := by positivity
    linarith
  have hGc := continuous_gaussConv_mul_exp hg hC s
  -- the integral of A(u) e^(−su) from 0 to p(N + 1/2)
  have hint : Filter.Tendsto (fun N : ℕ =>
      ∫ u in (0 : ℝ)..(a * ((N : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)),
        gaussConv g u * Complex.exp (-(s * u))) Filter.atTop
      (nhds (∫ u in Set.Ioi (0 : ℝ), gaussConv g u * Complex.exp (-(s * u)))) := by
    refine intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_gaussConv_mul_exp hg hC hs 0) ?_
    exact Filter.Tendsto.const_mul_atTop ha
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  -- the residual series
  have hres : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1)) Filter.atTop
      (nhds (∑' n : ℕ, stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1))) :=
    (summable_stairResidual ha hC hs').of_norm.hasSum.tendsto_sum_nat
  -- the right edge of height h_N
  have hedge : Filter.Tendsto (fun N : ℕ =>
      stairEdge (stairIntegrand a g s) ((N : ℝ) + 1 / 2) (stairHeight a N)) Filter.atTop
      (nhds 0) :=
    tendsto_stair_right_edge ha hC hs
  -- the vertical pieces between h_N and h_(N+1)
  obtain ⟨M, -, hMs, hM⟩ := stair_edge_compact_majorant ha hC (isCompact_singleton (x := s))
    (fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact hs')
  have hvert : Filter.Tendsto (fun N : ℕ =>
      (∫ y in (stairHeight a N)..(stairHeight a (N + 1)),
          cotKernel ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            stairIntegrand a g s ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        ∫ y in (-stairHeight a (N + 1))..(-stairHeight a N),
          cotKernel ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            stairIntegrand a g s ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
    have h2M : Filter.Tendsto (fun N : ℕ => 2 * M N) Filter.atTop (nhds 0) := by
      have h := hMs.tendsto_atTop_zero.const_mul 2
      rwa [mul_zero] at h
    refine squeeze_zero_norm' ?_ h2M
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨-, h1, h2⟩ := hM s (Set.mem_singleton s) N hN
    exact (norm_add_le _ _).trans (by linarith)
  -- the right edge of height h_(N+1)
  have hedge' : Filter.Tendsto (fun N : ℕ =>
      stairEdge (stairIntegrand a g s) ((N : ℝ) + 1 / 2) (stairHeight a (N + 1))) Filter.atTop
      (nhds 0) := by
    have h := hedge.add hvert
    rw [add_zero] at h
    exact h.congr fun N => (stairEdge_succ hF.continuousOn (stairHeight a) N).symm
  have hlim := hint.add ((((hres.add (hedge'.const_mul Complex.I)).sub_const
      (Complex.I * stairEdge (stairIntegrand a g s) (1 / 2) (stairHeight a 1))).const_mul
      (2 * Real.pi * Complex.I)⁻¹).sub_const
    (∫ u in (0 : ℝ)..(a * (1 / 2 : ℝ) ^ (2 / 3 : ℝ)), gaussConv g u * Complex.exp (-(s * u))))
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [stair_telescope_residual (h := stairHeight a) hF (fun n hn => stairHeight_pos ha hn) hN,
    stair_sum_Icc_eq_range,
    integral_stairIntegrand_eq (α := 1 / 2) (β := (N : ℝ) + 1 / 2) a hg hC s (by norm_num)
      (by positivity),
    ← intervalIntegral.integral_interval_sub_left
      (hGc.intervalIntegrable 0 (a * ((N : ℝ) + 1 / 2) ^ (2 / 3 : ℝ)))
      (hGc.intervalIntegrable 0 (a * (1 / 2 : ℝ) ^ (2 / 3 : ℝ)))]
  ring

/-- D20. For a > 0 and Re s > 1 the series ∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ), with uₙ = a n^(2/3) and
wₙ = (2a/3) n^(−1/3), converges absolutely, with sum ∫₀^∞ A(u) e^(−su) du
+ (2πi)⁻¹ (∑_{n ≥ 1} R_n(s) − i E(1/2, h₁)(s)) − ∫ from 0 to p(1/2) of A(u) e^(−su) du. -/
theorem hasSum_quadrature_stair {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
        gaussConv g ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ))))
      ((∫ u in Set.Ioi (0 : ℝ), gaussConv g u * Complex.exp (-(s * u))) +
        ((2 * Real.pi * Complex.I)⁻¹ *
            (∑' n : ℕ, stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1) -
              Complex.I * stairEdge (stairIntegrand a g s) (1 / 2) (stairHeight a 1)) -
          ∫ u in (0 : ℝ)..(a * (1 / 2 : ℝ) ^ (2 / 3 : ℝ)),
            gaussConv g u * Complex.exp (-(s * u)))) := by
  have hsum : Summable fun n : ℕ => stairIntegrand a g s ((n + 1 : ℕ) : ℂ) :=
    (summable_norm_stairIntegrand_nat ha hC hs).of_norm
  have ht := (tendsto_sum_stairIntegrand ha hg hC hs).congr
    fun N => stair_sum_Icc_eq_range (fun n : ℕ => stairIntegrand a g s n) N
  have e := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht
  have h := hsum.hasSum
  rw [e] at h
  convert h using 1
  funext n
  exact (stairIntegrand_natCast a g s (n + 1)).symm

/-- D20. The real-axis identification of Lemma 4.1: for a > 0 and Re s > 1,
∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su) du
= (2πi)⁻¹ (∑_{n ≥ 1} R_n(s) − i E(1/2, h₁)(s)) − ∫ from 0 to p(1/2) of A(u) e^(−su) du,
with uₙ = a n^(2/3), wₙ = (2a/3) n^(−1/3) and p(1/2) = a (1/2)^(2/3). -/
theorem quadrature_error_eq_stair {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, ((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
        gaussConv g ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)))) -
      ∫ u in Set.Ioi (0 : ℝ), gaussConv g u * Complex.exp (-(s * u)) =
    (2 * Real.pi * Complex.I)⁻¹ *
        (∑' n : ℕ, stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1) -
          Complex.I * stairEdge (stairIntegrand a g s) (1 / 2) (stairHeight a 1)) -
      ∫ u in (0 : ℝ)..(a * (1 / 2 : ℝ) ^ (2 / 3 : ℝ)), gaussConv g u * Complex.exp (-(s * u)) := by
  rw [(hasSum_quadrature_stair ha hg hC hs).tsum_eq]
  ring

/-!
# D10 · Telescoped continuation and D3 · Lemma 4.1 (holomorphic quadrature)

Source: arXiv:2612.25953v1, Section 4, Lemma 4.1 and its proof. For measurable g with
|g(v)| ≤ C eᵛ, A its Gaussian convolution, a > 0, uₙ = a n^(2/3) and wₙ = (2a/3) n^(−1/3), the
quadrature error ∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su) du, initially defined for
Re s > 1, extends holomorphically to Re s > 1 − 9π²/(2a³).

Notation: `quadratureError a g s` is the quadrature error, with the series written as
∑' n : ℕ over the terms with index n + 1 and ∫₀^∞ the Lebesgue integral over (0, ∞).
`quadratureContinuation a g s` is the contour expression
(2πi)⁻¹ (∑_{n ≥ 1} R_n(s) − i E(1/2, h₁)(s)) − ∫ from 0 to p(1/2) of A(u) e^(−su) du of D18–D20,
with p(1/2) = a (1/2)^(2/3).

Proved here (unconditional; g a.e.-strongly measurable, which holds for measurable g):

* `differentiableOn_quadratureContinuation` (D10): for a > 0 the contour expression is
  holomorphic on Re s > 1 − 9π²/(2a³): the residual series by D19
  (`differentiableOn_tsum_stairResidual`), the left edge and the integral over [0, p(1/2)] are
  entire (D19).
* `quadratureError_eq_continuation` (D10): for a > 0 and Re s > 1 it equals the quadrature error
  (D20, `quadrature_error_eq_stair`).
* `telescoped_continuation` (D10): both statements together.
* `summable_quadrature` and `integrableOn_quadrature`: for Re s > 1 the series converges absolutely
  and u ↦ A(u) e^(−su) is integrable on (0, ∞), so the quadrature error is defined there.
* `lemma_4_1` (D3, Lemma 4.1): for a > 0 there is a function G, holomorphic on
  Re s > 1 − 9π²/(2a³), with G(s) equal to the quadrature error for every s with Re s > 1;
  for Re s > 1 the series converges absolutely and the integral converges absolutely.
* `lemma_4_1_unique`: such a G is unique on the half-plane (the identity theorem; the half-plane
  is connected and contains the open set Re s > 1).

The paper integrates once around the curved region between x ± i c x^(2/3); the proof here uses
the staircase of rectangles inside it (D9, D18). Nothing in the paper was contradicted or
weakened.

Not proved here: the application to g(v) = V(eᵛ) in Theorem 4.3 (D4).
-/

/-- The sampled quadrature error of Lemma 4.1: ∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su) du,
with uₙ = a n^(2/3), wₙ = (2a/3) n^(−1/3) and A the Gaussian convolution of g. -/
def quadratureError (a : ℝ) (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  (∑' n : ℕ, ((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
      gaussConv g ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)))) -
    ∫ u in Set.Ioi (0 : ℝ), gaussConv g u * Complex.exp (-(s * u))

/-- The continuation of Lemma 4.1 by the telescoped contour:
(2πi)⁻¹ (∑_{n ≥ 1} R_n(s) − i E(1/2, h₁)(s)) − ∫ from 0 to p(1/2) of A(u) e^(−su) du. -/
def quadratureContinuation (a : ℝ) (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
      (∑' n : ℕ, stairResidual (stairHeight a) (stairIntegrand a g s) (n + 1) -
        Complex.I * stairEdge (stairIntegrand a g s) (1 / 2) (stairHeight a 1)) -
    ∫ u in (0 : ℝ)..(a * (1 / 2 : ℝ) ^ (2 / 3 : ℝ)), gaussConv g u * Complex.exp (-(s * u))

/-- D10. For a > 0 the telescoped contour expression is holomorphic on
Re s > 1 − 9π²/(2a³). -/
theorem differentiableOn_quadratureContinuation {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) :
    DifferentiableOn ℂ (quadratureContinuation a g)
      {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} := by
  have h1 := differentiableOn_tsum_stairResidual ha hg hC
  have h2 := ((differentiable_stairEdge_left a hg hC (stairHeight a 1)).const_mul
    Complex.I).differentiableOn (s := {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re})
  have h3 := (differentiable_integral_gaussConv_mul_exp hg hC 0
    (a * (1 / 2 : ℝ) ^ (2 / 3 : ℝ))).differentiableOn
    (s := {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re})
  exact ((h1.fun_sub h2).const_mul (2 * Real.pi * Complex.I)⁻¹).fun_sub h3

/-- D10. For a > 0 and Re s > 1 the quadrature error equals the telescoped contour expression. -/
theorem quadratureError_eq_continuation {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ}
    (hs : 1 < s.re) : quadratureError a g s = quadratureContinuation a g s :=
  quadrature_error_eq_stair ha hg hC hs

/-- D10. The telescoped continuation: for a > 0 the contour expression is holomorphic on
Re s > 1 − 9π²/(2a³) and equals the quadrature error on Re s > 1. -/
theorem telescoped_continuation {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g) (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) :
    DifferentiableOn ℂ (quadratureContinuation a g)
        {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → quadratureContinuation a g s = quadratureError a g s :=
  ⟨differentiableOn_quadratureContinuation ha hg hC,
    fun _ hs => (quadratureError_eq_continuation ha hg hC hs).symm⟩

/-- D3. For a > 0 and Re s > 1 the sampled series ∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) converges
absolutely. -/
theorem summable_quadrature {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => ‖((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
        gaussConv g ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)))‖ := by
  refine (summable_norm_stairIntegrand_nat ha hC hs).congr fun n => ?_
  rw [stairIntegrand_natCast]

/-- D3. For Re s > 1, u ↦ A(u) e^(−su) is integrable on (0, ∞). -/
theorem integrableOn_quadrature {g : ℝ → ℂ} {C : ℝ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => gaussConv g u * Complex.exp (-(s * u))) (Set.Ioi 0) :=
  integrableOn_gaussConv_mul_exp hg hC hs 0

/-- D3, Lemma 4.1 (holomorphic quadrature). Let g be a.e.-strongly measurable with
‖g(v)‖ ≤ C eᵛ, A its Gaussian convolution and a > 0. For Re s > 1 the series
∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) (uₙ = a n^(2/3), wₙ = (2a/3) n^(−1/3)) converges absolutely and
u ↦ A(u) e^(−su) is integrable on (0, ∞); the quadrature error
∑ wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su) du extends holomorphically to Re s > 1 − 9π²/(2a³). -/
theorem lemma_4_1 {a C : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (hg : AEStronglyMeasurable g)
    (hC : ∀ v, ‖g v‖ ≤ C * Real.exp v) :
    (∀ s : ℂ, 1 < s.re →
      (Summable fun n : ℕ => ‖((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
        gaussConv g ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)))‖) ∧
      IntegrableOn (fun u : ℝ => gaussConv g u * Complex.exp (-(s * u))) (Set.Ioi 0)) ∧
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = quadratureError a g s :=
  ⟨fun _ hs => ⟨summable_quadrature ha hC hs, integrableOn_quadrature hg hC hs⟩,
    quadratureContinuation a g, (telescoped_continuation ha hg hC).1,
    (telescoped_continuation ha hg hC).2⟩

/-- D3. The continuation in Lemma 4.1 is unique: two functions holomorphic on
Re s > 1 − 9π²/(2a³) that agree with the quadrature error on Re s > 1 agree on the whole
half-plane. -/
theorem lemma_4_1_unique {a : ℝ} {g : ℝ → ℂ} {G₁ G₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ G₁ {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re})
    (h₂ : DifferentiableOn ℂ G₂ {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re})
    (e₁ : ∀ s : ℂ, 1 < s.re → G₁ s = quadratureError a g s)
    (e₂ : ∀ s : ℂ, 1 < s.re → G₂ s = quadratureError a g s)
    (ha : 0 < a) :
    Set.EqOn G₁ G₂ {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} := by
  set U : Set ℂ := {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re}
  have hθ : 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < 2 := by
    have : 0 < 9 * Real.pi ^ 2 / (2 * a ^ 3) := by positivity
    linarith
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := convex_halfSpace_re_gt _
  have h2 : (2 : ℂ) ∈ U := by
    show 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < (2 : ℂ).re
    have e : (2 : ℂ).re = 2 := by norm_num
    rw [e]
    exact hθ
  have hfreq : G₁ =ᶠ[nhds (2 : ℂ)] G₂ := by
    have hmem : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    rw [e₁ s hs, e₂ s hs]
  exact (h₁.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (h₂.analyticOnNhd hopen) hconv.isPreconnected h2 hfreq

end
end Farey
