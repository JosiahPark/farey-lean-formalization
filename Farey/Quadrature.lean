import Farey.Gaussian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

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
Re s > 1 − 9π²/(2a³). That needs the cotangent cell identity (D8), the estimates for
p(z) = a z^(2/3) on the staircase region (D9) and the telescoped continuation (D10).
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

end
end Farey
