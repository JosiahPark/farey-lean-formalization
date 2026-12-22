import Farey.Zeros
import Farey.Quadrature
import Farey.Landau
import Farey.Poles
import Farey.Strip
import Farey.Criterion
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Theorem 4.3 and Corollary 4.4 · Exact sampled exponent (items D21–D25 and D4)

Source: arXiv:2612.25953v1, Section 4, Theorem 4.3 and its proof. For 0 < a ≤ (9π²)^(1/3),
Xₙ = e^(a n^(2/3)) and t₋ = max(0, −t), the paper proves unconditionally

  limsup_{n→∞} log(1 + (J_K(Xₙ))₋) / (a n^(2/3)) = Θ − 1/2,

with Θ the supremum of the real parts of the nontrivial zeros of ζ, and the same identity for any
real reconstruction J with J(X) + V*(X)/√X = O_η(X^η) for every η > 0.

The proof here follows the paper. The roadmap splits it into:

* D21 (analytic inputs): `riemannZeta_re_neg_of_mem_Ioo` and `riemannZeta_ne_zero_of_mem_Ioo`
  (Re ζ(σ) < 0, so ζ(σ) ≠ 0, for real 0 < σ < 1, from C6: ζ(σ) = σ/(σ − 1) − σ ∫₁^∞ {x} x^(−σ−1) dx),
  `regularZeta_ofReal_ne_zero` and `exists_strip_regularZeta_ne_zero` ((s − 1)ζ(s) ≠ 0 on a strip
  Re s ≥ θ, |Im s| < δ around the real ray, θ > 0), and `differentiableOn_sampledSeries`
  (a generalized Dirichlet series with nonnegative coefficients and exponents that converges at a
  real point σ₀ is holomorphic on Re s > σ₀).
* D22 (the sampled transform, equation (4.4)): for g(v) = V(eᵛ), so that A(u) = V*(eᵘ),
  `integral_gaussConv_signedV_mul_exp` proves ∫_ℝ A(u) e^(−su) du = e^(s²/2) · (signed transform)(s)
  for Re s > 1 (Gaussian smoothing multiplies the Mellin transform of V by e^(s²/2); Fubini against
  the Gaussian measure), `differentiable_negativeSampleIntegral` shows that ∫ over (−∞, 0] is
  entire, and `sampled_transform_eq` with `differentiableOn_sampledCorrection` gives (4.4):
  ∑ₙ wₙ A(uₙ) e^(−s uₙ) = e^(s²/2) W(s)ζ(s+1)/(sζ(s)) + E(s) for Re s > 1, with E holomorphic on
  Re s > 1 − 9π²/(2a³) (D3, Lemma 4.1).
* D23 (the positivity step): `sSup_zeroRealParts_le_of_sampled_bound`. If a³ ≤ 9π², 1/2 < θ and
  V*(Xₙ) ≤ C Xₙ^θ for all n ≥ 1, then Θ ≤ θ. The nonnegative series ∑ wₙ (C e^(θuₙ) − A(uₙ)) e^(−suₙ)
  continues holomorphically to a neighbourhood of the real ray (θ, ∞) (no real zeros, D21), so by
  Lemma 2.2 (B5, `sampled_abscissa_le_of_regular`) it converges on Re s > θ; this continues the
  signed transform holomorphically to Re s > θ, and (1 − 2^(1−s)) ζ(s+1)/s, which does not vanish
  at a zero ρ with Re ρ > θ, would vanish there.
* D24 (assembly): `abs_reconstruction_le_rpow` (C16 gives J_K(X) + V*(X)/√X = O_η(X^η)),
  `exact_exponent_of_subpower` (the limsup identity and eventual boundedness for every J with a
  subpower reconstruction, using D17 for the upper bound and D23 for the lower bound).
* D4 (Theorem 4.3): `theorem_4_3` for J_K(Xₙ) (`sampledJ a K n`), K ≥ 0, and
  `theorem_4_3_of_subpower` for a general reconstruction.
* D25 (Corollary 4.4 for J_K): `corollary_4_4` (RH holds if and only if J_K(Xₙ) ≥ −C_ε Xₙ^ε for
  all n ≥ 1 and every ε > 0) and `corollary_4_4_violations` (if RH fails, a fixed ε is violated
  arbitrarily far out for every C), from Theorem 4.3 and the deduction in `Criterion.lean` (D6).

The paper fixes K ≥ 1; Lean allows every K ≥ 0. The exponent is written as
`negativePartExponent J (sampleScale a)`, log(1 + max(0, −J(n))) / log Xₙ with log Xₙ = a n^(2/3)
for n ≥ 1 (`sampleScale` repeats X₁ at the unused index 0). The real-valued `limsup` is paired
with the eventual upper boundedness of the exponent, which is also proved.

Nothing in the paper was contradicted or weakened. The roadmap listed C3 (the full rate (3.5) of
Theorem 3.1, which waits on the Vinogradov–Korobov bound) among the inputs of D4; as the paper's
own variant shows, the proof needs only a subpower reconstruction, which C16 gives unconditionally,
so C3 is not used.
-/

namespace Farey
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-! ## D21 · Analytic inputs -/

/-- D21. For real 0 < σ < 1, Re ζ(σ) < 0: by C6, ζ(σ) = σ/(σ − 1) − σ ∫₁^∞ {x} x^(−σ−1) dx and
the integral is nonnegative. -/
theorem riemannZeta_re_neg_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta σ).re < 0 := by
  have hs : 0 < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact h0
  have hne : (σ : ℂ) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.one_re] at h'
    linarith
  have hF : fractIntegral σ =
      ((∫ x in Ioi (1 : ℝ), Int.fract x * x ^ (-(σ + 1)) : ℝ) : ℂ) := by
    rw [fractIntegral, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans zero_lt_one hx)
    have e : ((x ^ (-(σ + 1)) : ℝ) : ℂ) = (x : ℂ) ^ (-((σ : ℂ) + 1)) := by
      rw [Complex.ofReal_cpow hx0, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
    show ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + 1)) =
      ((Int.fract x * x ^ (-(σ + 1)) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, e]
  have hFre : 0 ≤ (fractIntegral σ).re := by
    rw [hF, Complex.ofReal_re]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (Int.fract_nonneg x) (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hx)) _)
  rw [zeta_eq_fractIntegral hs hne, Complex.sub_re, Complex.re_ofReal_mul]
  have e2 : ((σ : ℂ) / ((σ : ℂ) - 1)).re = σ / (σ - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [e2]
  have h3 : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 (by linarith)
  nlinarith [mul_nonneg h0.le hFre]

/-- D21. ζ has no zero on the real segment (0, 1). -/
theorem riemannZeta_ne_zero_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta σ ≠ 0 := fun h => by
  have h' := riemannZeta_re_neg_of_mem_Ioo h0 h1
  rw [h, Complex.zero_re] at h'
  exact lt_irrefl _ h'

/-- D21. (s − 1)ζ(s) (`regularZeta`, value 1 at s = 1) has no zero on the real ray (0, ∞). -/
theorem regularZeta_ofReal_ne_zero {y : ℝ} (hy : 0 < y) : regularZeta y ≠ 0 := by
  rcases eq_or_ne (y : ℂ) 1 with h | h
  · rw [h, regularZeta, Function.update_self]
    exact one_ne_zero
  · rw [regularZeta, Function.update_of_ne h]
    show ((y : ℂ) - 1) * riemannZeta y ≠ 0
    refine mul_ne_zero (sub_ne_zero.2 h) ?_
    rcases lt_or_ge y 1 with h1 | h1
    · exact riemannZeta_ne_zero_of_mem_Ioo hy h1
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [Complex.ofReal_re]; exact h1)

/-- D21. For θ > 0 there is δ > 0 with (s − 1)ζ(s) ≠ 0 whenever Re s ≥ θ and |Im s| < δ. -/
theorem exists_strip_regularZeta_ne_zero {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, θ ≤ s.re → |s.im| < δ → regularZeta s ≠ 0 := by
  have hK : IsCompact ((fun y : ℝ => (y : ℂ)) '' Set.Icc θ 2) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hcont : Continuous regularZeta :=
    continuous_iff_continuousAt.2 fun s => (analyticAt_regularZeta s).continuousAt
  have hopen : IsOpen {s : ℂ | regularZeta s ≠ 0} := isOpen_ne_fun hcont continuous_const
  have hsub : (fun y : ℝ => (y : ℂ)) '' Set.Icc θ 2 ⊆ {s : ℂ | regularZeta s ≠ 0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact regularZeta_ofReal_ne_zero (lt_of_lt_of_le hθ hy.1)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hopen hsub
  refine ⟨δ, hδ, fun s hs him => ?_⟩
  rcases le_or_gt s.re 2 with h2 | h2
  · have hmem : s ∈ Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Set.Icc θ 2) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(s.re : ℂ), ⟨s.re, ⟨hs, h2⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have e : s - (s.re : ℂ) = (s.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact him
    exact hthick hmem
  · have hne : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at h2
      linarith
    rw [regularZeta, Function.update_of_ne hne]
    show (s - 1) * riemannZeta s ≠ 0
    exact mul_ne_zero (sub_ne_zero.2 hne) (riemannZeta_ne_zero_of_one_le_re (by linarith))

/-- The terms of a generalized Dirichlet series with wₙ, uₙ ≥ 0 are bounded on Re s ≥ σ₀ by their
values at σ₀. -/
private lemma norm_sampledTerm_le {w u : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, 0 ≤ u n)
    {σ₀ : ℝ} {s : ℂ} (hs : σ₀ ≤ s.re) (n : ℕ) :
    ‖(w n : ℂ) * Complex.exp (-s * (u n : ℂ))‖ ≤ w n * Real.exp (-σ₀ * u n) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n), Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw n)
  have e : (-s * (u n : ℂ)).re = -(s.re * u n) := by simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hs (hu n)]

/-- D21. A generalized Dirichlet series ∑ wₙ e^(−s uₙ) with wₙ, uₙ ≥ 0 that converges at the real
point σ₀ converges absolutely on Re s ≥ σ₀. -/
theorem summable_sampledSeries {w u : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, 0 ≤ u n)
    {σ₀ : ℝ} (hσ : Summable fun n => w n * Real.exp (-σ₀ * u n)) {s : ℂ} (hs : σ₀ ≤ s.re) :
    Summable fun n => ‖(w n : ℂ) * Complex.exp (-s * (u n : ℂ))‖ :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) (norm_sampledTerm_le hw hu hs) hσ

/-- D21. A generalized Dirichlet series ∑ wₙ e^(−s uₙ) with wₙ, uₙ ≥ 0 that converges at the real
point σ₀ is complex differentiable on Re s > σ₀. -/
theorem differentiableOn_sampledSeries {w u : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, 0 ≤ u n)
    {σ₀ : ℝ} (hσ : Summable fun n => w n * Real.exp (-σ₀ * u n)) :
    DifferentiableOn ℂ (sampledSeries w u) {s : ℂ | σ₀ < s.re} := by
  have hU : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (n : ℕ) (s : ℂ) => (w n : ℂ) * Complex.exp (-s * (u n : ℂ))) hσ
    (fun n => Differentiable.differentiableOn
      (by fun_prop : Differentiable ℂ fun s : ℂ => (w n : ℂ) * Complex.exp (-s * (u n : ℂ)))) hU
    (fun n s hs => norm_sampledTerm_le hw hu (le_of_lt hs) n)

/-! ## D22 · The sampled transform (4.4) -/

/-- e^x · ((e^x)^(−s−1) · c) = c · e^(−sx). -/
private lemma exp_smul_cpow_eq (s : ℂ) (x : ℝ) (c : ℂ) :
    Real.exp x • (((Real.exp x : ℝ) : ℂ) ^ (-s - 1) • c) = c * Complex.exp (-(s * x)) := by
  have hlog : Complex.log ((Real.exp x : ℝ) : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  have hne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
  rw [Complex.real_smul, smul_eq_mul, Complex.cpow_def_of_ne_zero hne, hlog, Complex.ofReal_exp,
    ← mul_assoc, ← Complex.exp_add, mul_comm _ c]
  congr 2
  ring

/-- The convolution A of g(v) = V(eᵛ) is continuous on the real line. -/
private lemma continuous_gaussConv_signedV :
    Continuous fun u : ℝ => gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u :=
  (differentiable_gaussConv measurable_signedV_exp.aestronglyMeasurable
    norm_signedV_exp_le).continuous.comp Complex.continuous_ofReal

/-- |A(u)| = |V*(eᵘ)| ≤ e^(B²/2) e^(Bu) for every B ≥ 1 (C1's small-X bound). -/
private lemma norm_gaussConv_signedV_le (u : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    ‖gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u‖ ≤
      Real.exp (B ^ 2 / 2) * Real.exp (B * u) := by
  rw [gaussConv_signedV, Complex.norm_real, Real.norm_eq_abs]
  have h := (smoothV_majorant (Real.exp_pos u) hB).2
  rw [← Real.exp_mul, mul_comm u B] at h
  exact h.trans (le_of_eq (mul_comm _ _))

/-- D22. For every complex s, u ↦ A(u) e^(−su) is integrable on (−∞, 0], where A is the
convolution of g(v) = V(eᵛ): there |A(u)| ≤ e^(B²/2) e^(Bu) for every B ≥ 1. -/
theorem integrableOn_negativeSample (s : ℂ) :
    IntegrableOn (fun u : ℝ => gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u *
      Complex.exp (-(s * u))) (Iic 0) := by
  set B : ℝ := |s.re| + 2 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg s.re]
  refine Integrable.mono' ((integrableOn_exp_Iic 0).const_mul (Real.exp (B ^ 2 / 2)))
    (continuous_gaussConv_signedV.mul (by fun_prop)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun u hu => ?_)
  have hu0 : u ≤ 0 := hu
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(s * (u : ℂ))).re = -(s.re * u) := by simp
  rw [hre]
  calc ‖gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u‖ * Real.exp (-(s.re * u))
      ≤ Real.exp (B ^ 2 / 2) * Real.exp (B * u) * Real.exp (-(s.re * u)) :=
        mul_le_mul_of_nonneg_right (norm_gaussConv_signedV_le u hB1) (Real.exp_pos _).le
    _ = Real.exp (B ^ 2 / 2) * Real.exp (B * u - s.re * u) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (B ^ 2 / 2) * Real.exp u := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        have h1 : s.re ≤ |s.re| := le_abs_self _
        rw [hB]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |s.re| + 1 - s.re) (neg_nonneg.2 hu0)]

/-- The integral of A(u) e^(−su) over (−∞, 0] for g(v) = V(eᵛ). -/
def negativeSampleIntegral (s : ℂ) : ℂ :=
  ∫ u in Iic (0 : ℝ), gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u *
    Complex.exp (-(s * u))

/-- D22. The integral of A(u) e^(−su) over (−∞, 0] is an entire function of s. -/
theorem differentiable_negativeSampleIntegral : Differentiable ℂ negativeSampleIntegral := by
  intro s₀
  set B : ℝ := |s₀.re| + 3 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg s₀.re]
  have hcont : ∀ s : ℂ, Continuous fun u : ℝ =>
      gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u * Complex.exp (-(s * u)) :=
    fun s => continuous_gaussConv_signedV.mul (by fun_prop)
  have hcont' : Continuous fun u : ℝ =>
      gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u *
        (Complex.exp (-(s₀ * u)) * -(u : ℂ)) :=
    continuous_gaussConv_signedV.mul (by fun_prop)
  have hbound : ∀ u : ℝ, u ≤ 0 → ∀ s ∈ Metric.ball s₀ 1,
      ‖gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u *
          (Complex.exp (-(s * u)) * -(u : ℂ))‖ ≤ Real.exp (B ^ 2 / 2) * Real.exp u := by
    intro u hu s hs
    have hsre : |s.re| ≤ |s₀.re| + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have h1 := Complex.abs_re_le_norm (s - s₀)
      rw [Complex.sub_re] at h1
      have h2 := abs_sub_abs_le_abs_sub s.re s₀.re
      linarith
    have hre : (-(s * (u : ℂ))).re = -(s.re * u) := by simp
    have hnu : ‖-(u : ℂ)‖ ≤ Real.exp (-u) := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hu]
      linarith [Real.add_one_le_exp (-u)]
    rw [norm_mul, norm_mul, Complex.norm_exp, hre]
    calc ‖gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u‖ *
          (Real.exp (-(s.re * u)) * ‖-(u : ℂ)‖)
        ≤ (Real.exp (B ^ 2 / 2) * Real.exp (B * u)) *
            (Real.exp (-(s.re * u)) * Real.exp (-u)) :=
          mul_le_mul (norm_gaussConv_signedV_le u hB1)
            (mul_le_mul_of_nonneg_left hnu (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (by positivity)
      _ = Real.exp (B ^ 2 / 2) * Real.exp (B * u - s.re * u - u) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (B ^ 2 / 2) * Real.exp u := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          have h1 : s.re ≤ |s.re| := le_abs_self _
          rw [hB]
          nlinarith [mul_nonneg (sub_nonneg.2 (h1.trans hsre)) (neg_nonneg.2 hu)]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Iic (0 : ℝ)))
    (F := fun (s : ℂ) (u : ℝ) =>
      gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u * Complex.exp (-(s * u)))
    (F' := fun (s : ℂ) (u : ℝ) =>
      gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u *
        (Complex.exp (-(s * u)) * -(u : ℂ)))
    (x₀ := s₀) (bound := fun u : ℝ => Real.exp (B ^ 2 / 2) * Real.exp u)
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (integrableOn_negativeSample s₀) hcont'.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun u hu s hs => hbound u hu s hs))
    ((integrableOn_exp_Iic 0).const_mul _)
    (ae_of_all _ fun u s _ =>
      ((hasDerivAt_mul_const (u : ℂ)).fun_neg.cexp).const_mul
        (gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u))
  exact key.2.differentiableAt

/-- D22. Gaussian smoothing multiplies the Mellin transform by e^(s²/2): for Re s > 1,
∫_ℝ A(u) e^(−su) du = e^(s²/2) · (signed transform)(s), where A(u) = V*(eᵘ) is the convolution of
g(v) = V(eᵛ) and the signed transform is W(s)ζ(s+1)/(sζ(s)) (B4, B9). -/
theorem integral_gaussConv_signedV_mul_exp {s : ℂ} (hs : 1 < s.re) :
    ∫ u : ℝ, gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u *
        Complex.exp (-(s * u)) =
      Complex.exp (s ^ 2 / 2) * signedTransform s := by
  set h₀ : ℝ → ℂ := fun w => ((signedV (Real.exp w) : ℝ) : ℂ) * Complex.exp (-(s * w))
    with hh₀
  have hint₀ : Integrable h₀ := by
    have h := (integrable_comp_exp
      (fun t : ℝ => (t : ℂ) ^ (-s - 1) • ((signedV t : ℝ) : ℂ))).2 (mellinConvergent_signedV hs)
    refine h.congr (ae_of_all _ fun x => ?_)
    exact exp_smul_cpow_eq s x _
  have hM : ∫ w, h₀ w = signedTransform s := by
    rw [signedTransform_eq_mellin hs, mellin,
      ← integral_comp_exp (fun t : ℝ => (t : ℂ) ^ (-s - 1) • ((signedV t : ℝ) : ℂ))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact (exp_smul_cpow_eq s x _).symm
  have hA : ∀ u : ℝ, gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u *
      Complex.exp (-(s * u)) =
      ∫ z, ((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u))
        ∂(gaussianReal 0 1) := by
    intro u
    rw [gaussConv_ofReal, integral_mul_const]
  have hH : ∀ u z : ℝ, ((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u)) =
      h₀ (u + z) * Complex.exp (s * z) := by
    intro u z
    simp only [hh₀]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (u z : ℝ) =>
      ((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u)))
      (volume.prod (gaussianReal 0 1)) := by
    apply Measurable.aestronglyMeasurable
    have h1 : Measurable fun p : ℝ × ℝ => ((signedV (Real.exp (p.1 + p.2)) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp
        (measurable_signedV.comp (Real.measurable_exp.comp (measurable_fst.add measurable_snd)))
    have h2 : Measurable fun p : ℝ × ℝ => Complex.exp (-(s * (p.1 : ℂ))) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (-(s * (p.1 : ℂ)))).measurable
    exact h1.mul h2
  have hprod : Integrable (Function.uncurry fun (u z : ℝ) =>
      ((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u)))
      (volume.prod (gaussianReal 0 1)) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine ae_of_all _ fun z => ?_
      refine ((hint₀.comp_add_right z).mul_const (Complex.exp (s * z))).congr
        (ae_of_all _ fun u => ?_)
      exact (hH u z).symm
    · refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s.re).const_mul
        (∫ w, ‖h₀ w‖)).congr (ae_of_all _ fun z => ?_)
      have e1 : ∀ u : ℝ, ‖((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u))‖ =
          ‖h₀ (u + z)‖ * Real.exp (s.re * z) := by
        intro u
        rw [hH u z, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
      have e2 : ∫ u : ℝ, ‖h₀ (u + z)‖ = ∫ w, ‖h₀ w‖ :=
        integral_add_right_eq_self (fun w => ‖h₀ w‖) z
      show (∫ w, ‖h₀ w‖) * Real.exp (s.re * z) =
        ∫ u : ℝ, ‖((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u))‖
      rw [integral_congr_ae (ae_of_all _ e1), integral_mul_const, e2]
  have hmgf := complexMGF_id_gaussianReal (μ := 0) (v := 1) s
  simp only [complexMGF, id] at hmgf
  calc ∫ u : ℝ, gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) u *
        Complex.exp (-(s * u))
      = ∫ u : ℝ, ∫ z, ((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u))
          ∂(gaussianReal 0 1) := integral_congr_ae (ae_of_all _ hA)
    _ = ∫ z, (∫ u : ℝ, ((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u)))
          ∂(gaussianReal 0 1) := integral_integral_swap hprod
    _ = ∫ z, Complex.exp (s * z) * signedTransform s ∂(gaussianReal 0 1) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        have e2 : ∫ u : ℝ, h₀ (u + z) = ∫ w, h₀ w := integral_add_right_eq_self h₀ z
        show ∫ u : ℝ, ((signedV (Real.exp (u + z)) : ℝ) : ℂ) * Complex.exp (-(s * u)) =
          Complex.exp (s * z) * signedTransform s
        rw [integral_congr_ae (ae_of_all _ fun u => hH u z), integral_mul_const, e2, hM,
          mul_comm (signedTransform s)]
    _ = Complex.exp (s ^ 2 / 2) * signedTransform s := by
        rw [integral_mul_const, hmgf]
        congr 2
        simp

/-- The correction E(s) in (4.4) for g(v) = V(eᵛ): the telescoped contour continuation of
Lemma 4.1 minus the integral of A(u) e^(−su) over (−∞, 0]. -/
def sampledCorrection (a : ℝ) (s : ℂ) : ℂ :=
  quadratureContinuation a (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) s -
    negativeSampleIntegral s

/-- D22. For a > 0 the correction E(s) is holomorphic on Re s > 1 − 9π²/(2a³). -/
theorem differentiableOn_sampledCorrection {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (sampledCorrection a) {s : ℂ | 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re} :=
  (differentiableOn_quadratureContinuation ha measurable_signedV_exp.aestronglyMeasurable
    norm_signedV_exp_le).fun_sub differentiable_negativeSampleIntegral.differentiableOn

/-- D22, equation (4.4). For a > 0 and Re s > 1, with uₙ = a n^(2/3), wₙ = (2a/3) n^(−1/3) and
A(u) = V*(eᵘ): ∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) = e^(s²/2) · W(s)ζ(s+1)/(sζ(s)) + E(s). -/
theorem sampled_transform_eq {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, ((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
        gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ))
          ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)))) =
      Complex.exp (s ^ 2 / 2) * signedTransform s + sampledCorrection a s := by
  have h1 := quadratureError_eq_continuation ha measurable_signedV_exp.aestronglyMeasurable
    norm_signedV_exp_le hs
  rw [quadratureError] at h1
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) (integrableOn_negativeSample s)
    (integrableOn_quadrature measurable_signedV_exp.aestronglyMeasurable norm_signedV_exp_le hs)
  have h3 := integral_gaussConv_signedV_mul_exp hs
  rw [sampledCorrection, negativeSampleIntegral]
  linear_combination h1 + h2 + h3

/-! ## D23 · The positivity step -/

/-- e^(−v) ≤ 6/v³ for v > 0. -/
private lemma exp_neg_le_six_div' {v : ℝ} (hv : 0 < v) : Real.exp (-v) ≤ 6 / v ^ 3 := by
  have h := Real.pow_div_factorial_le_exp v hv.le 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos v) (pow_pos hv 3)]
  linarith

/-- ∑_{n ≥ 0} exp(−μ (n + 1)^(2/3)) converges for μ > 0. -/
private lemma summable_exp_neg_rpow {μ : ℝ} (hμ : 0 < μ) :
    Summable fun n : ℕ => Real.exp (-(μ * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) := by
  have hb : Summable fun n : ℕ => 6 / μ ^ 3 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hb
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hu : 0 < ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  have hcube : (((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  refine (exp_neg_le_six_div' (mul_pos hμ hu)).trans (le_of_eq ?_)
  rw [mul_pow, hcube, div_mul_div_comm, mul_one]

/-- (1 − 2^(1−s)) ζ(s+1)/s is analytic on Re s > 0. -/
private lemma analyticAt_signedNum {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta (z + 1) / z) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h1 : s + 1 ≠ 1 := by simpa using hs0
  have hz : AnalyticAt ℂ (fun z => riemannZeta (z + 1)) s :=
    (analyticOn_riemannZeta _ h1).comp (f := fun z : ℂ => z + 1) (by fun_prop)
  have hw : AnalyticAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s := by
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  exact (hw.mul hz).div analyticAt_id hs0

/-- The signed transform is the quotient of (1 − 2^(1−s)) ζ(s+1)/s by (s − 1)ζ(s). -/
private lemma signedTransform_eq_div (s : ℂ) :
    signedTransform s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta (s + 1) / s / regularZeta s :=
  rfl

/-- (1 − 2^(1−ρ)) ζ(ρ+1)/ρ ≠ 0 for 0 < Re ρ < 1. -/
private lemma signedNum_ne_zero {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    (1 - (2 : ℂ) ^ (1 - ρ)) * riemannZeta (ρ + 1) / ρ ≠ 0 := by
  have hρ0 : ρ ≠ 0 := fun h => by simp [h] at h0
  have hz : riemannZeta (ρ + 1) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by rw [Complex.add_re, Complex.one_re]; linarith)
  have hw : 1 - (2 : ℂ) ^ (1 - ρ) ≠ 0 := by
    intro h
    have h2 : (2 : ℂ) ^ (1 - ρ) = 1 := by linear_combination -h
    have hn := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (1 - ρ)
    rw [Complex.ofReal_ofNat, h2, norm_one, Complex.sub_re, Complex.one_re] at hn
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 - ρ.re) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  exact div_ne_zero (mul_ne_zero hw hz) hρ0

/-- Every element of `zeroRealParts` is less than 1. -/
private lemma lt_one_of_mem_zeroRealParts {x : ℝ} (hx : x ∈ zeroRealParts) : x < 1 := by
  obtain ⟨s, hz, -, -, rfl⟩ := hx
  exact lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz

/-- Θ ≤ 1. -/
private lemma sSup_zeroRealParts_le_one : sSup zeroRealParts ≤ 1 :=
  csSup_le zeroRealParts_nonempty fun _ hx => (lt_one_of_mem_zeroRealParts hx).le

/-- D23, the positivity step of Theorem 4.3. Let a > 0 with a³ ≤ 9π², 1/2 < θ and C real. If
V*(Xₙ) ≤ C Xₙ^θ for every n ≥ 1, with Xₙ = e^(a n^(2/3)) (stated with n + 1 for n : ℕ), then every
nontrivial zero of ζ has real part at most θ: Θ ≤ θ. -/
theorem sSup_zeroRealParts_le_of_sampled_bound {a θ C : ℝ} (ha : 0 < a)
    (ha3 : a ^ 3 ≤ 9 * Real.pi ^ 2) (hθ : 1 / 2 < θ)
    (hbound : ∀ n : ℕ, smoothV (Real.exp (a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) ≤
      C * Real.exp (θ * (a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))) :
    sSup zeroRealParts ≤ θ := by
  rcases le_or_gt 1 θ with hθ1 | hθ1
  · exact sSup_zeroRealParts_le_one.trans hθ1
  have hθ0 : 0 < θ := by linarith
  -- the half-plane of Lemma 4.1 contains Re s > 1/2
  have hhalf : 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) ≤ 1 / 2 := by
    have h : 1 / 2 ≤ 9 * Real.pi ^ 2 / (2 * a ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hgm : AEStronglyMeasurable (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) :=
    measurable_signedV_exp.aestronglyMeasurable
  -- weights, nodes and the nonnegative coefficients
  set w : ℕ → ℝ := fun n => 2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) with hw_def
  set u : ℕ → ℝ := fun n => a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) with hu_def
  set ω : ℕ → ℝ := fun n => w n * (C * Real.exp (θ * u n) - smoothV (Real.exp (u n)))
    with hω_def
  have hw0 : ∀ n, 0 < w n := fun n => by simp only [hw_def]; positivity
  have hu0 : ∀ n, 0 ≤ u n := fun n => by simp only [hu_def]; positivity
  have hω0 : ∀ n, 0 ≤ ω n := fun n => mul_nonneg (hw0 n).le (sub_nonneg.2 (hbound n))
  -- the comparison series S(t) = ∑ wₙ e^(−t uₙ)
  have hS_summ : ∀ t : ℝ, 0 < t → Summable fun n => w n * Real.exp (-t * u n) := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw0 n).le (Real.exp_pos _).le)
      (fun n => ?_) ((summable_exp_neg_rpow (mul_pos ht ha)).mul_left (2 * a / 3))
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hle : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have he : Real.exp (-t * u n) = Real.exp (-(t * a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) := by
      congr 1
      simp only [hu_def]
      ring
    rw [he]
    show 2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) *
        Real.exp (-(t * a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) ≤
      2 * a / 3 * Real.exp (-(t * a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
    have h23 : 0 ≤ 2 * a / 3 := by positivity
    calc 2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) *
          Real.exp (-(t * a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)))
        ≤ 2 * a / 3 * 1 * Real.exp (-(t * a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h23) (Real.exp_pos _).le
      _ = 2 * a / 3 * Real.exp (-(t * a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) := by ring
  have hS_diff : DifferentiableOn ℂ (sampledSeries w u) {t : ℂ | 0 < t.re} := by
    intro t ht
    have ht' : 0 < t.re := ht
    have h := differentiableOn_sampledSeries (fun n => (hw0 n).le) hu0
      (hS_summ (t.re / 2) (by linarith))
    exact (h.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show t.re / 2 < t.re by linarith))).differentiableWithinAt
  -- the quadrature series for Re s > 1
  set Q : ℂ → ℂ := fun s => ∑' n : ℕ, ((2 * a / 3 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) *
      gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ))
        ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(s * ((a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ))) with hQ_def
  have hQ : ∀ s : ℂ, 1 < s.re →
      Q s = Complex.exp (s ^ 2 / 2) * signedTransform s + sampledCorrection a s :=
    fun s hs => sampled_transform_eq ha hs
  -- the nonnegative series D(s) = C S(s − θ) − Q(s) for Re s > 1
  have hD_eq : ∀ s : ℂ, 1 < s.re →
      sampledSeries ω u s = C * sampledSeries w u (s - θ) - Q s := by
    intro s hs
    have hs1 : Summable fun n => (w n : ℂ) * Complex.exp (-(s - θ) * (u n : ℂ)) :=
      (summable_sampledSeries (fun n => (hw0 n).le) hu0 (hS_summ (s.re - θ) (by linarith))
        (le_of_eq (by rw [Complex.sub_re, Complex.ofReal_re]))).of_norm
    have hs2 := (summable_quadrature ha norm_signedV_exp_le hs).of_norm
    simp only [hQ_def, sampledSeries]
    rw [← tsum_mul_left, ← (hs1.mul_left (C : ℂ)).tsum_sub hs2]
    refine tsum_congr fun n => ?_
    show ((w n * (C * Real.exp (θ * u n) - smoothV (Real.exp (u n))) : ℝ) : ℂ) *
        Complex.exp (-s * (u n : ℂ)) =
      (C : ℂ) * ((w n : ℂ) * Complex.exp (-(s - θ) * (u n : ℂ))) -
        (w n : ℂ) * gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ)) (u n : ℂ) *
          Complex.exp (-(s * (u n : ℂ)))
    rw [gaussConv_signedV]
    have e1 : Complex.exp (-(s - θ) * (u n : ℂ)) =
        Complex.exp ((θ : ℂ) * (u n : ℂ)) * Complex.exp (-s * (u n : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [e1]
    push_cast
    ring_nf
  -- the strip around the real ray where the signed transform is regular
  obtain ⟨δ, hδ, hstrip⟩ := exists_strip_regularZeta_ne_zero hθ0
  set U : Set ℂ := {s : ℂ | θ < s.re} ∩ {s : ℂ | -δ < s.im} ∩ {s : ℂ | s.im < δ} with hU_def
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hU_conv : Convex ℝ U :=
    ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_im_gt (-δ))).inter
      (convex_halfSpace_im_lt δ)
  have hU_re : ∀ s ∈ U, θ < s.re := fun s hs => hs.1.1
  have hST : ∀ s ∈ U, AnalyticAt ℂ signedTransform s := by
    intro s hs
    have hre := hU_re s hs
    have him : |s.im| < δ := abs_lt.2 ⟨hs.1.2, hs.2⟩
    have hreg := hstrip s hre.le him
    refine analyticAt_signedTransform (by linarith) ?_
    rcases eq_or_ne s 1 with h | h
    · rw [h]; exact riemannZeta_one_ne_zero
    · intro hz
      apply hreg
      rw [regularZeta, Function.update_of_ne h]
      show (s - 1) * riemannZeta s = 0
      rw [hz, mul_zero]
  -- the continuation f of D on U
  set f : ℂ → ℂ := fun s =>
    C * sampledSeries w u (s - θ) - (Complex.exp (s ^ 2 / 2) * signedTransform s +
      sampledCorrection a s) with hf_def
  have hf_diff : DifferentiableOn ℂ f U := by
    intro s hs
    have hre := hU_re s hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => sampledSeries w u (s - θ)) s := by
      have hmem : s - (θ : ℂ) ∈ {t : ℂ | 0 < t.re} := by
        show 0 < (s - (θ : ℂ)).re
        rw [Complex.sub_re, Complex.ofReal_re]
        linarith
      have hd := (hS_diff.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem))
      exact hd.comp s ((differentiableAt_id).sub_const (θ : ℂ))
    have h2 : DifferentiableAt ℂ signedTransform s := (hST s hs).differentiableAt
    have h3 : DifferentiableAt ℂ (sampledCorrection a) s :=
      (differentiableOn_sampledCorrection ha).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re by linarith))
    have h4 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (s ^ 2 / 2)) s := by fun_prop
    exact (((h1.const_mul (C : ℂ)).sub ((h4.mul h2).add h3))).differentiableWithinAt
  have hfD : ∀ s : ℂ, 1 < s.re → f s = sampledSeries ω u s := by
    intro s hs
    rw [hD_eq s hs, hQ s hs]
  -- the abscissa set of the nonnegative series
  set T : Set ℝ := {t : ℝ | Summable fun n => ω n * Real.exp (-t * u n)} with hT_def
  have hT_up : ∀ t t' : ℝ, t ∈ T → t ≤ t' → t' ∈ T := by
    intro t t' ht htt'
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hω0 n) (Real.exp_pos _).le)
      (fun n => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hω0 n)) ht
    nlinarith [hu0 n]
  have hT_big : ∀ t : ℝ, 1 < t → t ∈ T := by
    intro t ht
    have hst : 1 < (t : ℂ).re := by rw [Complex.ofReal_re]; exact ht
    have hq := summable_quadrature ha norm_signedV_exp_le hst
    have hr : Summable fun n => w n * smoothV (Real.exp (u n)) * Real.exp (-t * u n) := by
      refine Summable.of_norm (hq.congr fun n => ?_)
      show ‖((w n : ℝ) : ℂ) * gaussConv (fun v : ℝ => ((signedV (Real.exp v) : ℝ) : ℂ))
          (u n : ℂ) * Complex.exp (-((t : ℂ) * (u n : ℂ)))‖ =
        ‖w n * smoothV (Real.exp (u n)) * Real.exp (-t * u n)‖
      rw [gaussConv_signedV, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        ← neg_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real]
    have hc := ((hS_summ (t - θ) (by linarith)).mul_left C).sub hr
    refine hc.congr fun n => ?_
    show C * (w n * Real.exp (-(t - θ) * u n)) -
        w n * smoothV (Real.exp (u n)) * Real.exp (-t * u n) =
      w n * (C * Real.exp (θ * u n) - smoothV (Real.exp (u n))) * Real.exp (-t * u n)
    have e : Real.exp (-(t - θ) * u n) = Real.exp (θ * u n) * Real.exp (-t * u n) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have hD_diff : ∀ c : ℝ, (∀ t : ℝ, c < t → t ∈ T) →
      DifferentiableOn ℂ (sampledSeries ω u) {s : ℂ | c < s.re} := by
    intro c hc s hs
    have hs' : c < s.re := hs
    have ht : (c + s.re) / 2 ∈ T := hc _ (by linarith)
    have h := differentiableOn_sampledSeries hω0 hu0 ht
    exact (h.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (c + s.re) / 2 < s.re by linarith))).differentiableWithinAt
  -- Lemma 2.2: the series converges for every real t > θ
  have hT_all : ∀ t : ℝ, θ < t → t ∈ T := by
    by_cases hbdd : BddBelow T
    · have hTne : T.Nonempty := ⟨2, hT_big 2 (by norm_num)⟩
      set c := sInf T with hc_def
      have hc1 : ∀ t : ℝ, c < t → t ∈ T := by
        intro t ht
        obtain ⟨t', ht'T, ht'lt⟩ := exists_lt_of_csInf_lt hTne ht
        exact hT_up t' t ht'T ht'lt.le
      have hc2 : ∀ t : ℝ, t < c → t ∉ T := fun t ht hmem =>
        absurd (csInf_le hbdd hmem) (not_le.2 ht)
      have hc3 : c ≤ 2 := csInf_le hbdd (hT_big 2 (by norm_num))
      have hcθ : c ≤ θ := by
        have hreal : ∀ y : ℝ, θ < y → (y : ℂ) ∈ U := by
          intro y hy
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · show θ < (y : ℂ).re
            rw [Complex.ofReal_re]
            exact hy
          · show -δ < (y : ℂ).im
            rw [Complex.ofReal_im]
            linarith
          · show (y : ℂ).im < δ
            rw [Complex.ofReal_im]
            exact hδ
        refine sampled_abscissa_le_of_regular hω0 hu0 (c := c) ⟨hc1, hc2⟩ hU_open hf_diff
          hreal ?_
        -- identity theorem on U ∩ {Re s > c}
        intro s hs hcs
        set W : Set ℂ := U ∩ {s : ℂ | c < s.re} with hW_def
        have hW_open : IsOpen W :=
          hU_open.inter (isOpen_lt continuous_const Complex.continuous_re)
        have hW_conv : Convex ℝ W := hU_conv.inter (convex_halfSpace_re_gt c)
        have h3W : (3 : ℂ) ∈ W := by
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · show θ < (3 : ℂ).re
            rw [show (3 : ℂ).re = 3 by norm_num]
            linarith
          · show -δ < (3 : ℂ).im
            rw [show (3 : ℂ).im = 0 by norm_num]
            linarith
          · show (3 : ℂ).im < δ
            rw [show (3 : ℂ).im = 0 by norm_num]
            exact hδ
          · show c < (3 : ℂ).re
            rw [show (3 : ℂ).re = 3 by norm_num]
            linarith
        have hfW : AnalyticOnNhd ℂ f W := (hf_diff.mono inter_subset_left).analyticOnNhd hW_open
        have hDW : AnalyticOnNhd ℂ (sampledSeries ω u) W :=
          ((hD_diff c hc1).mono inter_subset_right).analyticOnNhd hW_open
        have hev : f =ᶠ[𝓝 (3 : ℂ)] sampledSeries ω u := by
          have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (3 : ℂ) :=
            (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
          filter_upwards [hmem] with s hs1
          exact hfD s hs1
        exact hfW.eqOn_of_preconnected_of_eventuallyEq hDW hW_conv.isPreconnected h3W hev
          ⟨hs, hcs⟩
      exact fun t ht => hc1 t (lt_of_le_of_lt hcθ ht)
    · intro t _
      obtain ⟨y, hyT, hyt⟩ := not_bddBelow_iff.1 hbdd t
      exact hT_up y t hyT hyt.le
  -- the signed transform continues holomorphically to Re s > θ
  have hDθ := hD_diff θ hT_all
  set G : ℂ → ℂ := fun s => Complex.exp (-(s ^ 2 / 2)) *
    (C * sampledSeries w u (s - θ) - sampledSeries ω u s - sampledCorrection a s) with hG_def
  set V : Set ℂ := {s : ℂ | θ < s.re} with hV_def
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hG_diff : DifferentiableOn ℂ G V := by
    intro s hs
    have hre : θ < s.re := hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => sampledSeries w u (s - θ)) s := by
      have hmem : s - (θ : ℂ) ∈ {t : ℂ | 0 < t.re} := by
        show 0 < (s - (θ : ℂ)).re
        rw [Complex.sub_re, Complex.ofReal_re]
        linarith
      exact (hS_diff.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)).comp s
        ((differentiableAt_id).sub_const (θ : ℂ))
    have h2 : DifferentiableAt ℂ (sampledSeries ω u) s :=
      hDθ.differentiableAt (hV_open.mem_nhds hs)
    have h3 : DifferentiableAt ℂ (sampledCorrection a) s :=
      (differentiableOn_sampledCorrection ha).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 1 - 9 * Real.pi ^ 2 / (2 * a ^ 3) < s.re by linarith))
    have h4 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (-(s ^ 2 / 2))) s := by fun_prop
    exact (h4.mul (((h1.const_mul (C : ℂ)).sub h2).sub h3)).differentiableWithinAt
  have hG_eq : ∀ s : ℂ, 1 < s.re → G s = signedTransform s := by
    intro s hs
    have e : C * sampledSeries w u (s - θ) - sampledSeries ω u s - sampledCorrection a s =
        Complex.exp (s ^ 2 / 2) * signedTransform s := by
      rw [hD_eq s hs, hQ s hs]
      ring
    show Complex.exp (-(s ^ 2 / 2)) *
        (C * sampledSeries w u (s - θ) - sampledSeries ω u s - sampledCorrection a s) =
      signedTransform s
    rw [e, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  -- multiply by (s − 1)ζ(s) and use the identity theorem on Re s > θ
  have hnum : AnalyticOnNhd ℂ
      (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta (z + 1) / z) V :=
    fun s hs => analyticAt_signedNum (by have : θ < s.re := hs; linarith)
  have hGz : AnalyticOnNhd ℂ (fun z => G z * regularZeta z) V :=
    fun s hs => (hG_diff.analyticOnNhd hV_open s hs).mul (analyticAt_regularZeta s)
  have h3V : (3 : ℂ) ∈ V := by
    show θ < (3 : ℂ).re
    rw [show (3 : ℂ).re = 3 by norm_num]
    linarith
  have hev : (fun z => G z * regularZeta z) =ᶠ[𝓝 (3 : ℂ)]
      (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta (z + 1) / z) := by
    have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs1
    have hs1' : 1 < s.re := hs1
    have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1'; exact lt_irrefl _ hs1'
    have hreg : regularZeta s ≠ 0 := by
      rw [regularZeta, Function.update_of_ne hne1]
      exact mul_ne_zero (sub_ne_zero.2 hne1) (riemannZeta_ne_zero_of_one_lt_re hs1')
    show G s * regularZeta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta (s + 1) / s
    rw [hG_eq s hs1', signedTransform_eq_div, div_mul_cancel₀ _ hreg]
  have hEq := hGz.eqOn_of_preconnected_of_eventuallyEq hnum
    (convex_halfSpace_re_gt θ).isPreconnected h3V hev
  -- no zero with real part above θ
  refine csSup_le zeroRealParts_nonempty fun x hx => ?_
  by_contra hxθ
  have hxθ' : θ < x := lt_of_not_ge hxθ
  obtain ⟨ρ, hz, -, hρ1, rfl⟩ := hx
  have hρV : ρ ∈ V := hxθ'
  have hρlt : ρ.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have h := hEq hρV
  have hreg : regularZeta ρ = 0 := by
    rw [regularZeta, Function.update_of_ne hρ1]
    show (ρ - 1) * riemannZeta ρ = 0
    rw [hz, mul_zero]
  simp only [hreg, mul_zero] at h
  exact signedNum_ne_zero (by linarith) hρlt h.symm

/-! ## D24 · Assembly of the exponent -/

/-- From a bound for the negative part, the exponent is eventually at most m + ε. -/
private lemma eventually_exponent_le {J X : ℕ → ℝ} (hX : ∀ n, 1 < X n)
    (hXtop : Tendsto X atTop atTop) {m C : ℝ} (hm : 0 ≤ m) (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, max 0 (-J n) ≤ C * X n ^ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, negativePartExponent J X n ≤ m + ε := by
  have hsmall : Tendsto (fun n => Real.log (1 + C) / Real.log (X n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hXtop)
  filter_upwards [h, (tendsto_order.mp hsmall).2 ε hε] with n hn hs
  have hX1 := hX n
  have hX0 : 0 < X n := by linarith
  have hpow : 1 ≤ X n ^ m := Real.one_le_rpow hX1.le hm
  have hmax : 0 ≤ max 0 (-J n) := le_max_left _ _
  have harg : 1 + max 0 (-J n) ≤ (1 + C) * X n ^ m := by nlinarith
  have hlog := Real.log_le_log (by linarith) harg
  rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hX0 m).ne', Real.log_rpow hX0] at hlog
  have hL : 0 < Real.log (X n) := Real.log_pos hX1
  have hs' : Real.log (1 + C) < ε * Real.log (X n) := by rwa [div_lt_iff₀ hL] at hs
  unfold negativePartExponent
  rw [div_le_iff₀ hL]
  nlinarith

/-- D24. C16 gives a subpower reconstruction: for K ≥ 0 and η > 0 there is C such that
|J_K(X) + V*(X)/√X| ≤ C X^η for every X with log X ≥ 1. -/
theorem abs_reconstruction_le_rpow {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤ C * X ^ η := by
  set c₀ : ℝ := 1 / 2 + 2 * K + 1 / (4 * η) with hc₀
  refine ⟨4 * (4 / η + 2) * Real.exp c₀ + 4 * Real.exp (1 / 2) + 40, fun X hX hL => ?_⟩
  have h := abs_reconstruction_le_trivial hK hX hL
  set L : ℝ := Real.log X with hLdef
  have hL0 : 0 < L := by linarith
  have hXη : X ^ η = Real.exp (L * η) := by rw [Real.rpow_def_of_pos hX]
  have hXη1 : 1 ≤ X ^ η := by rw [hXη]; exact Real.one_le_exp (mul_nonneg hL0.le hη.le)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  -- log L ≤ 2√L
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos hsL
    have h2 := Real.log_pow (Real.sqrt L) 2
    rw [hsq] at h2
    push_cast at h2
    linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  -- d_K ≤ √L/2 + 1/2 + 2K
  have hd : cutoffD K X ≤ Real.sqrt L / 2 + 1 / 2 + 2 * K := by
    rw [cutoffD, ← hLdef]
    have h1 : K * Real.log L / Real.sqrt L ≤ 2 * K := by
      rw [div_le_iff₀ hsL]
      nlinarith [mul_le_mul_of_nonneg_left hlogL hK]
    linarith
  -- √L/2 ≤ ηL/4 + 1/(4η)
  have hamgm : Real.sqrt L / 2 ≤ η * L / 4 + 1 / (4 * η) := by
    have h4 : 0 < 4 * η := by positivity
    have e2 : (η * L / 4 + 1 / (4 * η)) * (4 * η) = η ^ 2 * L + 1 := by
      first
        | (field_simp; ring)
        | field_simp
    have key : Real.sqrt L / 2 * (4 * η) ≤ (η * L / 4 + 1 / (4 * η)) * (4 * η) := by
      rw [e2]
      have e1 : η ^ 2 * Real.sqrt L ^ 2 = η ^ 2 * L := by rw [hsq]
      nlinarith [sq_nonneg (η * Real.sqrt L - 1)]
    exact le_of_mul_le_mul_right key h4
  have hd2 : cutoffD K X ≤ η * L / 4 + c₀ := by rw [hc₀]; linarith
  have hηL4 : 0 ≤ η * L / 4 := div_nonneg (mul_nonneg hη.le hL0.le) (by norm_num)
  have hE1 : Real.exp (η * L / 4) ≥ 1 := Real.one_le_exp hηL4
  have h4η : 0 < 4 / η := div_pos (by norm_num) hη
  have hcoef : 0 ≤ 4 / η + 2 := by linarith
  have hc₀0 : 0 ≤ c₀ := by
    have : 0 < 1 / (4 * η) := by positivity
    rw [hc₀]
    linarith
  -- L + 2 ≤ (4/η + 2) e^(ηL/4)
  have hLexp : L + 2 ≤ (4 / η + 2) * Real.exp (η * L / 4) := by
    have h1 := Real.add_one_le_exp (η * L / 4)
    have h2 : L ≤ 4 / η * Real.exp (η * L / 4) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith
    nlinarith
  -- e^(d_K) + 1 ≤ 2 e^(c₀) e^(ηL/4)
  have hdexp : Real.exp (cutoffD K X) + 1 ≤ 2 * (Real.exp c₀ * Real.exp (η * L / 4)) := by
    have h1 : Real.exp (cutoffD K X) ≤ Real.exp c₀ * Real.exp (η * L / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : 1 ≤ Real.exp c₀ * Real.exp (η * L / 4) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    linarith
  have hterm1 : 2 * (L + 2) * (Real.exp (cutoffD K X) + 1) ≤
      4 * (4 / η + 2) * Real.exp c₀ * X ^ η := by
    have hexp2 : Real.exp (η * L / 4) * Real.exp (η * L / 4) ≤ X ^ η := by
      rw [← Real.exp_add, hXη]
      exact Real.exp_le_exp.2 (by nlinarith [mul_pos hη hL0])
    have hA : 0 ≤ L + 2 := by linarith
    have hB : 0 ≤ Real.exp (cutoffD K X) + 1 := by positivity
    calc 2 * (L + 2) * (Real.exp (cutoffD K X) + 1)
        ≤ 2 * ((4 / η + 2) * Real.exp (η * L / 4)) *
            (2 * (Real.exp c₀ * Real.exp (η * L / 4))) := by
          exact mul_le_mul (by linarith) hdexp hB
            (mul_nonneg zero_le_two (mul_nonneg hcoef (Real.exp_pos _).le))
      _ = 4 * (4 / η + 2) * Real.exp c₀ *
            (Real.exp (η * L / 4) * Real.exp (η * L / 4)) := by ring
      _ ≤ 4 * (4 / η + 2) * Real.exp c₀ * X ^ η :=
          mul_le_mul_of_nonneg_left hexp2
            (mul_nonneg (mul_nonneg (by norm_num) hcoef) (Real.exp_pos _).le)
  have hterm2 : 4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log L)) / L ≤
      4 * Real.exp (1 / 2) := by
    have h1 : Real.exp (-(2 * K * Real.log L)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ 2 * K * Real.log L := mul_nonneg (mul_nonneg zero_le_two hK) hlogL0
      linarith)
    rw [div_le_iff₀ hL0]
    have h2 : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hterm3 : 40 * Real.exp (-(K * Real.log L)) / Real.sqrt L ≤ 40 := by
    have h1 : Real.exp (-(K * Real.log L)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ K * Real.log L := mul_nonneg hK hlogL0
      linarith)
    have hs1 : 1 ≤ Real.sqrt L := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hL
    rw [div_le_iff₀ hsL]
    nlinarith
  have hconst : 4 * Real.exp (1 / 2) + 40 ≤ (4 * Real.exp (1 / 2) + 40) * X ^ η := by
    have : 0 ≤ 4 * Real.exp (1 / 2) + 40 := by positivity
    nlinarith
  calc |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X|
      ≤ 2 * (L + 2) * (Real.exp (cutoffD K X) + 1) +
          4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log L)) / L +
          40 * Real.exp (-(K * Real.log L)) / Real.sqrt L := h
    _ ≤ (4 * (4 / η + 2) * Real.exp c₀ + 4 * Real.exp (1 / 2) + 40) * X ^ η := by
        nlinarith

/-- The cube bound a³ ≤ 9π² from a ≤ (9π²)^(1/3). -/
private lemma cube_le_of_le_cbrt {a : ℝ} (ha : 0 < a) (h : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ)) :
    a ^ 3 ≤ 9 * Real.pi ^ 2 := by
  have h3 := pow_le_pow_left₀ ha.le h 3
  have e : ((9 * Real.pi ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 9 * Real.pi ^ 2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rwa [e] at h3

/-- D24. Theorem 4.3 for a general reconstruction. Let 0 < a ≤ (9π²)^(1/3), Xₙ = `sampleScale a n`
(e^(a n^(2/3)) for n ≥ 1) and let J : ℕ → ℝ satisfy J(n) + V*(Xₙ)/√Xₙ = O_η(Xₙ^η) for every
η > 0. Then the exponent log(1 + max(0, −J(n)))/log Xₙ is eventually bounded above and its limsup
equals Θ − 1/2, Θ the supremum of the real parts of the nontrivial zeros of ζ. -/
theorem exact_exponent_of_subpower {a : ℝ} (ha : 0 < a)
    (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ)) (J : ℕ → ℝ)
    (hJ : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ n in atTop,
      |J n + smoothV (sampleScale a n) / Real.sqrt (sampleScale a n)| ≤
        C * sampleScale a n ^ η) :
    IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J (sampleScale a)) ∧
      limsup (negativePartExponent J (sampleScale a)) atTop = sSup zeroRealParts - 1 / 2 := by
  have ha3' := cube_le_of_le_cbrt ha ha3
  have hX : ∀ n, 1 < sampleScale a n := one_lt_sampleScale ha
  have hXtop : Tendsto (sampleScale a) atTop atTop := tendsto_sampleScale ha
  have hΘ2 : 1 / 2 ≤ sSup zeroRealParts := half_le_sSup_zeroRealParts
  have hΘ1 : sSup zeroRealParts ≤ 1 := sSup_zeroRealParts_le_one
  -- the upper estimate for the negative part
  have hupper : ∀ σ η : ℝ, sSup zeroRealParts < σ → 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, max 0 (-J n) ≤ C * sampleScale a n ^ (max (σ - 1 / 2) η) := by
    intro σ η hσ hη
    obtain ⟨C₁, hC₁, hV⟩ := smoothV_upper_exponent_unconditional hσ
    obtain ⟨C₂, hJ₂⟩ := hJ η hη
    refine ⟨C₁ + |C₂|, add_nonneg hC₁ (abs_nonneg _), ?_⟩
    filter_upwards [hJ₂] with n hJn
    have hXn := hX n
    have hX0 : 0 < sampleScale a n := by linarith
    have hs : 0 < Real.sqrt (sampleScale a n) := Real.sqrt_pos.2 hX0
    have hV' : |smoothV (sampleScale a n) / Real.sqrt (sampleScale a n)| ≤
        C₁ * sampleScale a n ^ (σ - 1 / 2) := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      have e : sampleScale a n ^ (σ - 1 / 2) * Real.sqrt (sampleScale a n) =
          sampleScale a n ^ σ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0]
        ring_nf
      calc |smoothV (sampleScale a n)| ≤ C₁ * sampleScale a n ^ σ := hV _ hX0
        _ = C₁ * sampleScale a n ^ (σ - 1 / 2) * Real.sqrt (sampleScale a n) := by
            rw [mul_assoc, e]
    have hm1 : sampleScale a n ^ (σ - 1 / 2) ≤ sampleScale a n ^ (max (σ - 1 / 2) η) :=
      Real.rpow_le_rpow_of_exponent_le hXn.le (le_max_left _ _)
    have hm2 : sampleScale a n ^ η ≤ sampleScale a n ^ (max (σ - 1 / 2) η) :=
      Real.rpow_le_rpow_of_exponent_le hXn.le (le_max_right _ _)
    have h3 : C₂ * sampleScale a n ^ η ≤ |C₂| * sampleScale a n ^ (max (σ - 1 / 2) η) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.rpow_pos_of_pos hX0 η).le).trans
        (mul_le_mul_of_nonneg_left hm2 (abs_nonneg C₂))
    have h4 : C₁ * sampleScale a n ^ (σ - 1 / 2) ≤
        C₁ * sampleScale a n ^ (max (σ - 1 / 2) η) := mul_le_mul_of_nonneg_left hm1 hC₁
    have h5 := le_abs_self (smoothV (sampleScale a n) / Real.sqrt (sampleScale a n))
    have h6 := neg_le_abs (J n + smoothV (sampleScale a n) / Real.sqrt (sampleScale a n))
    have e7 : (C₁ + |C₂|) * sampleScale a n ^ (max (σ - 1 / 2) η) =
        C₁ * sampleScale a n ^ (max (σ - 1 / 2) η) +
          |C₂| * sampleScale a n ^ (max (σ - 1 / 2) η) := add_mul _ _ _
    apply max_le
    · exact mul_nonneg (add_nonneg hC₁ (abs_nonneg _)) (Real.rpow_pos_of_pos hX0 _).le
    · linarith
  have hnonneg : ∀ n, 0 ≤ negativePartExponent J (sampleScale a) n :=
    negativePartExponent_nonneg J _ hX
  -- eventual upper boundedness
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J (sampleScale a)) := by
    obtain ⟨C, hC, hev⟩ := hupper 2 1 (by linarith) one_pos
    exact isBoundedUnder_of_eventually_le (eventually_exponent_le hX hXtop
      (le_max_of_le_right zero_le_one) hC hev one_pos)
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (negativePartExponent J (sampleScale a)) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hnonneg)
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · -- limsup ≤ Θ − 1/2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨C, hC, hev⟩ := hupper (sSup zeroRealParts + ε / 2) (ε / 2) (by linarith)
      (by linarith)
    have hmax : max (sSup zeroRealParts + ε / 2 - 1 / 2) (ε / 2) =
        sSup zeroRealParts + ε / 2 - 1 / 2 := max_eq_left (by linarith)
    rw [hmax] at hev
    refine limsup_le_of_le hcob ?_
    filter_upwards [eventually_exponent_le hX hXtop (by linarith) hC hev (half_pos hε)] with n hn
    linarith
  · -- Θ − 1/2 ≤ limsup
    have hL0 : 0 ≤ limsup (negativePartExponent J (sampleScale a)) atTop :=
      le_limsup_of_frequently_le (Eventually.of_forall hnonneg).frequently hbdd
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    set Lm := limsup (negativePartExponent J (sampleScale a)) atTop with hLm
    set θ : ℝ := (Lm + 1 / 2 + sSup zeroRealParts) / 2 with hθ_def
    have hθ1 : 1 / 2 < θ := by rw [hθ_def]; linarith
    have hθ2 : θ < sSup zeroRealParts := by rw [hθ_def]; linarith
    have hθ3 : Lm < θ - 1 / 2 := by rw [hθ_def]; linarith
    -- eventually the negative part is at most Xₙ^(θ − 1/2)
    have hev := eventually_lt_of_limsup_lt hθ3 hbdd
    obtain ⟨C₂, hJ₂⟩ := hJ (θ - 1 / 2) (by linarith)
    have htail : ∀ᶠ n in atTop, smoothV (sampleScale a n) ≤
        (1 + |C₂|) * sampleScale a n ^ θ := by
      filter_upwards [hev, hJ₂] with n hn hJn
      have hXn := hX n
      have hX0 : 0 < sampleScale a n := by linarith
      have hL : 0 < Real.log (sampleScale a n) := Real.log_pos hXn
      have hs : 0 < Real.sqrt (sampleScale a n) := Real.sqrt_pos.2 hX0
      have hneg : max 0 (-J n) ≤ sampleScale a n ^ (θ - 1 / 2) := by
        have h1 : Real.log (1 + max 0 (-J n)) < (θ - 1 / 2) * Real.log (sampleScale a n) := by
          have := hn
          unfold negativePartExponent at this
          rwa [div_lt_iff₀ hL] at this
        rw [← Real.log_rpow hX0] at h1
        have h2 := (Real.log_lt_log_iff (by positivity)
          (Real.rpow_pos_of_pos hX0 _)).1 h1
        linarith
      have h3 : C₂ * sampleScale a n ^ (θ - 1 / 2) ≤ |C₂| * sampleScale a n ^ (θ - 1 / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.rpow_pos_of_pos hX0 _).le
      have h4 := le_abs_self (J n + smoothV (sampleScale a n) / Real.sqrt (sampleScale a n))
      have h5 := le_max_right 0 (-J n)
      have hdiv : smoothV (sampleScale a n) / Real.sqrt (sampleScale a n) ≤
          (1 + |C₂|) * sampleScale a n ^ (θ - 1 / 2) := by
        have e : (1 + |C₂|) * sampleScale a n ^ (θ - 1 / 2) =
            sampleScale a n ^ (θ - 1 / 2) + |C₂| * sampleScale a n ^ (θ - 1 / 2) := by ring
        rw [e]
        linarith
      have e2 : sampleScale a n ^ (θ - 1 / 2) * Real.sqrt (sampleScale a n) =
          sampleScale a n ^ θ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0]
        ring_nf
      rw [div_le_iff₀ hs] at hdiv
      calc smoothV (sampleScale a n)
          ≤ (1 + |C₂|) * sampleScale a n ^ (θ - 1 / 2) * Real.sqrt (sampleScale a n) := hdiv
        _ = (1 + |C₂|) * sampleScale a n ^ θ := by rw [mul_assoc, e2]
    -- absorb the finite prefix
    obtain ⟨N, hN⟩ := eventually_atTop.1 htail
    obtain ⟨D, -, hD⟩ := absorb_prefix (fun n => -smoothV (sampleScale a n))
      (fun n => sampleScale a n ^ θ)
      (fun n => Real.rpow_pos_of_pos (by linarith [hX n]) θ) N (1 + |C₂|)
      (fun n hn => by
        have := hN n hn
        show -((1 + |C₂|) * sampleScale a n ^ θ) ≤ -smoothV (sampleScale a n)
        linarith)
    have hbound : ∀ n : ℕ, smoothV (Real.exp (a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) ≤
        D * Real.exp (θ * (a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) := by
      intro n
      have h : -(D * sampleScale a (n + 1) ^ θ) ≤ -smoothV (sampleScale a (n + 1)) :=
        hD (n + 1) (by omega)
      rw [sampleScale_eq (by omega : 1 ≤ n + 1) a] at h
      rw [← Real.exp_mul, mul_comm (a * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) θ] at h
      linarith
    have := sSup_zeroRealParts_le_of_sampled_bound ha ha3' hθ1 hbound
    linarith

/-! ## D4 · Theorem 4.3 -/

/-- The sampled reconstruction J_K(Xₙ) = J_{H_K, T_K}(Xₙ) of Theorem 4.3, with Xₙ =
`sampleScale a n` and the cutoffs (3.4). -/
def sampledJ (a K : ℝ) (n : ℕ) : ℝ :=
  quadJ (sampleScale a n) (cutoffH K (sampleScale a n)) (cutoffT K (sampleScale a n))

/-- D4, Theorem 4.3 (exact sampled exponent), unconditionally. Let K ≥ 0, 0 < a ≤ (9π²)^(1/3) and
Xₙ = e^(a n^(2/3)). Then log(1 + max(0, −J_K(Xₙ)))/(a n^(2/3)) is eventually bounded above and

  limsup_{n→∞} log(1 + max(0, −J_K(Xₙ))) / log Xₙ = Θ − 1/2,

with Θ the supremum of the real parts of the nontrivial zeros of ζ. -/
theorem theorem_4_3 {a K : ℝ} (ha : 0 < a) (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ))
    (hK : 0 ≤ K) :
    IsBoundedUnder (· ≤ ·) atTop (negativePartExponent (sampledJ a K) (sampleScale a)) ∧
      limsup (negativePartExponent (sampledJ a K) (sampleScale a)) atTop =
        sSup zeroRealParts - 1 / 2 := by
  refine exact_exponent_of_subpower ha ha3 (sampledJ a K) fun η hη => ?_
  obtain ⟨C, hC⟩ := abs_reconstruction_le_rpow hK hη
  refine ⟨C, ?_⟩
  have hlog : Tendsto (fun n => Real.log (sampleScale a n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_sampleScale ha)
  filter_upwards [hlog.eventually_ge_atTop 1] with n hn
  exact hC _ (lt_trans zero_lt_one (one_lt_sampleScale ha n)) hn

/-- D4, Theorem 4.3, variant for a general reconstruction: for 0 < a ≤ (9π²)^(1/3) and any real
J with J(n) + V*(Xₙ)/√Xₙ = O_η(Xₙ^η) for every η > 0, the same limsup identity holds, with
eventual upper boundedness of the exponent. -/
theorem theorem_4_3_of_subpower {a : ℝ} (ha : 0 < a)
    (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ)) (J : ℕ → ℝ)
    (hJ : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ n in atTop,
      |J n + smoothV (sampleScale a n) / Real.sqrt (sampleScale a n)| ≤
        C * sampleScale a n ^ η) :
    IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J (sampleScale a)) ∧
      limsup (negativePartExponent J (sampleScale a)) atTop = sSup zeroRealParts - 1 / 2 :=
  exact_exponent_of_subpower ha ha3 J hJ

/-! ## D25 · Corollary 4.4 for the sampled values -/

/-- D25, Corollary 4.4 (one-sided sampled criterion), unconditionally: for K ≥ 0 and
0 < a ≤ (9π²)^(1/3), RH holds if and only if for every ε > 0 there is C ≥ 0 with
J_K(Xₙ) ≥ −C Xₙ^ε for all n ≥ 1. -/
theorem corollary_4_4 {a K : ℝ} (ha : 0 < a) (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ))
    (hK : 0 ≤ K) :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ≥ 1, -(C * (sampleScale a n) ^ ε) ≤ sampledJ a K n :=
  rh_iff_sparse_of_exact_exponent (sampledJ a K) a ha (theorem_4_3 ha ha3 hK).1
    (theorem_4_3 ha ha3 hK).2

/-- D25, Corollary 4.4, failure of RH: if RH fails, one fixed ε > 0 gives violations
J_K(Xₙ) < −C Xₙ^ε arbitrarily far out, for every C. -/
theorem corollary_4_4_violations {a K : ℝ} (ha : 0 < a)
    (ha3 : a ≤ (9 * Real.pi ^ 2) ^ (1 / 3 : ℝ)) (hK : 0 ≤ K) (hoff : ¬ RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      sampledJ a K n < -(C * (sampleScale a n) ^ ε) :=
  frequent_violations_of_not_rh (sampledJ a K) a ha (theorem_4_3 ha ha3 hK).1
    (theorem_4_3 ha ha3 hK).2 hoff

end
end Farey
