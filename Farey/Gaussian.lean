import Farey.Mellin
import Farey.Contour
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Gaussian smoothing of the signed Farey sum

We parameterize the vertical line by s = c + it. On writing X = exp u
and y = exp v, Fubini reduces the contour identity to a Gaussian integral
in t and the already evaluated Mellin transform in y.
-/

namespace Farey
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

/-- The Gaussian average V*(X) in Section 3. -/
def smoothV (X : ℝ) : ℝ := ∫ z, signedV (X * Real.exp z) ∂gaussianReal 0 1

/-- A majorant valid for every A ≥ 1, including the small-X estimate. -/
theorem smoothV_majorant {X A : ℝ} (hX : 0 < X) (hA : 1 ≤ A) :
    Integrable (fun z => signedV (X * Real.exp z)) (gaussianReal 0 1) ∧
    |smoothV X| ≤ X ^ A * Real.exp (A ^ 2 / 2) := by
  have hm : Measurable (fun z => signedV (X * Real.exp z)) :=
    measurable_signedV.comp (measurable_const.mul Real.measurable_exp)
  have hi : Integrable (fun z => X ^ A * Real.exp (A * z)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal A).const_mul _
  have h (z : ℝ) : ‖signedV (X * Real.exp z)‖ ≤ X ^ A * Real.exp (A * z) := by
    rw [Real.norm_eq_abs, mul_comm A z, Real.exp_mul, ← Real.mul_rpow hX.le (Real.exp_pos z).le]
    rcases lt_or_ge (X * Real.exp z) 1 with hz | hz
    · rw [signedV_eq_zero hz, abs_zero]
      positivity
    exact (abs_signedV_le (by positivity)).trans (Real.self_le_rpow_of_one_le hz hA)
  refine ⟨hi.mono' hm.aestronglyMeasurable (ae_of_all _ h), ?_⟩
  rw [smoothV, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ h)).trans ?_
  rw [integral_const_mul]
  change X ^ A * mgf id (gaussianReal 0 1) A ≤ _
  simp [mgf_id_gaussianReal]

/-- Gaussian smoothing of the cutoff in the sum over j. -/
def smoothB (v : ℝ) : ℝ := ∫ z, cutoffB (v * Real.exp (-z)) ∂gaussianReal 0 1

private def term (X : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  fareyf j * cutoffB ((j : ℝ) / X * Real.exp (-z))

private lemma term_bound {X : ℝ} (hX : 0 < X) (j : ℕ) (z : ℝ) :
    ‖term X j z‖ ≤ ‖(fareyf j : ℂ) / (j : ℂ) ^ (2 : ℂ)‖ * (X ^ 2 * Real.exp (2 * z)) := by
  by_cases hj : j = 0
  · subst j
    simp [term, fareyf]
  have hj' : 0 < (j : ℝ) := by positivity
  have he : (j : ℝ) / X * Real.exp (-z) = (j : ℝ) / (X * Real.exp z) := by
    simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [term, he, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (cutoffB_nonneg _)]
  by_cases h : X * Real.exp z ≤ (j : ℝ)
  · rw [cutoffB_eq_zero ((one_le_div (show 0 < X * Real.exp z by positivity)).mpr h), mul_zero]
    positivity
  have hh : 1 ≤ ((X * Real.exp z) / (j : ℝ)) ^ 2 :=
    one_le_pow₀ ((one_le_div hj').mpr (le_of_not_ge h))
  refine (mul_le_mul_of_nonneg_left ((cutoffB_le_one _).trans hh) (abs_nonneg _)).trans ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show (j : ℂ) ^ (2 : ℂ) = (j : ℂ) ^ (2 : ℕ) by
    simpa using Complex.cpow_natCast (j : ℂ) 2]
  simp only [norm_pow, Complex.norm_natCast]
  rw [two_mul, Real.exp_add]
  exact le_of_eq (by ring)

/-- The smoothed cutoff series converges absolutely to the Gaussian expectation. -/
theorem smoothV_hasSum {X : ℝ} (hX : 0 < X) :
    HasSum (fun j : ℕ => fareyf j * smoothB ((j : ℝ) / X)) (smoothV X) := by
  let μ := gaussianReal 0 1
  let m := fun z : ℝ => X ^ 2 * Real.exp (2 * z)
  have hm : Integrable m μ := (integrable_exp_mul_gaussianReal 2).const_mul _
  have hi (j : ℕ) : Integrable (term X j) μ := by
    refine (hm.const_mul ‖(fareyf j : ℂ) / (j : ℂ) ^ (2 : ℂ)‖).mono' ?_
      (ae_of_all _ (term_bound hX j))
    apply Measurable.aestronglyMeasurable
    unfold term
    have hb := measurable_cutoffB
    fun_prop
  have hs : Summable (fun j => ∫ z, ‖term X j z‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((summable_norm_fareyf_div_cpow (s := 2) (by norm_num)).mul_right (∫ z, m z ∂μ))
    intro j
    rw [← integral_const_mul]
    exact integral_mono (hi j).norm (hm.const_mul _) (term_bound hX j)
  have ha := hasSum_integral_of_summable_integral_norm hi hs
  have he (z : ℝ) : ∑' j, term X j z = signedV (X * Real.exp z) := by
    rw [← (hasSum_signedV (show 0 < X * Real.exp z by positivity)).tsum_eq]
    refine tsum_congr fun j => ?_
    unfold term
    congr 2
    simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [he, term, integral_const_mul] at ha
  exact ha

/-- Parameterization of the vertical line. -/
def contourPoint (c t : ℝ) : ℂ := c + t * Complex.I

/-- The integrand after ds = i dt. -/
def smoothIntegrand (X c t : ℝ) : ℂ :=
  let s := contourPoint c t
  Complex.exp (s ^ 2 / 2) * (multiplierW s * riemannZeta (s + 1) / (s * riemannZeta s)) *
    (X : ℂ) ^ s

private def kernel (c u t v : ℝ) : ℂ :=
  let s := contourPoint c t
  Complex.exp (s ^ 2 / 2 + s * ((u : ℂ) - v)) * signedV (Real.exp v)

private lemma kernel_integrable {c : ℝ} (hc : 1 < c) (u : ℝ) :
    Integrable (Function.uncurry (kernel c u)) (volume.prod volume) := by
  have hv : Integrable (indicator (Ici (0 : ℝ)) (fun v => Real.exp ((1 - c) * v))) := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (by linarith) _
  have ht := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (Real.exp (c ^ 2 / 2 + c * u))
  refine (ht.mul_prod hv).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry kernel contourPoint
    have hm := measurable_signedV
    fun_prop
  filter_upwards with p
  rcases p with ⟨t,v⟩
  simp only [Function.uncurry, kernel, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs]
  by_cases h : 0 ≤ v
  · rw [indicator_of_mem (mem_Ici.mpr h)]
    refine (mul_le_mul_of_nonneg_left (abs_signedV_le (Real.exp_pos v).le)
      (Real.exp_pos _).le).trans ?_
    simp only [← Real.exp_add, contourPoint, pow_two, Complex.add_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    exact le_of_eq (congrArg Real.exp (by ring))
  · rw [indicator_of_notMem (mt mem_Ici.mp h), signedV_eq_zero (Real.exp_lt_one_iff.mpr
      (lt_of_not_ge h)), abs_zero, mul_zero, mul_zero]

private lemma log_mellin {s : ℂ} (hs : 1 < s.re) :
    (∫ v : ℝ, Complex.exp (-s * v) * signedV (Real.exp v)) =
      multiplierW s * riemannZeta (s + 1) / (s * riemannZeta s) := by
  rw [← integral_signedV_mul_cpow hs, ← Real.range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos v), Complex.real_smul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'), ← Complex.ofReal_log (Real.exp_pos v).le,
    Real.log_exp, Complex.ofReal_exp]
  conv_rhs => rw [← mul_assoc, mul_comm _ (signedV _ : ℂ), mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  ring

private lemma kernel_v {c X : ℝ} (hc : 1 < c) (hX : 0 < X) (t : ℝ) :
    (∫ v : ℝ, kernel c (Real.log X) t v) = smoothIntegrand X c t := by
  have hs : 1 < (contourPoint c t).re := by simpa [contourPoint] using hc
  rw [smoothIntegrand, ← log_mellin hs, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hX.ne'), ← Complex.ofReal_log hX.le,
    ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only [kernel]
  rw [← mul_assoc, mul_right_comm _ (signedV _ : ℂ), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

private lemma kernel_t (c u v : ℝ) :
    (∫ t : ℝ, kernel c u t v) =
      (2 * π : ℂ) * (gaussianPDFReal 0 1 (v - u) • (signedV (Real.exp v) : ℂ)) := by
  let b : ℂ := - (1 / 2)
  let a : ℂ := (c + (u : ℂ) - v) * Complex.I
  let d : ℂ := (c : ℂ) ^ 2 / 2 + c * ((u : ℂ) - v)
  have he (t : ℝ) : kernel c u t v =
      Complex.exp (b * t ^ 2 + a * t + d) * signedV (Real.exp v) := by
    unfold kernel contourPoint
    dsimp only [b,a,d]
    congr 2
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [he]
  rw [integral_mul_const, integral_cexp_quadratic (show b.re < 0 by norm_num [b])]
  have hd : d - a ^ 2 / (4 * b) = -((v : ℂ) - u) ^ 2 / 2 := by
    dsimp [a,b,d]
    rw [mul_pow, Complex.I_sq]
    ring
  have hp : (π / -b : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * π) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    dsimp [b]
    ring_nf
  rw [hd, hp, Complex.real_smul, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  push_cast
  have hπ : (2 * π : ℂ) = (Real.sqrt (2 * π) : ℂ) ^ 2 := by
    norm_cast
    rw [Real.sq_sqrt (by positivity)]
  have hne : (Real.sqrt (2 * π) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hπ]
  field_simp

/-- Absolute convergence of the vertical integral for c > 1. -/
theorem integrable_smoothIntegrand {X c : ℝ} (hX : 0 < X) (hc : 1 < c) :
    Integrable (smoothIntegrand X c) := by
  exact (kernel_integrable hc (Real.log X)).integral_prod_left.congr
    (ae_of_all _ (kernel_v hc hX))

/-- Gaussian Mellin inversion on any line to the right of one. -/
theorem smoothV_eq_contour {X c : ℝ} (hX : 0 < X) (hc : 1 < c) :
    (smoothV X : ℂ) = (2 * π : ℂ)⁻¹ * ∫ t : ℝ, smoothIntegrand X c t := by
  have h : smoothIntegrand X c = fun t => ∫ v : ℝ, kernel c (Real.log X) t v :=
    funext fun t => (kernel_v hc hX t).symm
  rw [h, integral_integral_swap (kernel_integrable hc (Real.log X))]
  simp_rw [kernel_t, integral_const_mul]
  rw [inv_mul_cancel_left₀ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    Real.pi_ne_zero)), smoothV, ← integral_complex_ofReal,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  rw [← integral_add_right_eq_self (fun v => gaussianPDFReal 0 1 (v - Real.log X) •
    (signedV (Real.exp v) : ℂ)) (Real.log X)]
  simp_rw [add_sub_cancel_right, Real.exp_add, Real.exp_log hX, mul_comm _ X]

/-- C2. Gaussian cutoff bound for the omitted square in Section 3. -/
theorem smoothB_majorant {v A : ℝ} (hv : 0 < v) (hA : 0 ≤ A) :
    |smoothB v| ≤ v ^ (-A) * Real.exp (A ^ 2 / 2) := by
  have hi : Integrable (fun z => v ^ (-A) * Real.exp (A * z)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal A).const_mul _
  have h (z : ℝ) : ‖cutoffB (v * Real.exp (-z))‖ ≤ v ^ (-A) * Real.exp (A * z) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (cutoffB_nonneg _)]
    by_cases hz : 1 ≤ v * Real.exp (-z)
    · rw [cutoffB_eq_zero hz]
      positivity
    have hlt := lt_of_not_ge hz
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos z)] at hlt
    have hl := Real.log_lt_log hv hlt
    rw [Real.log_exp] at hl
    rw [Real.rpow_def_of_pos hv, ← Real.exp_add]
    exact (cutoffB_le_one _).trans (Real.one_le_exp_iff.mpr (by nlinarith))
  rw [smoothB, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ h)).trans ?_
  rw [integral_const_mul]
  change v ^ (-A) * mgf id (gaussianReal 0 1) A ≤ _
  simp [mgf_id_gaussianReal]

/-- C2. The linear, quadratic and omitted-square terms for any polynomial value D. -/
theorem zeta_reciprocal_split {s : ℂ} (hs : 1 < s.re) (D : ℂ) :
    riemannZeta (s + 1) / riemannZeta s =
      2 * riemannZeta (s + 1) * D - riemannZeta (s + 1) * riemannZeta s * D ^ 2 +
      riemannZeta (s + 1) * riemannZeta s * ((riemannZeta s)⁻¹ - D) ^ 2 := by
  have h := riemannZeta_ne_zero_of_one_lt_re hs
  field_simp
  ring

/-- C2. Completing the square at the canonical cutoff d = (r + 1)/2 + h. -/
theorem omitted_square_exponent (r h : ℝ) :
    let d := (r + 1) / 2 + h
    r ^ 2 + 2 * d - 2 * d ^ 2 = r ^ 2 / 2 + 1 / 2 - 2 * r * h - 2 * h ^ 2 := by
  dsimp
  ring


/-!
## C4 · Smoothed Perron formula

arXiv:2612.25953v1, Section 3, proof of Theorem 3.1. After the three-term identity for
ζ(s+1)/ζ(s), the linear term and the omitted square are returned from the contour to sums over
the smoothed cutoff b*(v) = 𝔼[b(v e^{−Z})] (`smoothB`). This section proves the identity behind
that step, for one term and for any absolutely convergent Dirichlet series. Here
`perronWeight c t` is e^{s²/2} W(s)/s at s = c + it.

* `norm_perronWeight_le`: |e^{s²/2} W(s)/s| ≤ e^{c²/2} c⁻¹ e^{−t²/2} for c > 0;
* `smoothB_eq_contour`: for v > 0 and c > 0,
  b*(v) = (2π)⁻¹ ∫ e^{s²/2} (W(s)/s) v^{−s} dt on s = c + it;
* `integrable_perronIntegrand`: that vertical integrand is integrable;
* `smoothB_series_eq_contour`: for X > 0, c > 0 and `LSeriesSummable a c`, the series
  ∑_{n ≥ 1} a(n) b*(n/X) converges (`HasSum`) to (2π)⁻¹ ∫ e^{s²/2} (W(s)/s) L(a, s) X^s dt,
  where L(a, s) is Mathlib's `LSeries a s`.

The proof is that of `smoothV_eq_contour` with `b` in place of `V`: by Fubini over (t, w), the
t-integral is Gaussian and the w-integral is the Mellin transform W(s)/s of `b`
(`mellin_cutoffB`) in logarithmic coordinates. The sum over n is interchanged with the
t-integral by `hasSum_integral_of_summable_integral_norm`, using |W(s)| ≤ 1 and |s| ≥ c.

Not proved here: the three-term splitting of V*(X) itself, the omitted-square bound (3.6), the
linear-term bound, and the shift of the quadratic contour to Re s = 1/2 (items C5–C7).
-/

/-- C4. The Gaussian Perron weight e^{s²/2} W(s)/s on the line s = c + it. -/
def perronWeight (c t : ℝ) : ℂ :=
  Complex.exp (contourPoint c t ^ 2 / 2) * (multiplierW (contourPoint c t) / contourPoint c t)

private lemma re_contourPoint (c t : ℝ) : (contourPoint c t).re = c := by
  simp [contourPoint]

/-- C4. Gaussian decay of the Perron weight on a line to the right of zero. -/
theorem norm_perronWeight_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖perronWeight c t‖ ≤ Real.exp (c ^ 2 / 2) / c * Real.exp (-(1 / 2) * t ^ 2) := by
  have hs : c ≤ ‖contourPoint c t‖ := by
    have h := Complex.re_le_norm (contourPoint c t)
    rwa [re_contourPoint] at h
  have hW : ‖multiplierW (contourPoint c t)‖ ≤ 1 :=
    norm_multiplierW_le (by rw [re_contourPoint]; exact hc.le)
  have hq : ‖multiplierW (contourPoint c t)‖ / ‖contourPoint c t‖ ≤ 1 / c :=
    div_le_div₀ zero_le_one hW hc hs
  have he : ‖Complex.exp (contourPoint c t ^ 2 / 2)‖ =
      Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [contourPoint, pow_two, Complex.div_ofNat_re, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im]
    ring
  rw [perronWeight, norm_mul, norm_div, he]
  calc Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2) *
        (‖multiplierW (contourPoint c t)‖ / ‖contourPoint c t‖)
      ≤ Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2) * (1 / c) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = Real.exp (c ^ 2 / 2) / c * Real.exp (-(1 / 2) * t ^ 2) := by ring

private lemma gauss_line (c r : ℝ) :
    (∫ t : ℝ, Complex.exp (contourPoint c t ^ 2 / 2 + contourPoint c t * r)) =
      (2 * π : ℂ) * (gaussianPDFReal 0 1 r : ℂ) := by
  let b : ℂ := - (1 / 2)
  let a : ℂ := (c + (r : ℂ)) * Complex.I
  let d : ℂ := (c : ℂ) ^ 2 / 2 + c * (r : ℂ)
  have he (t : ℝ) : Complex.exp (contourPoint c t ^ 2 / 2 + contourPoint c t * r) =
      Complex.exp (b * t ^ 2 + a * t + d) := by
    unfold contourPoint
    dsimp only [b, a, d]
    congr 1
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic (show b.re < 0 by norm_num [b])]
  have hd : d - a ^ 2 / (4 * b) = -(r : ℂ) ^ 2 / 2 := by
    dsimp [a, b, d]
    rw [mul_pow, Complex.I_sq]
    ring
  have hp : (π / -b : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * π) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    dsimp [b]
    ring_nf
  rw [hd, hp, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  push_cast
  have hπ : (2 * π : ℂ) = (Real.sqrt (2 * π) : ℂ) ^ 2 := by
    norm_cast
    rw [Real.sq_sqrt (by positivity)]
  have hne : (Real.sqrt (2 * π) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hπ]
  field_simp

private lemma gaussianPDFReal_neg (z : ℝ) :
    gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
  simp only [gaussianPDFReal, sub_zero, neg_sq]

private lemma cutoff_log_mellin {s : ℂ} (hs : 0 < s.re) :
    (∫ w : ℝ, Complex.exp (s * w) * (cutoffB (Real.exp w) : ℂ)) = multiplierW s / s := by
  rw [← mellin_cutoffB hs, mellin, ← Real.range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos w), Complex.real_smul, smul_eq_mul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos w).ne'), ← Complex.ofReal_log (Real.exp_pos w).le,
    Real.log_exp, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The kernel of the one-term Perron formula, in logarithmic coordinates w = log y. -/
private def pk (c u t w : ℝ) : ℂ :=
  Complex.exp (contourPoint c t ^ 2 / 2 + contourPoint c t * ((w - u : ℝ) : ℂ)) *
    (cutoffB (Real.exp w) : ℂ)

private lemma pk_integrable {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Integrable (Function.uncurry (pk c u)) (volume.prod volume) := by
  have hw : Integrable (indicator (Iic (0 : ℝ)) (fun w => Real.exp (c * w))) := by
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_exp_mul_Iic hc 0
  have ht := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (Real.exp (c ^ 2 / 2 - c * u))
  refine (ht.mul_prod hw).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry pk contourPoint
    have hm := measurable_cutoffB
    fun_prop
  filter_upwards with p
  rcases p with ⟨t, w⟩
  simp only [Function.uncurry, pk, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs]
  by_cases h : w ≤ 0
  · rw [indicator_of_mem (mem_Iic.mpr h), abs_of_nonneg (cutoffB_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (cutoffB_le_one _) (Real.exp_pos _).le).trans ?_
    simp only [mul_one, ← Real.exp_add, contourPoint, pow_two, Complex.add_re,
      Complex.div_ofNat_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    exact le_of_eq (congrArg Real.exp (by ring))
  · rw [indicator_of_notMem (mt mem_Iic.mp h), cutoffB_eq_zero
      (Real.one_le_exp_iff.mpr (not_le.mp h).le), abs_zero, mul_zero, mul_zero]

private lemma pk_w {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (t : ℝ) :
    (∫ w : ℝ, pk c (Real.log v) t w) = perronWeight c t * (v : ℂ) ^ (-contourPoint c t) := by
  have hs : 0 < (contourPoint c t).re := by rw [re_contourPoint]; exact hc
  rw [perronWeight, ← cutoff_log_mellin hs, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hv.ne'), ← Complex.ofReal_log hv.le, ← integral_const_mul,
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have he : Complex.exp (contourPoint c t ^ 2 / 2 +
      contourPoint c t * ((w - Real.log v : ℝ) : ℂ)) =
      Complex.exp (contourPoint c t ^ 2 / 2) * Complex.exp (contourPoint c t * w) *
        Complex.exp ((Real.log v : ℂ) * -contourPoint c t) := by
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  simp only [pk, he]
  ring

private lemma pk_t (c u w : ℝ) :
    (∫ t : ℝ, pk c u t w) =
      (2 * π : ℂ) * ((gaussianPDFReal 0 1 (w - u) : ℂ) * (cutoffB (Real.exp w) : ℂ)) := by
  simp only [pk]
  rw [integral_mul_const, gauss_line, mul_assoc]

/-- C4. Gaussian Mellin inversion of the smoothed cutoff on any line Re s = c > 0. -/
theorem smoothB_eq_contour {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    (smoothB v : ℂ) =
      (2 * π : ℂ)⁻¹ * ∫ t : ℝ, perronWeight c t * (v : ℂ) ^ (-contourPoint c t) := by
  have h : (fun t : ℝ => perronWeight c t * (v : ℂ) ^ (-contourPoint c t)) =
      fun t => ∫ w : ℝ, pk c (Real.log v) t w :=
    funext fun t => (pk_w hc hv t).symm
  rw [h, integral_integral_swap (pk_integrable hc (Real.log v))]
  simp_rw [pk_t, integral_const_mul]
  rw [inv_mul_cancel_left₀ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    Real.pi_ne_zero)), smoothB, ← integral_complex_ofReal,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_sub_left_eq_self (fun w : ℝ => (gaussianPDFReal 0 1 (w - Real.log v) : ℂ) *
      (cutoffB (Real.exp w) : ℂ)) volume (Real.log v)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Complex.real_smul, sub_sub_cancel_left, gaussianPDFReal_neg, Real.exp_sub,
    Real.exp_log hv, Real.exp_neg, div_eq_mul_inv]

/-- C4. The one-term Perron integrand is integrable on every line Re s = c > 0. -/
theorem integrable_perronIntegrand {v c : ℝ} (hv : 0 < v) (hc : 0 < c) :
    Integrable (fun t : ℝ => perronWeight c t * (v : ℂ) ^ (-contourPoint c t)) :=
  (pk_integrable hc (Real.log v)).integral_prod_left.congr (ae_of_all _ (pk_w hc hv))

private lemma ratio_cpow {y X : ℝ} (hy : 0 < y) (hX : 0 < X) (s : ℂ) :
    (X : ℂ) ^ s / (y : ℂ) ^ s = ((y / X : ℝ) : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hy hX).ne'),
    ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hy.le,
    ← Complex.ofReal_log (div_pos hy hX).le, Real.log_div hy.ne' hX.ne', ← Complex.exp_sub,
    Complex.ofReal_sub]
  congr 1
  ring

/-- The n-th term of the smoothed Perron integrand of a Dirichlet series. -/
private def perronTerm (a : ℕ → ℂ) (X c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  perronWeight c t * LSeries.term a (contourPoint c t) n * (X : ℂ) ^ contourPoint c t

private lemma perronTerm_eq {a : ℕ → ℂ} {X c : ℝ} (hX : 0 < X) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    perronTerm a X c n t =
      a n * (perronWeight c t * (((n : ℝ) / X : ℝ) : ℂ) ^ (-contourPoint c t)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← ratio_cpow hn' hX, Complex.ofReal_natCast, perronTerm, LSeries.term_of_ne_zero hn]
  ring

/-- C4. Smoothed Perron formula: for an absolutely convergent Dirichlet series on Re s = c > 0,
the series `∑ a(n) b*(n/X)` converges to the Gaussian contour integral. -/
theorem smoothB_series_eq_contour {a : ℕ → ℂ} {X c : ℝ} (hX : 0 < X) (hc : 0 < c)
    (ha : LSeriesSummable a c) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * smoothB (n / X))
      ((2 * π : ℂ)⁻¹ * ∫ t : ℝ, perronWeight c t * LSeries a (contourPoint c t) *
        (X : ℂ) ^ contourPoint c t) := by
  have hint (n : ℕ) : Integrable (perronTerm a X c n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : perronTerm a X c 0 = fun _ => (0 : ℂ) := funext fun t => by simp [perronTerm]
      rw [h0]
      exact integrable_zero _ _ _
    · have hv : (0 : ℝ) < (n : ℝ) / X := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hX
      exact ((integrable_perronIntegrand hv hc).const_mul (a n)).congr
        (ae_of_all _ fun t => (perronTerm_eq hX hn t).symm)
  have hbound (n : ℕ) (t : ℝ) : ‖perronTerm a X c n t‖ ≤
      (Real.exp (c ^ 2 / 2) / c * X ^ c * ‖LSeries.term a c n‖) *
        Real.exp (-(1 / 2) * t ^ 2) := by
    have h1 : ‖LSeries.term a (contourPoint c t) n‖ = ‖LSeries.term a c n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, re_contourPoint, Complex.ofReal_re]
    rw [perronTerm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
      re_contourPoint, h1]
    calc ‖perronWeight c t‖ * ‖LSeries.term a c n‖ * X ^ c
        ≤ (Real.exp (c ^ 2 / 2) / c * Real.exp (-(1 / 2) * t ^ 2)) * ‖LSeries.term a c n‖ *
            X ^ c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_perronWeight_le hc t)
            (norm_nonneg _)) (Real.rpow_nonneg hX.le _)
      _ = _ := by ring
  have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hs : Summable (fun n => ‖LSeries.term a c n‖) := summable_norm_iff.mpr ha
  have hsum : Summable (fun n => ∫ t, ‖perronTerm a X c n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _)
      (fun n => ?_) ((hs.mul_left (Real.exp (c ^ 2 / 2) / c * X ^ c)).mul_right
        (∫ t, Real.exp (-(1 / 2) * t ^ 2)))
    calc (∫ t, ‖perronTerm a X c n t‖)
        ≤ ∫ t, (Real.exp (c ^ 2 / 2) / c * X ^ c * ‖LSeries.term a c n‖) *
            Real.exp (-(1 / 2) * t ^ 2) :=
          integral_mono (hint n).norm (hg.const_mul _) (hbound n)
      _ = _ := integral_const_mul _ _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have htsum (t : ℝ) : ∑' n, perronTerm a X c n t =
      perronWeight c t * LSeries a (contourPoint c t) * (X : ℂ) ^ contourPoint c t := by
    simp only [perronTerm]
    rw [tsum_mul_right, tsum_mul_left]
    rfl
  simp_rw [htsum] at hS
  convert hS.mul_left (2 * π : ℂ)⁻¹ using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [perronTerm]
  · have hv : (0 : ℝ) < (n : ℝ) / X := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hX
    rw [ite_eq_right hn, smoothB_eq_contour hv hc]
    simp only [perronTerm_eq hX hn]
    rw [integral_const_mul]
    ring

/-!
## C8 · Linear term

arXiv:2612.25953v1, Section 3, proof of Theorem 3.1, paragraph "The linear term". After the
three-term identity for ζ(s+1)/ζ(s), the linear term is 2∑_{a≤H} μ(a) B_X(a) with
B_X(a) = ∑_{j≥1} b*(aj/X)/j, where b*(v) = 𝔼[b(v e^{−Z})] is `smoothB`. This section proves the
properties of B_X stated in the paper and the Abel-summation bound.

* `cutoffB_anti`, `smoothB_nonneg`, `smoothB_anti`: b is decreasing on ℝ, and b* is nonnegative
  and decreasing on ℝ;
* `summable_linearB`: for X > 0 and a ≥ 1 the series B_X(a) converges, since b*(v) ≤ e^{1/2}/v;
* `linearB_nonneg`, `linearB_anti`: B_X(a) ≥ 0, and B_X(a') ≤ B_X(a) for 1 ≤ a ≤ a' (X > 0);
* `linearB_le`: B_X(a) ≤ L + 2 for X ≥ 1 and a ≥ 1, where L = log X;
* `abs_linear_term_le`: for X ≥ 1, if |M(n)| ≤ K for every n ≤ H, then
  |2∑_{a≤H} μ(a) B_X(a)| ≤ 2(L + 2)K.

`linearB X a` sums over all j : ℕ; its j = 0 term is b*(0)/0 = 0 in Lean, so it is the paper's
sum over j ≥ 1. The bound L + 2 averages the harmonic bound: for Y = Xe^z,
∑_{j≥1} b(j/Y)/j ≤ ∑_{j≤Y} 1/j ≤ 1 + log Y (Mathlib's `harmonic_le_one_add_log`), and
log Y = L + z ≤ L + e^{z−1}, so B_X(1) ≤ 1 + L + 𝔼[e^{Z−1}] = 1 + L + e^{−1/2} ≤ L + 2. Abel
summation gives |∑_{a≤H} μ(a)B(a)| ≤ B(1) max_{n≤H} |M(n)| for every B that is nonnegative and
decreasing on [1, H]; the maximum is the hypothesis K.

Not proved here: that the linear term of the three-term splitting of V*(X) equals
2∑_{a≤H} μ(a) B_X(a) (item C9), and the Vinogradov–Korobov bound for M(t), which the paper cites
from the literature and which enters only in Theorem 3.1 (C3).
-/

/-- C8. The cutoff b is decreasing on ℝ. -/
theorem cutoffB_anti {v w : ℝ} (h : v ≤ w) : cutoffB w ≤ cutoffB v := by
  rcases le_or_gt 1 w with hw | hw
  · rw [cutoffB_eq_zero hw]
    exact cutoffB_nonneg v
  rcases le_or_gt v (1 / 2) with hv | hv
  · rw [cutoffB_eq_one hv]
    exact cutoffB_le_one w
  rw [cutoffB_eq_of_mem hv.le (h.trans hw.le), cutoffB_eq_of_mem (hv.le.trans h) hw.le]
  have : w⁻¹ ≤ v⁻¹ := inv_anti₀ (by linarith) h
  linarith

/-- C8. The smoothed cutoff b* is nonnegative. -/
theorem smoothB_nonneg (v : ℝ) : 0 ≤ smoothB v :=
  integral_nonneg fun _ => cutoffB_nonneg _

private lemma integrable_cutoffGauss (v : ℝ) :
    Integrable (fun z => cutoffB (v * Real.exp (-z))) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    have hb := measurable_cutoffB
    fun_prop
  · show ‖cutoffB (v * Real.exp (-z))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (cutoffB_nonneg _)]
    exact cutoffB_le_one _

/-- C8. The smoothed cutoff b* is decreasing on ℝ. -/
theorem smoothB_anti {v w : ℝ} (h : v ≤ w) : smoothB w ≤ smoothB v :=
  integral_mono (integrable_cutoffGauss w) (integrable_cutoffGauss v)
    fun z => cutoffB_anti (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

/-- C8. B_X(a) = ∑_{j ≥ 1} b*(aj/X)/j; the term j = 0 is b*(0)/0 = 0 in Lean. -/
def linearB (X : ℝ) (a : ℕ) : ℝ := ∑' j : ℕ, smoothB ((a : ℝ) * j / X) / j

/-- C8. The series B_X(a) converges for X > 0 and a ≥ 1, because b*(v) ≤ e^{1/2}/v. -/
theorem summable_linearB {X : ℝ} (hX : 0 < X) {a : ℕ} (ha : 1 ≤ a) :
    Summable (fun j : ℕ => smoothB ((a : ℝ) * j / X) / j) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (smoothB_nonneg _) (Nat.cast_nonneg j))
    (fun j => ?_) ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
      (Real.exp (1 / 2) * X))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hv : 0 < (a : ℝ) * j / X := div_pos (mul_pos (by linarith) hj') hX
  have h1 : smoothB ((a : ℝ) * j / X) ≤ ((a : ℝ) * j / X)⁻¹ * Real.exp (1 / 2) := by
    have h := smoothB_majorant hv zero_le_one
    rw [Real.rpow_neg_one, one_pow] at h
    exact (le_abs_self _).trans h
  have ha0 : (a : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < a).ne'
  have hj0 : (j : ℝ) ≠ 0 := hj'.ne'
  have hX0 : X ≠ 0 := hX.ne'
  calc smoothB ((a : ℝ) * j / X) / j ≤ ((a : ℝ) * j / X)⁻¹ * Real.exp (1 / 2) / j :=
        div_le_div_of_nonneg_right h1 hj'.le
    _ = Real.exp (1 / 2) * X * (1 / (j : ℝ) ^ 2) / a := by
        field_simp <;> ring
    _ ≤ Real.exp (1 / 2) * X * (1 / (j : ℝ) ^ 2) := div_le_self (by positivity) ha'

/-- C8. B_X(a) is nonnegative. -/
theorem linearB_nonneg (X : ℝ) (a : ℕ) : 0 ≤ linearB X a :=
  tsum_nonneg fun j => div_nonneg (smoothB_nonneg _) (Nat.cast_nonneg j)

/-- C8. B_X is decreasing on a ≥ 1 for X > 0. -/
theorem linearB_anti {X : ℝ} (hX : 0 < X) {a a' : ℕ} (ha : 1 ≤ a) (haa : a ≤ a') :
    linearB X a' ≤ linearB X a := by
  unfold linearB
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_linearB hX (ha.trans haa))
    (summable_linearB hX ha)
  refine div_le_div_of_nonneg_right (smoothB_anti ?_) (Nat.cast_nonneg j)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr haa)
    (Nat.cast_nonneg j)) hX.le

/-- The summand of B_X(1) before the Gaussian average, as a function of z. -/
private def lterm (X : ℝ) (j : ℕ) (z : ℝ) : ℝ := cutoffB ((j : ℝ) / X * Real.exp (-z)) / j

private lemma lterm_nonneg (X : ℝ) (j : ℕ) (z : ℝ) : 0 ≤ lterm X j z :=
  div_nonneg (cutoffB_nonneg _) (Nat.cast_nonneg j)

private lemma lterm_le_inv (X : ℝ) (j : ℕ) (z : ℝ) : lterm X j z ≤ (j : ℝ)⁻¹ := by
  rw [lterm, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg j)) (cutoffB_le_one _)

private lemma integrable_lterm (X : ℝ) (j : ℕ) : Integrable (lterm X j) (gaussianReal 0 1) := by
  refine (integrable_const ((j : ℝ)⁻¹)).mono' ?_ (ae_of_all _ fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold lterm
    have hb := measurable_cutoffB
    fun_prop
  · show ‖lterm X j z‖ ≤ (j : ℝ)⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (lterm_nonneg X j z)]
    exact lterm_le_inv X j z

private lemma integral_lterm (X : ℝ) (j : ℕ) :
    ∫ z, lterm X j z ∂gaussianReal 0 1 = smoothB ((j : ℝ) / X) / j := by
  unfold lterm
  rw [integral_div, smoothB]

/-- Harmonic bound before averaging: ∑_{j≥1} b(j/Y)/j ≤ 1 + log Y with Y = Xe^z, and
log Y ≤ log X + e^{z−1}. -/
private lemma tsum_lterm_le {X : ℝ} (hX : 1 ≤ X) (z : ℝ) :
    ∑' j, lterm X j z ≤ (1 + Real.log X) + Real.exp (-1) * Real.exp (1 * z) := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hY0 : 0 < X * Real.exp z := mul_pos hX0 (Real.exp_pos z)
  have hsupp : ∀ j ∉ Finset.Icc 1 ⌊X * Real.exp z⌋₊, lterm X j z = 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [lterm, Nat.cast_zero, div_zero]
    have hjN : ⌊X * Real.exp z⌋₊ + 1 ≤ j := by
      by_contra h
      exact hj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hYj : X * Real.exp z ≤ j := by
      have h1 := Nat.lt_floor_add_one (X * Real.exp z)
      have h2 : ((⌊X * Real.exp z⌋₊ + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hjN
      push_cast at h2
      linarith
    have h1 : 1 ≤ (j : ℝ) / X * Real.exp (-z) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_div, one_le_div hY0]
      exact hYj
    rw [lterm, cutoffB_eq_zero h1, zero_div]
  rw [tsum_eq_sum hsupp]
  have hle : ∑ j ∈ Finset.Icc 1 ⌊X * Real.exp z⌋₊, lterm X j z ≤
      ∑ j ∈ Finset.Icc 1 ⌊X * Real.exp z⌋₊, (j : ℝ)⁻¹ :=
    Finset.sum_le_sum fun j _ => lterm_le_inv X j z
  have hH : ∑ j ∈ Finset.Icc 1 ⌊X * Real.exp z⌋₊, (j : ℝ)⁻¹ ≤
      1 + Real.log ⌊X * Real.exp z⌋₊ := by
    have h := harmonic_le_one_add_log ⌊X * Real.exp z⌋₊
    rw [harmonic_eq_sum_Icc] at h
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
  have hexp : z ≤ Real.exp (-1) * Real.exp (1 * z) := by
    rw [← Real.exp_add]
    have := Real.add_one_le_exp (-1 + 1 * z)
    linarith
  have hlog : Real.log ⌊X * Real.exp z⌋₊ ≤ Real.log X + Real.exp (-1) * Real.exp (1 * z) := by
    rcases Nat.eq_zero_or_pos ⌊X * Real.exp z⌋₊ with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact add_nonneg (Real.log_nonneg hX) (by positivity)
    · have hN1 : (1 : ℝ) ≤ ⌊X * Real.exp z⌋₊ := by exact_mod_cast hpos
      have h := Real.log_le_log (by linarith) (Nat.floor_le hY0.le)
      rw [Real.log_mul hX0.ne' (Real.exp_pos z).ne', Real.log_exp] at h
      linarith
  linarith

private lemma linearB_one_le {X : ℝ} (hX : 1 ≤ X) : linearB X 1 ≤ Real.log X + 2 := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hnorm (j : ℕ) : ∫ z, ‖lterm X j z‖ ∂gaussianReal 0 1 = ∫ z, lterm X j z ∂gaussianReal 0 1 :=
    integral_congr_ae (ae_of_all _ fun z => Real.norm_of_nonneg (lterm_nonneg X j z))
  have hsum : Summable (fun j => ∫ z, ‖lterm X j z‖ ∂gaussianReal 0 1) := by
    refine (summable_linearB hX0 le_rfl).congr fun j => ?_
    rw [hnorm, integral_lterm, Nat.cast_one, one_mul]
  have hS := hasSum_integral_of_summable_integral_norm (integrable_lterm X) hsum
  have hB : linearB X 1 = ∫ z, ∑' j, lterm X j z ∂gaussianReal 0 1 := by
    rw [← hS.tsum_eq, linearB]
    refine tsum_congr fun j => ?_
    rw [integral_lterm, Nat.cast_one, one_mul]
  have hg : Integrable (fun z => (1 + Real.log X) + Real.exp (-1) * Real.exp (1 * z))
      (gaussianReal 0 1) :=
    (integrable_const (1 + Real.log X)).add
      ((integrable_exp_mul_gaussianReal 1).const_mul (Real.exp (-1)))
  have hm : ∫ z, Real.exp (1 * z) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
    change mgf id (gaussianReal 0 1) 1 = _
    simp [mgf_id_gaussianReal]
  have hc : ∫ _z, (1 + Real.log X) ∂gaussianReal 0 1 = 1 + Real.log X := by simp
  rw [hB]
  calc ∫ z, ∑' j, lterm X j z ∂gaussianReal 0 1
      ≤ ∫ z, ((1 + Real.log X) + Real.exp (-1) * Real.exp (1 * z)) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (ae_of_all _ fun z => tsum_nonneg fun j => lterm_nonneg X j z)
          hg (ae_of_all _ (tsum_lterm_le hX))
    _ = 1 + Real.log X + Real.exp (-1 + 1 / 2) := by
        rw [integral_add (integrable_const (1 + Real.log X))
          ((integrable_exp_mul_gaussianReal 1).const_mul (Real.exp (-1))), hc,
          integral_const_mul, hm, ← Real.exp_add]
    _ ≤ Real.log X + 2 := by
        have : Real.exp (-1 + 1 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith

/-- C8. B_X(a) ≤ L + 2 for X ≥ 1 and a ≥ 1, where L = log X. -/
theorem linearB_le {X : ℝ} (hX : 1 ≤ X) {a : ℕ} (ha : 1 ≤ a) :
    linearB X a ≤ Real.log X + 2 :=
  (linearB_anti (lt_of_lt_of_le zero_lt_one hX) le_rfl ha).trans (linearB_one_le hX)

/-- Abel summation, inductive step: the remainder after the boundary term. -/
private lemma abel_step (x B : ℕ → ℝ) {K : ℝ} {H : ℕ}
    (hS : ∀ n ≤ H, |∑ a ∈ Finset.Icc 1 n, x a| ≤ K)
    (hB : ∀ n, 1 ≤ n → n + 1 ≤ H → B (n + 1) ≤ B n) (n : ℕ) (hn : 1 ≤ n) :
    n ≤ H → |∑ a ∈ Finset.Icc 1 n, x a * B a - (∑ a ∈ Finset.Icc 1 n, x a) * B n| ≤
      K * (B 1 - B n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    simp
  | succ n hn ih =>
    intro hnH
    have h1 := ih (by omega)
    have h2 := hS n (by omega)
    have h3 := hB n hn hnH
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have e : ∑ a ∈ Finset.Icc 1 n, x a * B a + x (n + 1) * B (n + 1) -
        (∑ a ∈ Finset.Icc 1 n, x a + x (n + 1)) * B (n + 1) =
        (∑ a ∈ Finset.Icc 1 n, x a * B a - (∑ a ∈ Finset.Icc 1 n, x a) * B n) +
          (∑ a ∈ Finset.Icc 1 n, x a) * (B n - B (n + 1)) := by ring
    rw [e]
    calc _ ≤ |∑ a ∈ Finset.Icc 1 n, x a * B a - (∑ a ∈ Finset.Icc 1 n, x a) * B n| +
          |(∑ a ∈ Finset.Icc 1 n, x a) * (B n - B (n + 1))| := abs_add_le _ _
      _ ≤ K * (B 1 - B n) + K * (B n - B (n + 1)) := by
          refine add_le_add h1 ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h3)]
          exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h3)
      _ = K * (B 1 - B (n + 1)) := by ring

/-- Abel summation: |∑_{a≤H} x(a)B(a)| ≤ K B(1) when every partial sum of x up to H is at most
K in absolute value and B is nonnegative and decreasing on [1, H]. -/
private lemma abel_bound (x B : ℕ → ℝ) {K : ℝ} {H : ℕ}
    (hS : ∀ n ≤ H, |∑ a ∈ Finset.Icc 1 n, x a| ≤ K)
    (hB : ∀ n, 1 ≤ n → n + 1 ≤ H → B (n + 1) ≤ B n) (hBH : 0 ≤ B H) (hB1 : 0 ≤ B 1) :
    |∑ a ∈ Finset.Icc 1 H, x a * B a| ≤ K * B 1 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hS 0 le_rfl)) hB1
  have h1 := abel_step x B hS hB H (by omega) le_rfl
  have h2 := hS H le_rfl
  calc |∑ a ∈ Finset.Icc 1 H, x a * B a|
      = |(∑ a ∈ Finset.Icc 1 H, x a * B a - (∑ a ∈ Finset.Icc 1 H, x a) * B H) +
          (∑ a ∈ Finset.Icc 1 H, x a) * B H| := by rw [sub_add_cancel]
    _ ≤ K * (B 1 - B H) + K * B H := by
        refine (abs_add_le _ _).trans (add_le_add h1 ?_)
        rw [abs_mul, abs_of_nonneg hBH]
        exact mul_le_mul_of_nonneg_right h2 hBH
    _ = K * B 1 := by ring

/-- C8. Abel summation for the linear term: for X ≥ 1, if |M(n)| ≤ K for every n ≤ H, then
|2∑_{a≤H} μ(a) B_X(a)| ≤ 2(L + 2)K with L = log X. -/
theorem abs_linear_term_le {X K : ℝ} (hX : 1 ≤ X) {H : ℕ}
    (hM : ∀ n ≤ H, |(mertens n : ℝ)| ≤ K) :
    |2 * ∑ a ∈ Finset.Icc 1 H, ((ArithmeticFunction.moebius a : ℤ) : ℝ) * linearB X a| ≤
      2 * (Real.log X + 2) * K := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hK : 0 ≤ K := (abs_nonneg _).trans (hM 0 (Nat.zero_le H))
  have hS : ∀ n ≤ H, |∑ a ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius a : ℤ) : ℝ)| ≤ K := by
    intro n hn
    have he : ((mertens n : ℤ) : ℝ) = ∑ a ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius a : ℤ) : ℝ) := by
      rw [mertens, Int.cast_sum]
    rw [← he]
    exact hM n hn
  have h := abel_bound (fun a => ((ArithmeticFunction.moebius a : ℤ) : ℝ)) (linearB X) hS
    (fun n hn _ => linearB_anti hX0 hn (Nat.le_succ n)) (linearB_nonneg X H)
    (linearB_nonneg X 1)
  rw [abs_mul, abs_two]
  calc 2 * |∑ a ∈ Finset.Icc 1 H, ((ArithmeticFunction.moebius a : ℤ) : ℝ) * linearB X a|
      ≤ 2 * (K * linearB X 1) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 2 * (K * (Real.log X + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (linearB_le hX le_rfl) hK)
          (by norm_num)
    _ = 2 * (Real.log X + 2) * K := by ring

/-!
## C9 · Three-term splitting

arXiv:2612.25953v1, Section 3, proof of Theorem 3.1. Inside the contour formula (3.1) for
V*(X), the paper writes ζ(s+1)/ζ(s) = 2ζ(s+1)D − ζ(s+1)ζ(s)D² + ζ(s+1)ζ(s)(1/ζ(s) − D)² with
D = D_H(s) = ∑_{a≤H} μ(a) a^(−s) (`zeta_reciprocal_split`, `mobiusPoly`), and returns the linear
and omitted terms from the contour to sums over the smoothed cutoff b* (`smoothB`) by the
smoothed Perron formula C4. This section proves that splitting.

Notation: `mobiusTail H n` is μ(n)·1_{n>H}, the coefficients of 1/ζ(s) − D_H(s);
`omittedCoeff H` is r_H = (1/j) ⍟ 1 ⍟ E_H ⍟ E_H (Mathlib's Dirichlet convolution `⍟`, with
E_H = `mobiusTail H`), the coefficients of ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))²; `omittedR X H` is
R_H(X) = ∑_{n≥1} r_H(n) b*(n/X); `linearIntegrand X H c t` and `omittedIntegrand X H c t` are
e^(s²/2) W(s)/s · ζ(s+1)D_H(s) X^s and e^(s²/2) W(s)/s · ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))² X^s at
s = c + it.

Proved here:

* `integrable_perronSeries`: for X > 0, c > 0 and an L-series absolutely convergent at c, the
  integrand of the smoothed Perron formula `smoothB_series_eq_contour` is integrable;
* `linearB_eq_contour`: for X > 0, c > 0 and a ≥ 1,
  B_X(a) = (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1) X^s a^(−s) dt (Perron with X/a and coefficients 1/j);
* `integrable_linearIntegrand` and `linear_term_eq_contour`: for X > 0 and c > 0,
  ∑_{a≤H} μ(a) B_X(a) = (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1)D_H(s) X^s dt;
* `lseriesSummable_mobiusTail`, `lseries_mobiusTail`: for Re s > 1, ∑ E_H(n) n^(−s) converges
  absolutely to 1/ζ(s) − D_H(s);
* `lseriesSummable_omittedCoeff`, `lseries_omittedCoeff`: for Re s > 1, ∑ r_H(n) n^(−s)
  converges absolutely to ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))²;
* `hasSum_omittedR`, `omittedR_eq_contour`, `integrable_omittedIntegrand`: for X > 0 and c > 1
  the series R_H(X) converges to (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))² X^s dt;
* `integrable_quadIntegrand`: for X > 0 and c > 1 the quadratic integrand
  e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)² X^s (`quadIntegrand`, Contour.lean) is integrable on the
  line;
* `smoothV_three_term`: for X > 0, c > 1 and every H,
  V*(X) = 2∑_{a≤H} μ(a) B_X(a) − (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)² X^s dt + R_H(X)
  on s = c + it.

The identity is stated in ℂ (V*(X) and B_X(a) are real and cast to ℂ); R_H(X) is defined as a
complex series. The paper takes integers H ≥ 1; here H is any natural number (D_0 = 0).

Not proved here: the bound (3.6) for R_H(X) (item C10), the shift of the quadratic contour to
Re s = 1/2 (C7, C12–C14) and Theorem 3.1 itself (C3).
-/

open scoped LSeries.notation

/-- C9. The coefficients of 1/ζ(s) − D_H(s): μ(n) for n > H and 0 otherwise. -/
def mobiusTail (H n : ℕ) : ℂ := if H < n then (ArithmeticFunction.moebius n : ℂ) else 0

/-- C9. The coefficients r_H = (1/j) ⍟ 1 ⍟ E_H ⍟ E_H of ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))². -/
def omittedCoeff (H : ℕ) : ℕ → ℂ :=
  (((fun j : ℕ => 1 / (j : ℂ)) ⍟ (1 : ℕ → ℂ)) ⍟ mobiusTail H) ⍟ mobiusTail H

/-- C9. The omitted square R_H(X) = ∑_{n ≥ 1} r_H(n) b*(n/X); the term n = 0 vanishes. -/
def omittedR (X : ℝ) (H : ℕ) : ℂ := ∑' n : ℕ, omittedCoeff H n * smoothB (n / X)

/-- C9. The linear integrand e^(s²/2) W(s)/s · ζ(s+1) D_H(s) X^s at s = c + it. -/
def linearIntegrand (X : ℝ) (H : ℕ) (c t : ℝ) : ℂ :=
  perronWeight c t * riemannZeta (contourPoint c t + 1) * mobiusPoly H (contourPoint c t) *
    (X : ℂ) ^ contourPoint c t

/-- C9. The omitted-square integrand e^(s²/2) W(s)/s · ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))² X^s at
s = c + it. -/
def omittedIntegrand (X : ℝ) (H : ℕ) (c t : ℝ) : ℂ :=
  perronWeight c t * (riemannZeta (contourPoint c t + 1) * riemannZeta (contourPoint c t) *
    ((riemannZeta (contourPoint c t))⁻¹ - mobiusPoly H (contourPoint c t)) ^ 2) *
    (X : ℂ) ^ contourPoint c t

/-- C9. The integrand of the smoothed Perron formula is integrable on every line Re s = c > 0. -/
theorem integrable_perronSeries {a : ℕ → ℂ} {X c : ℝ} (hX : 0 < X) (hc : 0 < c)
    (ha : LSeriesSummable a c) :
    Integrable (fun t : ℝ => perronWeight c t * LSeries a (contourPoint c t) *
      (X : ℂ) ^ contourPoint c t) := by
  have hs : Summable (fun n => ‖LSeries.term a c n‖) := summable_norm_iff.mpr ha
  have hp : Continuous (contourPoint c) := by unfold contourPoint; fun_prop
  have hnorm (t : ℝ) (n : ℕ) : ‖LSeries.term a (contourPoint c t) n‖ = ‖LSeries.term a c n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, re_contourPoint, Complex.ofReal_re]
  have hw : AEStronglyMeasurable (perronWeight c) volume := by
    refine (integrable_perronIntegrand one_pos hc).aestronglyMeasurable.congr
      (ae_of_all _ fun t => ?_)
    simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
  have hL : Continuous fun t : ℝ => LSeries a (contourPoint c t) := by
    show Continuous fun t : ℝ => ∑' n, LSeries.term a (contourPoint c t) n
    refine continuous_tsum (fun n => ?_) hs (fun n t => (hnorm t n).le)
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term_zero, continuous_const]
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
      exact continuous_const.mul (hp.neg.const_cpow (Or.inl hn'))
  have hx : Continuous fun t : ℝ => (X : ℂ) ^ contourPoint c t :=
    hp.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
  have hm : AEStronglyMeasurable (fun t : ℝ => perronWeight c t * LSeries a (contourPoint c t) *
      (X : ℂ) ^ contourPoint c t) volume :=
    (hw.mul hL.aestronglyMeasurable).mul hx.aestronglyMeasurable
  refine ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (Real.exp (c ^ 2 / 2) / c * X ^ c * ∑' n, ‖LSeries.term a c n‖)).mono' hm
    (ae_of_all _ fun t => ?_)
  have hLn : ‖LSeries a (contourPoint c t)‖ ≤ ∑' n, ‖LSeries.term a c n‖ := by
    show ‖∑' n, LSeries.term a (contourPoint c t) n‖ ≤ _
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun n => hnorm t n))
    exact hs.congr fun n => (hnorm t n).symm
  have hw0 : 0 ≤ Real.exp (c ^ 2 / 2) / c * Real.exp (-(1 / 2) * t ^ 2) :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hc.le) (Real.exp_pos _).le
  show ‖perronWeight c t * LSeries a (contourPoint c t) * (X : ℂ) ^ contourPoint c t‖ ≤
    Real.exp (c ^ 2 / 2) / c * X ^ c * (∑' n, ‖LSeries.term a c n‖) * Real.exp (-(1 / 2) * t ^ 2)
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX, re_contourPoint]
  calc ‖perronWeight c t‖ * ‖LSeries a (contourPoint c t)‖ * X ^ c
      ≤ (Real.exp (c ^ 2 / 2) / c * Real.exp (-(1 / 2) * t ^ 2)) *
          (∑' n, ‖LSeries.term a c n‖) * X ^ c :=
        mul_le_mul_of_nonneg_right (mul_le_mul (norm_perronWeight_le hc t) hLn (norm_nonneg _)
          hw0) (Real.rpow_nonneg hX.le _)
    _ = Real.exp (c ^ 2 / 2) / c * X ^ c * (∑' n, ‖LSeries.term a c n‖) *
          Real.exp (-(1 / 2) * t ^ 2) := by ring

private lemma term_invNat (s : ℂ) (n : ℕ) :
    LSeries.term (fun j : ℕ => 1 / (j : ℂ)) s n = LSeries.term 1 (s + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [LSeries.term_of_ne_zero hn, Pi.one_apply]
    rw [Complex.cpow_add _ _ hn', Complex.cpow_one]
    ring

private lemma lseriesSummable_invNat {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun j : ℕ => 1 / (j : ℂ)) s := by
  have hs1 : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have h : LSeriesSummable (1 : ℕ → ℂ) (s + 1) := LSeriesSummable_one_iff.mpr hs1
  unfold LSeriesSummable at h ⊢
  exact h.congr fun n => (term_invNat s n).symm

/-- `∑_{j ≥ 1} j⁻¹ j^(−s) = ζ(s+1)` for `Re s > 0`. -/
private lemma lseries_invNat {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun j : ℕ => 1 / (j : ℂ)) s = riemannZeta (s + 1) := by
  have hs1 : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  exact tsum_congr (term_invNat s)

private lemma cpow_div_nat {X : ℝ} (hX : 0 < X) {a : ℕ} (ha : 1 ≤ a) (s : ℂ) :
    ((X / a : ℝ) : ℂ) ^ s = (X : ℂ) ^ s * (a : ℂ) ^ (-s) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := ratio_cpow hX ha' (-s)
  rw [neg_neg] at h
  rw [← h, Complex.cpow_neg (X : ℂ) s, div_inv_eq_mul, Complex.ofReal_natCast]
  ring

private lemma linearPiece_eq {X c : ℝ} (hX : 0 < X) (hc : 0 < c) {a : ℕ} (ha : 1 ≤ a) (t : ℝ) :
    perronWeight c t * LSeries (fun j : ℕ => 1 / (j : ℂ)) (contourPoint c t) *
        ((X / a : ℝ) : ℂ) ^ contourPoint c t =
      perronWeight c t * riemannZeta (contourPoint c t + 1) * (X : ℂ) ^ contourPoint c t *
        (a : ℂ) ^ (-contourPoint c t) := by
  have hs : 0 < (contourPoint c t).re := by rw [re_contourPoint]; exact hc
  rw [lseries_invNat hs, cpow_div_nat hX ha]
  ring

/-- C9. For X > 0, c > 0 and a ≥ 1, B_X(a) is a Gaussian contour integral against ζ(s+1). -/
theorem linearB_eq_contour {X c : ℝ} (hX : 0 < X) (hc : 0 < c) {a : ℕ} (ha : 1 ≤ a) :
    (linearB X a : ℂ) = (2 * π : ℂ)⁻¹ * ∫ t : ℝ, perronWeight c t *
      riemannZeta (contourPoint c t + 1) * (X : ℂ) ^ contourPoint c t *
        (a : ℂ) ^ (-contourPoint c t) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : 0 < ((c : ℂ)).re := by rw [Complex.ofReal_re]; exact hc
  have h := smoothB_series_eq_contour (div_pos hX ha') hc (lseriesSummable_invNat hc')
  have hl : (linearB X a : ℂ) = ∑' n : ℕ, (if n = 0 then (0 : ℂ) else
      1 / (n : ℂ) * smoothB (n / (X / a))) := by
    rw [linearB, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, div_div_eq_mul_div, mul_comm (n : ℝ) (a : ℝ)]
      push_cast
      ring
  refine (hl.trans h.tsum_eq).trans ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t => linearPiece_eq hX hc ha t)

private lemma integrable_linearPiece {X c : ℝ} (hX : 0 < X) (hc : 0 < c) {a : ℕ} (ha : 1 ≤ a) :
    Integrable (fun t : ℝ => perronWeight c t * riemannZeta (contourPoint c t + 1) *
      (X : ℂ) ^ contourPoint c t * (a : ℂ) ^ (-contourPoint c t)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : 0 < ((c : ℂ)).re := by rw [Complex.ofReal_re]; exact hc
  exact (integrable_perronSeries (div_pos hX ha') hc (lseriesSummable_invNat hc')).congr
    (ae_of_all _ fun t => linearPiece_eq hX hc ha t)

private lemma linearIntegrand_eq_sum (X : ℝ) (H : ℕ) (c t : ℝ) :
    linearIntegrand X H c t = ∑ a ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius a : ℂ) *
      (perronWeight c t * riemannZeta (contourPoint c t + 1) * (X : ℂ) ^ contourPoint c t *
        (a : ℂ) ^ (-contourPoint c t)) := by
  rw [linearIntegrand, mobiusPoly, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

private lemma integrable_linearTerms {X c : ℝ} (hX : 0 < X) (hc : 0 < c) (H : ℕ) :
    ∀ a ∈ Finset.Icc 1 H, Integrable (fun t : ℝ => (ArithmeticFunction.moebius a : ℂ) *
      (perronWeight c t * riemannZeta (contourPoint c t + 1) * (X : ℂ) ^ contourPoint c t *
        (a : ℂ) ^ (-contourPoint c t))) :=
  fun _ ha => (integrable_linearPiece hX hc (Finset.mem_Icc.mp ha).1).const_mul _

/-- C9. The linear integrand is integrable on every line Re s = c > 0. -/
theorem integrable_linearIntegrand {X c : ℝ} (hX : 0 < X) (hc : 0 < c) (H : ℕ) :
    Integrable (linearIntegrand X H c) :=
  (integrable_finsetSum _ (integrable_linearTerms hX hc H)).congr
    (ae_of_all _ fun t => (linearIntegrand_eq_sum X H c t).symm)

/-- C9. The linear term as a contour integral:
∑_{a≤H} μ(a) B_X(a) = (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1) D_H(s) X^s dt on s = c + it, c > 0. -/
theorem linear_term_eq_contour {X c : ℝ} (hX : 0 < X) (hc : 0 < c) (H : ℕ) :
    ∑ a ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius a : ℂ) * (linearB X a : ℂ) =
      (2 * π : ℂ)⁻¹ * ∫ t : ℝ, linearIntegrand X H c t := by
  have hi := integrable_linearTerms hX hc H
  have he : (∫ t : ℝ, linearIntegrand X H c t) = ∑ a ∈ Finset.Icc 1 H, ∫ t : ℝ,
      (ArithmeticFunction.moebius a : ℂ) * (perronWeight c t * riemannZeta (contourPoint c t + 1) *
        (X : ℂ) ^ contourPoint c t * (a : ℂ) ^ (-contourPoint c t)) :=
    (integral_congr_ae (ae_of_all _ (linearIntegrand_eq_sum X H c))).trans
      (integral_finsetSum _ hi)
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [linearB_eq_contour hX hc (Finset.mem_Icc.mp ha).1, integral_const_mul]
  ring

private def mobiusHead (H n : ℕ) : ℂ := if n ≤ H then (ArithmeticFunction.moebius n : ℂ) else 0

private lemma norm_moebius_le (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

private lemma norm_mobiusTail_le (H n : ℕ) : ‖mobiusTail H n‖ ≤ 1 := by
  unfold mobiusTail
  split_ifs
  · exact norm_moebius_le n
  · rw [norm_zero]
    exact zero_le_one

private lemma norm_mobiusHead_le (H n : ℕ) : ‖mobiusHead H n‖ ≤ 1 := by
  unfold mobiusHead
  split_ifs
  · exact norm_moebius_le n
  · rw [norm_zero]
    exact zero_le_one

/-- C9. The L-series of E_H converges absolutely for Re s > 1. -/
theorem lseriesSummable_mobiusTail (H : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (mobiusTail H) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_mobiusTail_le H n) hs

private lemma lseries_mobiusHead (H : ℕ) (s : ℂ) : LSeries (mobiusHead H) s = mobiusPoly H s := by
  have hsupp : ∀ n ∉ Finset.Icc 1 H, LSeries.term (mobiusHead H) s n = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | h0
    · exact LSeries.term_zero _ _
    · have hH : ¬ n ≤ H := fun h => hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, h⟩)
      rw [LSeries.term_of_ne_zero h0, mobiusHead, ite_eq_right hH, zero_div]
  unfold LSeries
  rw [tsum_eq_sum hsupp, mobiusPoly]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hn0, mobiusHead, ite_eq_left hn'.2, div_eq_mul_inv,
    Complex.cpow_neg]

/-- `∑_{n ≥ 1} μ(n) n^(−s) = ζ(s)⁻¹` for `Re s > 1`. -/
private lemma lseries_moebius_inv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [inv_eq_one_div, eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)]
  exact (mul_comm _ _).trans h

/-- C9. For Re s > 1, ∑_{n>H} μ(n) n^(−s) = 1/ζ(s) − D_H(s). -/
theorem lseries_mobiusTail (H : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (mobiusTail H) s = (riemannZeta s)⁻¹ - mobiusPoly H s := by
  have he : mobiusTail H =
      (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) - mobiusHead H := by
    funext n
    simp only [Pi.sub_apply, mobiusTail, mobiusHead]
    by_cases h : H < n
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬ n ≤ H), sub_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega : n ≤ H), sub_self]
  rw [he, LSeries_sub (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
    (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_mobiusHead_le H n) hs),
    lseries_moebius_inv hs, lseries_mobiusHead]

/-- C9. The L-series of r_H converges absolutely for Re s > 1. -/
theorem lseriesSummable_omittedCoeff (H : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (omittedCoeff H) s :=
  (((lseriesSummable_invNat (s := s) (by linarith)).convolution (LSeriesSummable_one_iff.mpr hs)).convolution
    (lseriesSummable_mobiusTail H hs)).convolution (lseriesSummable_mobiusTail H hs)

/-- C9. For Re s > 1, ∑ r_H(n) n^(−s) = ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))². -/
theorem lseries_omittedCoeff (H : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (omittedCoeff H) s =
      riemannZeta (s + 1) * riemannZeta s * ((riemannZeta s)⁻¹ - mobiusPoly H s) ^ 2 := by
  have hs0 : 0 < s.re := by linarith
  have h0 : LSeriesSummable (fun j : ℕ => 1 / (j : ℂ)) s := lseriesSummable_invNat hs0
  have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hT := lseriesSummable_mobiusTail H hs
  rw [omittedCoeff, LSeries_convolution' ((h0.convolution h1).convolution hT) hT,
    LSeries_convolution' (h0.convolution h1) hT, LSeries_convolution' h0 h1,
    lseries_invNat hs0, LSeries_one_eq_riemannZeta hs, lseries_mobiusTail H hs]
  ring

/-- C9. The omitted-square integrand is integrable on every line Re s = c > 1. -/
theorem integrable_omittedIntegrand {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (H : ℕ) :
    Integrable (omittedIntegrand X H c) := by
  have hc0 : 0 < c := by linarith
  have hc' : 1 < ((c : ℂ)).re := by rw [Complex.ofReal_re]; exact hc
  refine (integrable_perronSeries hX hc0 (lseriesSummable_omittedCoeff H hc')).congr
    (ae_of_all _ fun t => ?_)
  have hs : 1 < (contourPoint c t).re := by rw [re_contourPoint]; exact hc
  simp only [omittedIntegrand]
  rw [lseries_omittedCoeff H hs]

/-- C9. The omitted square as a contour integral: for X > 0 and c > 1 the series
∑ r_H(n) b*(n/X) converges to (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))² X^s dt. -/
theorem hasSum_omittedR {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (H : ℕ) :
    HasSum (fun n : ℕ => omittedCoeff H n * smoothB (n / X))
      ((2 * π : ℂ)⁻¹ * ∫ t : ℝ, omittedIntegrand X H c t) := by
  have hc0 : 0 < c := by linarith
  have hc' : 1 < ((c : ℂ)).re := by rw [Complex.ofReal_re]; exact hc
  have h := smoothB_series_eq_contour hX hc0 (lseriesSummable_omittedCoeff H hc')
  have hI : (∫ t : ℝ, omittedIntegrand X H c t) = ∫ t : ℝ, perronWeight c t *
      LSeries (omittedCoeff H) (contourPoint c t) * (X : ℂ) ^ contourPoint c t := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hs : 1 < (contourPoint c t).re := by rw [re_contourPoint]; exact hc
    simp only [omittedIntegrand]
    rw [lseries_omittedCoeff H hs]
  have hf : (fun n : ℕ => omittedCoeff H n * (smoothB (n / X) : ℂ)) =
      fun n : ℕ => if n = 0 then (0 : ℂ) else omittedCoeff H n * smoothB (n / X) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [omittedCoeff]
    · rw [ite_eq_right hn]
  rw [hf, hI]
  exact h

/-- C9. R_H(X) = (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))² X^s dt for X > 0,
c > 1. -/
theorem omittedR_eq_contour {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (H : ℕ) :
    omittedR X H = (2 * π : ℂ)⁻¹ * ∫ t : ℝ, omittedIntegrand X H c t :=
  (hasSum_omittedR hX hc H).tsum_eq

private lemma smoothIntegrand_split {X c : ℝ} (hc : 1 < c) (H : ℕ) (t : ℝ) :
    smoothIntegrand X c t = 2 * linearIntegrand X H c t - quadIntegrand X H (contourPoint c t) +
      omittedIntegrand X H c t := by
  have hs : 1 < (contourPoint c t).re := by rw [re_contourPoint]; exact hc
  simp only [smoothIntegrand, linearIntegrand, omittedIntegrand, perronWeight, quadIntegrand,
    quadWeight]
  rw [mul_div_mul_comm (multiplierW _) (riemannZeta _),
    zeta_reciprocal_split hs (mobiusPoly H (contourPoint c t))]
  ring

/-- C9. The quadratic integrand is integrable on every line Re s = c > 1. -/
theorem integrable_quadIntegrand {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (H : ℕ) :
    Integrable (fun t : ℝ => quadIntegrand X H (contourPoint c t)) := by
  have hc0 : 0 < c := by linarith
  refine ((((integrable_linearIntegrand hX hc0 H).const_mul 2).add
    (integrable_omittedIntegrand hX hc H)).sub (integrable_smoothIntegrand hX hc)).congr
    (ae_of_all _ fun t => ?_)
  show 2 * linearIntegrand X H c t + omittedIntegrand X H c t - smoothIntegrand X c t = _
  rw [smoothIntegrand_split hc H t]
  ring

/-- C9. The three-term splitting of V*(X): for X > 0, c > 1 and every H,
V*(X) = 2∑_{a≤H} μ(a) B_X(a) − (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)² X^s dt + R_H(X)
on s = c + it. -/
theorem smoothV_three_term {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (H : ℕ) :
    (smoothV X : ℂ) =
      2 * ∑ a ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius a : ℂ) * (linearB X a : ℂ) -
        (2 * π : ℂ)⁻¹ * (∫ t : ℝ, quadIntegrand X H (contourPoint c t)) + omittedR X H := by
  have hc0 : 0 < c := by linarith
  have hL := integrable_linearIntegrand hX hc0 H
  have hR := integrable_omittedIntegrand hX hc H
  have hQ := integrable_quadIntegrand hX hc H
  have hsplit : (∫ t : ℝ, smoothIntegrand X c t) =
      2 * (∫ t : ℝ, linearIntegrand X H c t) - (∫ t : ℝ, quadIntegrand X H (contourPoint c t)) +
        ∫ t : ℝ, omittedIntegrand X H c t := by
    calc (∫ t : ℝ, smoothIntegrand X c t)
        = ∫ t : ℝ, (2 * linearIntegrand X H c t - quadIntegrand X H (contourPoint c t) +
            omittedIntegrand X H c t) :=
          integral_congr_ae (ae_of_all _ (smoothIntegrand_split hc H))
      _ = (∫ t : ℝ, (2 * linearIntegrand X H c t - quadIntegrand X H (contourPoint c t))) +
            ∫ t : ℝ, omittedIntegrand X H c t :=
          integral_add ((hL.const_mul 2).sub hQ) hR
      _ = _ := by rw [integral_sub (hL.const_mul 2) hQ, integral_const_mul]
  rw [smoothV_eq_contour hX hc, hsplit, linear_term_eq_contour hX hc0 H,
    omittedR_eq_contour hX hc H]
  ring


/-!
## C10 · Omitted-square bound

arXiv:2612.25953v1, Section 3, proof of Theorem 3.1, equation (3.6). For A > 1 and integers
H ≥ 1 the omitted square R_H(X) = ∑ r_H(n) b*(n/X) of C9 satisfies

  |R_H(X)| ≤ ζ(A)ζ(A+1) e^(A²/2) X^A H^(2(1−A)) / (A−1)².

The proof is the paper's: b*(v) ≤ e^(A²/2) v^(−A) (`smoothB_majorant`), the coefficients
r_H = (1/j) ⍟ 1 ⍟ E_H ⍟ E_H are bounded by the convolution of the absolute values, so
∑ |r_H(n)| n^(−A) ≤ ζ(A+1) ζ(A) (∑_{a>H} a^(−A))², and ∑_{a>H} a^(−A) ≤ H^(1−A)/(A−1) by
comparison with ∫_H^∞ x^(−A) dx.

Proved here:

* `tsum_norm_term_convolution_le`: for absolutely convergent L-series at any s,
  ∑ |(f ⍟ g)(n) n^(−s)| ≤ (∑ |f(n) n^(−s)|)(∑ |g(n) n^(−s)|);
* `tsum_norm_term_mobiusTail_le`: for A > 1 and H ≥ 1, ∑_n |E_H(n)| n^(−A) ≤ H^(1−A)/(A−1);
* `riemannZeta_ofReal_eq_norm`: for real A > 1, ζ(A) = ‖ζ(A)‖, i.e. ζ(A) is the positive real
  ∑ n^(−A), so the factors ‖ζ(A)‖ and ‖ζ(A+1)‖ below are the paper's ζ(A) and ζ(A+1);
* `tsum_norm_term_omittedCoeff_le`: for A > 1 and H ≥ 1,
  ∑_n |r_H(n)| n^(−A) ≤ ζ(A+1) ζ(A) (H^(1−A)/(A−1))²;
* `norm_omittedR_le`: equation (3.6), for X > 0, A > 1 and H ≥ 1,
  ‖R_H(X)‖ ≤ ζ(A) ζ(A+1) e^(A²/2) X^A H^(2(1−A)) / (A−1)².

R_H(X) is the complex series `omittedR` of C9; the bound is for its complex absolute value.
The hypothesis H ≥ 1 is needed (for H = 0 the right side vanishes).

Not proved here: the choice of A, H in the proof of Theorem 3.1 and the resulting
normalized error, the contour shift of the quadratic term (C7, C12–C14) and Theorem 3.1 itself
(C2, C3).
-/

private lemma hasSum_conv_norms {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun n : ℕ => ∑ p ∈ n.divisorsAntidiagonal, a p.1 * b p.2)
      ((∑' n, a n) * ∑' n, b n) := by
  have hterm (u : ℕ → ℝ) (hu : u 0 = 0) (n : ℕ) :
      LSeries.term (fun n => (u n : ℂ)) 0 n = u n := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, hu, Complex.ofReal_zero]
    · rw [LSeries.term_of_ne_zero hn, Complex.cpow_zero, div_one]
  have hsum (u : ℕ → ℝ) (hu : u 0 = 0) (hs : Summable u) :
      LSeriesHasSum (fun n => (u n : ℂ)) 0 ((∑' n, u n : ℝ) : ℂ) := by
    unfold LSeriesHasSum
    rw [show LSeries.term (fun n => (u n : ℂ)) 0 = fun n => (u n : ℂ) from funext (hterm u hu)]
    exact Complex.hasSum_ofReal.mpr hs.hasSum
  have h := (hsum a ha0 ha).convolution (hsum b hb0 hb)
  unfold LSeriesHasSum at h
  have h' : HasSum (fun n : ℕ => ((∑ p ∈ n.divisorsAntidiagonal, a p.1 * b p.2 : ℝ) : ℂ))
      (((∑' n, a n : ℝ) : ℂ) * ((∑' n, b n : ℝ) : ℂ)) := by
    convert h using 1
    funext n
    rw [LSeries.term_convolution, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hterm a ha0, hterm b hb0, Complex.ofReal_mul]
  have h'' : HasSum (fun n : ℕ => ((∑ p ∈ n.divisorsAntidiagonal, a p.1 * b p.2 : ℝ) : ℂ))
      (((∑' n, a n) * ∑' n, b n : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    exact h'
  exact Complex.hasSum_ofReal.mp h''

/-- C10. The weighted ℓ¹ norm of a Dirichlet convolution is at most the product of the norms:
∑ ‖(f ⍟ g)(n) n^(−s)‖ ≤ (∑ ‖f(n) n^(−s)‖)(∑ ‖g(n) n^(−s)‖). -/
theorem tsum_norm_term_convolution_le {f g : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s)
    (hg : LSeriesSummable g s) :
    ∑' n, ‖LSeries.term (f ⍟ g) s n‖ ≤
      (∑' n, ‖LSeries.term f s n‖) * ∑' n, ‖LSeries.term g s n‖ := by
  have hc := hasSum_conv_norms (a := fun n => ‖LSeries.term f s n‖)
    (b := fun n => ‖LSeries.term g s n‖) (by simp) (by simp)
    (summable_norm_iff.mpr hf) (summable_norm_iff.mpr hg)
  refine (Summable.tsum_le_tsum (fun n => ?_) (summable_norm_iff.mpr (hf.convolution hg))
    hc.summable).trans (le_of_eq hc.tsum_eq)
  show ‖LSeries.term (f ⍟ g) s n‖ ≤
    ∑ p ∈ n.divisorsAntidiagonal, ‖LSeries.term f s p.1‖ * ‖LSeries.term g s p.2‖
  rw [LSeries.term_convolution]
  exact norm_sum_le_of_le _ fun p _ => (norm_mul _ _).le

/-- The majorant 1_{n>H} n^(−A) of the terms of E_H at a real point. -/
private def tailTerm (H : ℕ) (A : ℝ) (n : ℕ) : ℝ := if H < n then ((n : ℝ) ^ A)⁻¹ else 0

private lemma tailTerm_nonneg (H : ℕ) (A : ℝ) (n : ℕ) : 0 ≤ tailTerm H A n := by
  unfold tailTerm
  split_ifs
  · positivity
  · exact le_rfl

private lemma norm_term_mobiusTail_le (H : ℕ) (A : ℝ) (n : ℕ) :
    ‖LSeries.term (mobiusTail H) A n‖ ≤ tailTerm H A n := by
  rw [LSeries.norm_term_eq, Complex.ofReal_re]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tailTerm]
  rw [ite_eq_right hn, tailTerm]
  by_cases h : H < n
  · rw [ite_eq_left h, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (norm_mobiusTail_le H n) (by positivity)
  · rw [ite_eq_right h]
    simp [mobiusTail, h]

private lemma sum_tailTerm (H : ℕ) (A : ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range (H + 1 + K), tailTerm H A n =
      ∑ j ∈ Finset.range K, ((H : ℝ) + ((j + 1 : ℕ) : ℝ)) ^ (-A) := by
  have h0 : ∑ n ∈ Finset.range (H + 1), tailTerm H A n = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' : ¬ H < n := by
      have := Finset.mem_range.mp hn
      omega
    rw [tailTerm, ite_eq_right hn']
  rw [Finset.sum_range_add, h0, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt : H < H + 1 + j := by omega
  have hc : ((H + 1 + j : ℕ) : ℝ) = (H : ℝ) + ((j + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [tailTerm, ite_eq_left hlt, hc,
    Real.rpow_neg (x := (H : ℝ) + ((j + 1 : ℕ) : ℝ)) (by positivity)]

private lemma sum_shift_le {A : ℝ} (hA : 1 < A) {H : ℕ} (hH : 1 ≤ H) (K : ℕ) :
    ∑ j ∈ Finset.range K, ((H : ℝ) + ((j + 1 : ℕ) : ℝ)) ^ (-A) ≤
      (H : ℝ) ^ (1 - A) / (A - 1) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-A)) (Set.Icc (H : ℝ) (H + K)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono
      fun x hx => Set.mem_Ioi.mpr (lt_of_lt_of_le hH0 hx.1)
  refine hanti.sum_le_integral.trans ?_
  rw [integral_rpow (Or.inr ⟨(show -A < -1 by linarith).ne,
    Set.notMem_uIcc_of_lt hH0 (show (0 : ℝ) < H + K by positivity)⟩),
    show -A + 1 = 1 - A by ring]
  have hp : 0 ≤ ((H : ℝ) + K) ^ (1 - A) := Real.rpow_nonneg (by positivity) _
  calc (((H : ℝ) + K) ^ (1 - A) - (H : ℝ) ^ (1 - A)) / (1 - A)
      = ((H : ℝ) ^ (1 - A) - ((H : ℝ) + K) ^ (1 - A)) / (A - 1) :=
        (div_eq_div_iff (sub_neg.mpr hA).ne (sub_pos.mpr hA).ne').mpr (by ring)
    _ ≤ (H : ℝ) ^ (1 - A) / (A - 1) :=
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hA).le

/-- C10. For A > 1 and H ≥ 1, ∑_{n ≥ 1} |E_H(n)| n^(−A) ≤ ∑_{n>H} n^(−A) ≤ H^(1−A)/(A−1). -/
theorem tsum_norm_term_mobiusTail_le {A : ℝ} (hA : 1 < A) {H : ℕ} (hH : 1 ≤ H) :
    ∑' n, ‖LSeries.term (mobiusTail H) A n‖ ≤ (H : ℝ) ^ (1 - A) / (A - 1) := by
  refine Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) fun K => ?_
  calc ∑ n ∈ Finset.range K, ‖LSeries.term (mobiusTail H) A n‖
      ≤ ∑ n ∈ Finset.range K, tailTerm H A n :=
        Finset.sum_le_sum fun n _ => norm_term_mobiusTail_le H A n
    _ ≤ ∑ n ∈ Finset.range (H + 1 + K), tailTerm H A n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
          fun n _ _ => tailTerm_nonneg H A n
    _ = ∑ j ∈ Finset.range K, ((H : ℝ) + ((j + 1 : ℕ) : ℝ)) ^ (-A) := sum_tailTerm H A K
    _ ≤ (H : ℝ) ^ (1 - A) / (A - 1) := sum_shift_le hA hH K

private lemma term_one_ofReal (B : ℝ) (n : ℕ) :
    LSeries.term 1 (B : ℂ) n = ((‖LSeries.term 1 (B : ℂ) n‖ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h : LSeries.term 1 (B : ℂ) n = ((1 / (n : ℝ) ^ B : ℝ) : ℂ) := by
      rw [LSeries.term_of_ne_zero hn, Pi.one_apply, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [h, Complex.norm_real,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ B by positivity)]

/-- `∑_{n ≥ 1} n^(−B) = ‖ζ(B)‖` for real `B > 1`. -/
private lemma tsum_norm_term_one {B : ℝ} (hB : 1 < B) :
    ∑' n, ‖LSeries.term 1 (B : ℂ) n‖ = ‖riemannZeta B‖ := by
  have hB' : 1 < (B : ℂ).re := by rwa [Complex.ofReal_re]
  rw [← LSeries_one_eq_riemannZeta hB', LSeries, tsum_congr (term_one_ofReal B),
    ← Complex.ofReal_tsum, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun n => norm_nonneg (LSeries.term 1 (B : ℂ) n))]

/-- C10. For real A > 1, ζ(A) is the positive real number ∑ n^(−A): ζ(A) = ‖ζ(A)‖. -/
theorem riemannZeta_ofReal_eq_norm {A : ℝ} (hA : 1 < A) :
    riemannZeta A = (‖riemannZeta A‖ : ℂ) := by
  have hA' : 1 < (A : ℂ).re := by rwa [Complex.ofReal_re]
  rw [← tsum_norm_term_one hA, ← LSeries_one_eq_riemannZeta hA', LSeries,
    tsum_congr (term_one_ofReal A), Complex.ofReal_tsum]

/-- C10. For A > 1 and H ≥ 1, ∑ |r_H(n)| n^(−A) ≤ ζ(A+1) ζ(A) (H^(1−A)/(A−1))². -/
theorem tsum_norm_term_omittedCoeff_le {A : ℝ} (hA : 1 < A) {H : ℕ} (hH : 1 ≤ H) :
    ∑' n, ‖LSeries.term (omittedCoeff H) A n‖ ≤
      ‖riemannZeta ((A : ℂ) + 1)‖ * ‖riemannZeta A‖ * ((H : ℝ) ^ (1 - A) / (A - 1)) ^ 2 := by
  have hA' : 1 < (A : ℂ).re := by rwa [Complex.ofReal_re]
  have h0 : LSeriesSummable (fun j : ℕ => 1 / (j : ℂ)) A :=
    lseriesSummable_invNat (by rw [Complex.ofReal_re]; linarith)
  have h1 : LSeriesSummable (1 : ℕ → ℂ) A := LSeriesSummable_one_iff.mpr hA'
  have hT := lseriesSummable_mobiusTail H hA'
  have hnn (f : ℕ → ℂ) : 0 ≤ ∑' n, ‖LSeries.term f A n‖ := tsum_nonneg fun n => norm_nonneg _
  have hE := tsum_norm_term_mobiusTail_le hA hH
  have hN0 : ∑' n, ‖LSeries.term (fun j : ℕ => 1 / (j : ℂ)) A n‖ =
      ‖riemannZeta ((A : ℂ) + 1)‖ := by
    have h := tsum_norm_term_one (B := A + 1) (by linarith)
    rw [Complex.ofReal_add, Complex.ofReal_one] at h
    rw [← h]
    exact tsum_congr fun n => by simp only [term_invNat]
  unfold omittedCoeff
  calc _ ≤ (∑' n, ‖LSeries.term (((fun j : ℕ => 1 / (j : ℂ)) ⍟ (1 : ℕ → ℂ)) ⍟ mobiusTail H)
          A n‖) * ∑' n, ‖LSeries.term (mobiusTail H) A n‖ :=
        tsum_norm_term_convolution_le ((h0.convolution h1).convolution hT) hT
    _ ≤ ((∑' n, ‖LSeries.term ((fun j : ℕ => 1 / (j : ℂ)) ⍟ (1 : ℕ → ℂ)) A n‖) *
          ∑' n, ‖LSeries.term (mobiusTail H) A n‖) * ∑' n, ‖LSeries.term (mobiusTail H) A n‖ :=
        mul_le_mul_of_nonneg_right (tsum_norm_term_convolution_le (h0.convolution h1) hT)
          (hnn (mobiusTail H))
    _ ≤ (((∑' n, ‖LSeries.term (fun j : ℕ => 1 / (j : ℂ)) A n‖) *
          ∑' n, ‖LSeries.term (1 : ℕ → ℂ) A n‖) * ∑' n, ‖LSeries.term (mobiusTail H) A n‖) *
          ∑' n, ‖LSeries.term (mobiusTail H) A n‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (tsum_norm_term_convolution_le h0 h1) (hnn (mobiusTail H))) (hnn (mobiusTail H))
    _ = ‖riemannZeta ((A : ℂ) + 1)‖ * ‖riemannZeta A‖ *
          (∑' n, ‖LSeries.term (mobiusTail H) A n‖) ^ 2 := by
        rw [hN0, tsum_norm_term_one hA]
        ring
    _ ≤ ‖riemannZeta ((A : ℂ) + 1)‖ * ‖riemannZeta A‖ * ((H : ℝ) ^ (1 - A) / (A - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hnn (mobiusTail H)) hE 2) (by positivity)

/-- C10. Equation (3.6): for X > 0, A > 1 and H ≥ 1,
|R_H(X)| ≤ ζ(A)ζ(A+1) e^(A²/2) X^A H^(2(1−A))/(A−1)². -/
theorem norm_omittedR_le {X A : ℝ} (hX : 0 < X) (hA : 1 < A) {H : ℕ} (hH : 1 ≤ H) :
    ‖omittedR X H‖ ≤ ‖riemannZeta A‖ * ‖riemannZeta ((A : ℂ) + 1)‖ * Real.exp (A ^ 2 / 2) *
      X ^ A * (H : ℝ) ^ (2 * (1 - A)) / (A - 1) ^ 2 := by
  have hA' : 1 < (A : ℂ).re := by rwa [Complex.ofReal_re]
  have hs : Summable (fun n => ‖LSeries.term (omittedCoeff H) A n‖) :=
    summable_norm_iff.mpr (lseriesSummable_omittedCoeff H hA')
  have hb (n : ℕ) : ‖omittedCoeff H n * (smoothB ((n : ℝ) / X) : ℂ)‖ ≤
      ‖LSeries.term (omittedCoeff H) A n‖ * (X ^ A * Real.exp (A ^ 2 / 2)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : omittedCoeff H 0 = 0 := LSeries.convolution_map_zero _ _
      simp [h0]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, LSeries.norm_term_eq, ite_eq_right hn,
      Complex.ofReal_re]
    have hm := smoothB_majorant (div_pos hn' hX) (show (0 : ℝ) ≤ A by linarith)
    have he : ((n : ℝ) / X) ^ (-A) = X ^ A / (n : ℝ) ^ A := by
      rw [Real.div_rpow hn'.le hX.le, Real.rpow_neg hn'.le, Real.rpow_neg hX.le, inv_div_inv]
    rw [he] at hm
    calc ‖omittedCoeff H n‖ * |smoothB ((n : ℝ) / X)|
        ≤ ‖omittedCoeff H n‖ * (X ^ A / (n : ℝ) ^ A * Real.exp (A ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      _ = ‖omittedCoeff H n‖ / (n : ℝ) ^ A * (X ^ A * Real.exp (A ^ 2 / 2)) := by ring
  have hsum : Summable (fun n => ‖omittedCoeff H n * (smoothB ((n : ℝ) / X) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb (hs.mul_right _)
  unfold omittedR
  calc _ ≤ ∑' n, ‖omittedCoeff H n * (smoothB ((n : ℝ) / X) : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, ‖LSeries.term (omittedCoeff H) A n‖ * (X ^ A * Real.exp (A ^ 2 / 2)) :=
        Summable.tsum_le_tsum hb hsum (hs.mul_right _)
    _ = (∑' n, ‖LSeries.term (omittedCoeff H) A n‖) * (X ^ A * Real.exp (A ^ 2 / 2)) :=
        tsum_mul_right
    _ ≤ (‖riemannZeta ((A : ℂ) + 1)‖ * ‖riemannZeta A‖ * ((H : ℝ) ^ (1 - A) / (A - 1)) ^ 2) *
          (X ^ A * Real.exp (A ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (tsum_norm_term_omittedCoeff_le hA hH) (by positivity)
    _ = ‖riemannZeta A‖ * ‖riemannZeta ((A : ℂ) + 1)‖ * Real.exp (A ^ 2 / 2) * X ^ A *
          (H : ℝ) ^ (2 * (1 - A)) / (A - 1) ^ 2 := by
        rw [div_pow, mul_comm (2 : ℝ) (1 - A), Real.rpow_mul (Nat.cast_nonneg H), Real.rpow_two]
        ring


/-!
## C5 · Omitted square and linear term

arXiv:2612.25953v1, Section 3, proof of Theorem 3.1: the paragraphs "The omitted square" and
"The linear term". This section combines the three-term splitting of C9 (`smoothV_three_term`),
the Abel bound of C8 (`abs_linear_term_le`, which rests on `linearB_nonneg`, `linearB_anti` and
`linearB_le`) and the omitted-square bound (3.6) of C10 (`norm_omittedR_le`).

Proved here, for c > 1 and the quadratic contour integral
Q = (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)² X^s dt on s = c + it:

* `smoothV_add_quad_eq`: for X > 0 and every H, V*(X) + Q = 2∑_{a≤H} μ(a) B_X(a) + R_H(X) in ℂ,
  with the linear term written as a real number;
* `norm_smoothV_add_quad_le`: for X ≥ 1, A > 1, integers H ≥ 1 and K with |M(n)| ≤ K for all
  n ≤ H,
    |V*(X) + Q| ≤ 2(log X + 2) K + ζ(A)ζ(A+1) e^(A²/2) X^A H^(2(1−A)) / (A−1)²;
* `norm_smoothV_add_quad_le_max`: the same bound with K = max_{0≤n≤H} |M(n)|.

As in C10, ζ(A) and ζ(A+1) appear as the norms ‖ζ(A)‖ and ‖ζ(A+1)‖, which
`riemannZeta_ofReal_eq_norm` identifies with the positive real values. The maximum includes
n = 0, where M(0) = 0, so it equals the paper's max_{t≤H} |M(t)|.

Not proved here: any estimate for M(t) (the paper uses the Vinogradov–Korobov bound, which is
not formalized), the choice A = 2d_K, H = H_K of Theorem 3.1 with the resulting normalized
error and Theorem 3.1 itself (C2, C3). The contour shift of Q to Re s = 1/2 is the next
section (C7).
-/

/-- C5. V*(X) plus the quadratic contour term is the linear term plus the omitted square. -/
theorem smoothV_add_quad_eq {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (H : ℕ) :
    (smoothV X : ℂ) + (2 * π : ℂ)⁻¹ * (∫ t : ℝ, quadIntegrand X H (contourPoint c t)) =
      ((2 * ∑ a ∈ Finset.Icc 1 H, ((ArithmeticFunction.moebius a : ℤ) : ℝ) * linearB X a : ℝ) :
          ℂ) + omittedR X H := by
  have hlin : ((2 * ∑ a ∈ Finset.Icc 1 H,
      ((ArithmeticFunction.moebius a : ℤ) : ℝ) * linearB X a : ℝ) : ℂ) =
      2 * ∑ a ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius a : ℂ) * (linearB X a : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
  rw [hlin, smoothV_three_term hX hc H]
  ring

/-- C5. The truncation error before the contour shift: for X ≥ 1, c > 1, A > 1, H ≥ 1 and
|M(n)| ≤ K for n ≤ H, |V*(X) + Q| ≤ 2(log X + 2)K + ζ(A)ζ(A+1)e^(A²/2)X^A H^(2(1−A))/(A−1)². -/
theorem norm_smoothV_add_quad_le {X c A K : ℝ} (hX : 1 ≤ X) (hc : 1 < c) (hA : 1 < A)
    {H : ℕ} (hH : 1 ≤ H) (hM : ∀ n ≤ H, |(mertens n : ℝ)| ≤ K) :
    ‖(smoothV X : ℂ) + (2 * π : ℂ)⁻¹ * (∫ t : ℝ, quadIntegrand X H (contourPoint c t))‖ ≤
      2 * (Real.log X + 2) * K +
        ‖riemannZeta A‖ * ‖riemannZeta ((A : ℂ) + 1)‖ * Real.exp (A ^ 2 / 2) *
          X ^ A * (H : ℝ) ^ (2 * (1 - A)) / (A - 1) ^ 2 := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  rw [smoothV_add_quad_eq hX0 hc H]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_omittedR_le hX0 hA hH))
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_linear_term_le hX hM

/-- C5. The bound of `norm_smoothV_add_quad_le` with K = max_{0≤n≤H} |M(n)|. -/
theorem norm_smoothV_add_quad_le_max {X c A : ℝ} (hX : 1 ≤ X) (hc : 1 < c) (hA : 1 < A)
    {H : ℕ} (hH : 1 ≤ H) :
    ‖(smoothV X : ℂ) + (2 * π : ℂ)⁻¹ * (∫ t : ℝ, quadIntegrand X H (contourPoint c t))‖ ≤
      2 * (Real.log X + 2) *
          (Finset.range (H + 1)).sup' Finset.nonempty_range_add_one
            (fun n => |(mertens n : ℝ)|) +
        ‖riemannZeta A‖ * ‖riemannZeta ((A : ℂ) + 1)‖ * Real.exp (A ^ 2 / 2) *
          X ^ A * (H : ℝ) ^ (2 * (1 - A)) / (A - 1) ^ 2 :=
  norm_smoothV_add_quad_le hX hc hA hH fun n hn =>
    Finset.le_sup' (fun n => |(mertens n : ℝ)|) (Finset.mem_range.mpr (by omega))


/-!
## C7 · Contour shift of the quadratic term

arXiv:2612.25953v1, Section 3, definitions (3.2) of I_{X;H,T} and (3.3) of J_{H,T}(X) and the
paragraph "The quadratic term" in the proof of Theorem 3.1: the quadratic contour integral
Q = (2π)⁻¹ ∫ q(c + it) dt, with q(s) = e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)² X^s (`quadIntegrand`)
and c > 1, is moved to Re s = 1/2. The only crossed pole is s = 1, with residue C_* X D_H(1)²; the
horizontal sides vanish by Gaussian decay; pairing the conjugate halves of the new line gives
√X I_{X;H,T}, with a vertical tail of at most 20 H e^(−T²/2)/T after division by √X.

The proof combines C12 (q = pole term + `quadRegular`, the remainder being holomorphic on
Re s > 0), C13 (the strip shift for the remainder on 1/2 ≤ Re s ≤ c, with the decay from
`strip_decay_of_gaussian`), C14 (the pole term integrals on Re s = c and Re s = 1/2 differ by
2π C_* X D_H(1)²) and C11 (the pairing on the critical line and the tail bound).

Notation: `mobiusSum H` is the real number D_H(1) = ∑_{a≤H} μ(a)/a, and `quadJ X H T` is
J_{H,T}(X) = I_{X;H,T} + C_* √X D_H(1)² of (3.3).

Proved here, for X > 0, c > 1 and every natural number H:

* `norm_quadIntegrand_le_of_pos`: for 1/2 ≤ Re s ≤ c and |Im s| ≥ 1,
  |q(s)| ≤ 36 H (X^(1/2) + X^c) e^(c²/2) e^(−(Im s)²/2) (the C12 bound for every X > 0);
* `norm_quadRegular_le`: the same Gaussian decay for the remainder q(s) − (pole term);
* `mobiusPoly_one`: D_H(1) = `mobiusSum H`, so D_H(1) is real;
* `integral_quadIntegrand_shift`: the contour shift
  ∫ q(c + it) dt = ∫ q(1/2 + it) dt + 2π C_* X D_H(1)²;
* `quad_contour_shift`: for every real T, Q = √X (J_{H,T}(X) + `criticalTail X H T`), with
  `criticalTail X H T` = π⁻¹ Re ∫_T^∞ (integrand of (3.2)) dt; in particular Q is real;
* `norm_quad_contour_sub_le`: for T > 0, |Q − √X J_{H,T}(X)| ≤ √X · 20 H e^(−T²/2)/T;
* `abs_quad_contour_sub_le`: for T > 0, |Re Q/√X − J_{H,T}(X)| ≤ 20 H e^(−T²/2)/T, the
  normalized form of the paper.

The paper takes integers H ≥ 1 and T ≥ 1; here H is any natural number and T > 0 (for the
exact identity any real T). Nothing needed weakening.

Not proved here: the combination with C5 into the truncation error of Theorem 3.1 at the
cutoffs (3.4) and the reconstruction (3.5) (items C2, C3), which needs the Vinogradov–Korobov
bound for M(t).
-/

/-- C7. Gaussian decay of the quadratic integrand in the strip 1/2 ≤ Re s ≤ c, |Im s| ≥ 1,
for every X > 0. -/
theorem norm_quadIntegrand_le_of_pos {X c : ℝ} (hX : 0 < X) (H : ℕ) {s : ℂ}
    (hσ : 1 / 2 ≤ s.re) (hσc : s.re ≤ c) (ht : 1 ≤ |s.im|) :
    ‖quadIntegrand X H s‖ ≤ 36 * H * (X ^ (1 / 2 : ℝ) + X ^ c) * Real.exp (c ^ 2 / 2) *
      Real.exp (-(1 / 2) * s.im ^ 2) := by
  have h1 := norm_quadIntegrand_le (X := 1) (c := c) le_rfl H hσ hσc ht
  rw [Real.one_rpow, mul_one] at h1
  have heq : quadIntegrand X H s = quadIntegrand 1 H s * (X : ℂ) ^ s := by
    simp only [quadIntegrand, Complex.ofReal_one, Complex.one_cpow, mul_one]
  have hXs : ‖(X : ℂ) ^ s‖ ≤ X ^ (1 / 2 : ℝ) + X ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    rcases le_total X 1 with h | h
    · linarith [Real.rpow_le_rpow_of_exponent_ge hX h hσ, Real.rpow_nonneg hX.le c]
    · linarith [Real.rpow_le_rpow_of_exponent_le h hσc, Real.rpow_nonneg hX.le (1 / 2 : ℝ)]
  rw [heq, norm_mul]
  calc ‖quadIntegrand 1 H s‖ * ‖(X : ℂ) ^ s‖
      ≤ (36 * H * Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2)) *
          (X ^ (1 / 2 : ℝ) + X ^ c) :=
        mul_le_mul h1 hXs (norm_nonneg _) (by positivity)
    _ = 36 * H * (X ^ (1 / 2 : ℝ) + X ^ c) * Real.exp (c ^ 2 / 2) *
          Real.exp (-(1 / 2) * s.im ^ 2) := by ring

/-- C7. Gaussian decay of the remainder q(s) − (pole term) in the strip 1/2 ≤ Re s ≤ c,
|Im s| ≥ 1. -/
theorem norm_quadRegular_le {X c : ℝ} (hX : 0 < X) (H : ℕ) {s : ℂ}
    (hσ : 1 / 2 ≤ s.re) (hσc : s.re ≤ c) (ht : 1 ≤ |s.im|) :
    ‖quadRegular X H s‖ ≤
      (36 * H * (X ^ (1 / 2 : ℝ) + X ^ c) * Real.exp (c ^ 2 / 2) +
        residueConst * X * ‖mobiusPoly H 1‖ ^ 2 * Real.exp (c ^ 2 / 2)) *
        Real.exp (-(1 / 2) * s.im ^ 2) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at ht
  have hreg : quadRegular X H s = quadIntegrand X H s - poleTerm X H s := by
    rw [quadIntegrand_eq_poleTerm_add hs1 X H]
    ring
  have hq := norm_quadIntegrand_le_of_pos hX H hσ hσc ht
  have hp := norm_poleTerm_le hX H ht
  have hσ2 : (s.re - 1) ^ 2 / 2 ≤ c ^ 2 / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c - s.re + 1)
      (by linarith : (0 : ℝ) ≤ c + s.re - 1)]
  have hC : 0 ≤ residueConst * X * ‖mobiusPoly H 1‖ ^ 2 :=
    mul_nonneg (mul_nonneg residueConst_pos.le hX.le) (sq_nonneg _)
  have hp' : ‖poleTerm X H s‖ ≤ residueConst * X * ‖mobiusPoly H 1‖ ^ 2 *
      Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2) :=
    hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hσ2) hC) (Real.exp_pos _).le)
  rw [hreg]
  calc ‖quadIntegrand X H s - poleTerm X H s‖ ≤ ‖quadIntegrand X H s‖ + ‖poleTerm X H s‖ :=
        norm_sub_le _ _
    _ ≤ 36 * H * (X ^ (1 / 2 : ℝ) + X ^ c) * Real.exp (c ^ 2 / 2) *
          Real.exp (-(1 / 2) * s.im ^ 2) +
        residueConst * X * ‖mobiusPoly H 1‖ ^ 2 * Real.exp (c ^ 2 / 2) *
          Real.exp (-(1 / 2) * s.im ^ 2) := add_le_add hq hp'
    _ = _ := by ring

/-- C7. The real number D_H(1) = ∑_{a≤H} μ(a)/a. -/
def mobiusSum (H : ℕ) : ℝ := ∑ a ∈ Finset.Icc 1 H, ((ArithmeticFunction.moebius a : ℤ) : ℝ) / a

/-- C7. D_H(1) is the real number ∑_{a≤H} μ(a)/a. -/
theorem mobiusPoly_one (H : ℕ) : mobiusPoly H 1 = (mobiusSum H : ℂ) := by
  rw [mobiusPoly, mobiusSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.cpow_neg_one, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast,
    div_eq_mul_inv]

/-- C7. Equation (3.3): J_{H,T}(X) = I_{X;H,T} + C_* √X D_H(1)². -/
def quadJ (X : ℝ) (H : ℕ) (T : ℝ) : ℝ :=
  criticalI X H T + residueConst * Real.sqrt X * mobiusSum H ^ 2

/-- C7. The contour shift of the quadratic term from Re s = c > 1 to Re s = 1/2: the line
integrals differ by 2π times the residue C_* X D_H(1)² at s = 1. -/
theorem integral_quadIntegrand_shift {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (H : ℕ) :
    ∫ t : ℝ, quadIntegrand X H (contourPoint c t) =
      (∫ t : ℝ, quadIntegrand X H (halfPoint t)) +
        2 * π * ((residueConst : ℂ) * X * mobiusPoly H 1 ^ 2) := by
  have hc0 : (1 / 2 : ℝ) ≤ c := by linarith
  have hne : ∀ σ : ℝ, σ ≠ 1 → ∀ t : ℝ, (σ : ℂ) + t * Complex.I ≠ 1 := by
    intro σ hσ t h
    apply hσ
    simpa using congrArg Complex.re h
  have hreg : ∀ σ : ℝ, σ ≠ 1 → ∀ t : ℝ,
      quadRegular X H ((σ : ℂ) + t * Complex.I) =
        quadIntegrand X H ((σ : ℂ) + t * Complex.I) - poleTerm X H ((σ : ℂ) + t * Complex.I) := by
    intro σ hσ t
    rw [quadIntegrand_eq_poleTerm_add (hne σ hσ t) X H]
    ring
  have hh1 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hQc : Integrable (fun t : ℝ => quadIntegrand X H ((c : ℂ) + t * Complex.I)) :=
    integrable_quadIntegrand hX hc H
  have hQh : Integrable (fun t : ℝ => quadIntegrand X H (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) :=
    ((integrable_criticalIntegrand hX H).const_mul (Real.sqrt X : ℂ)).congr
      (ae_of_all _ fun t => (quadIntegrand_halfPoint hX H t).symm)
  have hPc := integrable_poleTerm X H hc.ne'
  have hPh := integrable_poleTerm X H hh1
  have hRc : Integrable (fun t : ℝ => quadRegular X H ((c : ℂ) + t * Complex.I)) :=
    (hQc.sub hPc).congr (ae_of_all _ fun t =>
      show quadIntegrand X H ((c : ℂ) + t * Complex.I) - poleTerm X H ((c : ℂ) + t * Complex.I) =
        quadRegular X H ((c : ℂ) + t * Complex.I) from (hreg c hc.ne' t).symm)
  have hRh : Integrable (fun t : ℝ => quadRegular X H (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) :=
    (hQh.sub hPh).congr (ae_of_all _ fun t =>
      show quadIntegrand X H (((1 / 2 : ℝ) : ℂ) + t * Complex.I) -
          poleTerm X H (((1 / 2 : ℝ) : ℂ) + t * Complex.I) =
        quadRegular X H (((1 / 2 : ℝ) : ℂ) + t * Complex.I) from (hreg (1 / 2) hh1 t).symm)
  have hdiff : DifferentiableOn ℂ (quadRegular X H) {s : ℂ | (1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ c} :=
    (differentiableOn_quadRegular hX H).mono fun s hs => by
      show 0 < s.re
      have h := hs.1
      linarith
  have hdecay := strip_decay_of_gaussian (f := quadRegular X H) (a := 1 / 2) (b := c) (T₀ := 1)
    (K := 36 * H * (X ^ (1 / 2 : ℝ) + X ^ c) * Real.exp (c ^ 2 / 2) +
      residueConst * X * ‖mobiusPoly H 1‖ ^ 2 * Real.exp (c ^ 2 / 2)) fun σ hσ t ht => by
    have hre : ((σ : ℂ) + t * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + t * Complex.I).im = t := by simp
    have h := norm_quadRegular_le hX H (c := c) (s := (σ : ℂ) + t * Complex.I)
      (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2) (by rw [him]; exact ht)
    rw [him] at h
    exact h
  have hshift := integral_vertical_eq_of_differentiableOn (a := 1 / 2) (b := c) hc0 hdiff hRh hRc
    hdecay
  have eqc : ∫ t : ℝ, quadIntegrand X H (contourPoint c t) =
      (∫ t : ℝ, poleTerm X H ((c : ℂ) + t * Complex.I)) +
        ∫ t : ℝ, quadRegular X H ((c : ℂ) + t * Complex.I) := by
    rw [← integral_add hPc hRc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact quadIntegrand_eq_poleTerm_add (hne c hc.ne' t) X H
  have eqh : ∫ t : ℝ, quadIntegrand X H (halfPoint t) =
      (∫ t : ℝ, poleTerm X H (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) +
        ∫ t : ℝ, quadRegular X H (((1 / 2 : ℝ) : ℂ) + t * Complex.I) := by
    rw [← integral_add hPh hRh]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact quadIntegrand_eq_poleTerm_add (hne (1 / 2) hh1 t) X H
  have hpole := integral_poleTerm_sub X H (σ₁ := 1 / 2) (σ₂ := c) (by norm_num) hc
  rw [eqc, eqh, ← hshift]
  linear_combination hpole

/-- C7. The quadratic contour term after the shift: for X > 0, c > 1 and every real T,
(2π)⁻¹ ∫ q(c + it) dt = √X (J_{H,T}(X) + tail above height T); in particular it is real. -/
theorem quad_contour_shift {X c : ℝ} (hX : 0 < X) (hc : 1 < c) (H : ℕ) (T : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ t : ℝ, quadIntegrand X H (contourPoint c t) =
      ((Real.sqrt X * (quadJ X H T + criticalTail X H T) : ℝ) : ℂ) := by
  have hπ : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
  have hreal : Real.sqrt X * (criticalI X H T + criticalTail X H T) +
      residueConst * X * mobiusSum H ^ 2 =
      Real.sqrt X * (quadJ X H T + criticalTail X H T) := by
    rw [quadJ]
    linear_combination (-(residueConst * mobiusSum H ^ 2)) * hsq
  rw [integral_quadIntegrand_shift hX hc H, mul_add, critical_line_pairing hX H T,
    inv_mul_cancel_left₀ hπ, mobiusPoly_one, ← hreal]
  push_cast
  ring

/-- C7. The vertical tail of the shifted quadratic term:
|(2π)⁻¹ ∫ q(c + it) dt − √X J_{H,T}(X)| ≤ √X · 20 H e^(−T²/2)/T for T > 0. -/
theorem norm_quad_contour_sub_le {X c T : ℝ} (hX : 0 < X) (hc : 1 < c) (hT : 0 < T) (H : ℕ) :
    ‖(2 * π : ℂ)⁻¹ * (∫ t : ℝ, quadIntegrand X H (contourPoint c t)) -
        ((Real.sqrt X * quadJ X H T : ℝ) : ℂ)‖ ≤
      Real.sqrt X * (20 * H * Real.exp (-(1 / 2) * T ^ 2) / T) := by
  have e : Real.sqrt X * (quadJ X H T + criticalTail X H T) - Real.sqrt X * quadJ X H T =
      Real.sqrt X * criticalTail X H T := by ring
  rw [quad_contour_shift hX hc H T, ← Complex.ofReal_sub, e, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg X)]
  exact mul_le_mul_of_nonneg_left (abs_criticalTail_le hX hT H) (Real.sqrt_nonneg X)

/-- C7. The normalized form: |Re((2π)⁻¹ ∫ q(c + it) dt)/√X − J_{H,T}(X)| ≤ 20 H e^(−T²/2)/T
for X > 0, c > 1 and T > 0. -/
theorem abs_quad_contour_sub_le {X c T : ℝ} (hX : 0 < X) (hc : 1 < c) (hT : 0 < T) (H : ℕ) :
    |((2 * π : ℂ)⁻¹ * ∫ t : ℝ, quadIntegrand X H (contourPoint c t)).re / Real.sqrt X -
        quadJ X H T| ≤ 20 * H * Real.exp (-(1 / 2) * T ^ 2) / T := by
  rw [quad_contour_shift hX hc H T, Complex.ofReal_re,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hX).ne', add_sub_cancel_left]
  exact abs_criticalTail_le hX hT H


/-!
## C2 · Truncation error

arXiv:2612.25953v1, Section 3, proof of Theorem 3.1: the three paragraphs "The omitted square",
"The linear term" and "The quadratic term" combined. The supporting lemmas `smoothB_majorant`,
`zeta_reciprocal_split` and `omitted_square_exponent` (stated near the start of this file) are
the Gaussian cutoff bound, the three-term identity for ζ(s+1)/ζ(s) and the exponent identity at
the canonical cutoff. This section joins C5 (V*(X) + Q = linear term + omitted square, with the
bounds of C8 and C10) and C7 (Q = √X (J_{H,T}(X) + tail), with the tail bound of C11).

Proved here, with J_{H,T}(X) = `quadJ X H T` as in (3.3) and the tail
E_T = `criticalTail X H T` = π⁻¹ Re ∫_T^∞ (integrand of (3.2)) dt:

* `smoothV_add_quadJ_eq`: for X > 0, every H and every real T,
  V*(X) + √X J_{H,T}(X) = 2∑_{a≤H} μ(a) B_X(a) − √X E_T + R_H(X) (in ℂ; R_H(X) is the complex
  series `omittedR` of C9);
* `norm_smoothV_add_quadJ_le`: for X ≥ 1, A > 1, integers H ≥ 1, T > 0 and K with |M(n)| ≤ K
  for every n ≤ H,
    |V*(X) + √X J_{H,T}(X)| ≤ 2(log X + 2)K + ζ(A)ζ(A+1)e^(A²/2)X^A H^(2(1−A))/(A−1)²
      + √X · 20 H e^(−T²/2)/T;
* `abs_quadJ_add_smoothV_div_le`: the normalized form
    |J_{H,T}(X) + V*(X)/√X| ≤ (2(log X + 2)K + ζ(A)ζ(A+1)e^(A²/2)X^A H^(2(1−A))/(A−1)²)/√X
      + 20 H e^(−T²/2)/T.

As in C5 and C10, ζ(A) and ζ(A+1) appear as ‖ζ(A)‖ and ‖ζ(A+1)‖, which
`riemannZeta_ofReal_eq_norm` identifies with the positive real values. The Mertens bound K is a
hypothesis: the paper inserts the Vinogradov–Korobov estimate for M(t), which is not formalized.

Not proved here: the choice A = 2d_K, H = H_K, T = T_K of (3.4) and the resulting error
O_K(L^(−K−1/2)) of Theorem 3.1 (item C3).
-/

/-- C2. The exact truncation identity:
V*(X) + √X J_{H,T}(X) = 2∑_{a≤H} μ(a) B_X(a) − √X E_T + R_H(X). -/
theorem smoothV_add_quadJ_eq {X : ℝ} (hX : 0 < X) (H : ℕ) (T : ℝ) :
    ((smoothV X + Real.sqrt X * quadJ X H T : ℝ) : ℂ) =
      ((2 * ∑ a ∈ Finset.Icc 1 H, ((ArithmeticFunction.moebius a : ℤ) : ℝ) * linearB X a : ℝ) :
          ℂ) - ((Real.sqrt X * criticalTail X H T : ℝ) : ℂ) + omittedR X H := by
  have h := smoothV_add_quad_eq hX (by norm_num : (1 : ℝ) < 2) H
  rw [quad_contour_shift hX (by norm_num : (1 : ℝ) < 2) H T] at h
  push_cast at h ⊢
  linear_combination h

/-- C2. The truncation error of Theorem 3.1 before the choice of cutoffs: for X ≥ 1, A > 1,
H ≥ 1, T > 0 and |M(n)| ≤ K for n ≤ H,
|V*(X) + √X J_{H,T}(X)| ≤ 2(log X + 2)K + ζ(A)ζ(A+1)e^(A²/2)X^A H^(2(1−A))/(A−1)²
+ √X · 20 H e^(−T²/2)/T. -/
theorem norm_smoothV_add_quadJ_le {X A K T : ℝ} (hX : 1 ≤ X) (hA : 1 < A) (hT : 0 < T)
    {H : ℕ} (hH : 1 ≤ H) (hM : ∀ n ≤ H, |(mertens n : ℝ)| ≤ K) :
    |smoothV X + Real.sqrt X * quadJ X H T| ≤
      2 * (Real.log X + 2) * K +
        ‖riemannZeta A‖ * ‖riemannZeta ((A : ℂ) + 1)‖ * Real.exp (A ^ 2 / 2) *
          X ^ A * (H : ℝ) ^ (2 * (1 - A)) / (A - 1) ^ 2 +
        Real.sqrt X * (20 * H * Real.exp (-(1 / 2) * T ^ 2) / T) := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlin := abs_linear_term_le hX hM
  have hR := norm_omittedR_le hX0 hA hH
  have htail : |Real.sqrt X * criticalTail X H T| ≤
      Real.sqrt X * (20 * H * Real.exp (-(1 / 2) * T ^ 2) / T) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg X)]
    exact mul_le_mul_of_nonneg_left (abs_criticalTail_le hX0 hT H) (Real.sqrt_nonneg X)
  have e : |smoothV X + Real.sqrt X * quadJ X H T| =
      ‖((smoothV X + Real.sqrt X * quadJ X H T : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 := norm_sub_le
    (((2 * ∑ a ∈ Finset.Icc 1 H, ((ArithmeticFunction.moebius a : ℤ) : ℝ) * linearB X a : ℝ) :
      ℂ)) ((Real.sqrt X * criticalTail X H T : ℝ) : ℂ)
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rw [e, smoothV_add_quadJ_eq hX0 H T]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- C2. The normalized truncation error: for X ≥ 1, A > 1, H ≥ 1, T > 0 and |M(n)| ≤ K for
n ≤ H, |J_{H,T}(X) + V*(X)/√X| ≤
(2(log X + 2)K + ζ(A)ζ(A+1)e^(A²/2)X^A H^(2(1−A))/(A−1)²)/√X + 20 H e^(−T²/2)/T. -/
theorem abs_quadJ_add_smoothV_div_le {X A K T : ℝ} (hX : 1 ≤ X) (hA : 1 < A) (hT : 0 < T)
    {H : ℕ} (hH : 1 ≤ H) (hM : ∀ n ≤ H, |(mertens n : ℝ)| ≤ K) :
    |quadJ X H T + smoothV X / Real.sqrt X| ≤
      (2 * (Real.log X + 2) * K +
        ‖riemannZeta A‖ * ‖riemannZeta ((A : ℂ) + 1)‖ * Real.exp (A ^ 2 / 2) *
          X ^ A * (H : ℝ) ^ (2 * (1 - A)) / (A - 1) ^ 2) / Real.sqrt X +
        20 * H * Real.exp (-(1 / 2) * T ^ 2) / T := by
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hX)
  have e : quadJ X H T + smoothV X / Real.sqrt X =
      (smoothV X + Real.sqrt X * quadJ X H T) / Real.sqrt X := by
    rw [add_div, mul_div_cancel_left₀ _ hs.ne']
    ring
  rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  refine (norm_smoothV_add_quadJ_le hX hA hT hH hM).trans (le_of_eq ?_)
  rw [add_mul, div_mul_cancel₀ _ hs.ne']
  ring


/-!
## C15 · Cutoff estimates

arXiv:2612.25953v1, Section 3, the cutoffs (3.4) and the paragraphs "The omitted square" and
"The quadratic term" in the proof of Theorem 3.1. With L = log X, r = √L and K ≥ 0, (3.4) sets

  d_K = (r + 1)/2 + K log L / r,  H_K = ⌈√X e^(d_K)⌉,  T_K = √(L + 2d_K + 2K log L),

and the omitted square is estimated with A = 2d_K. Here these are `cutoffD K X`, `cutoffH K X`,
`cutoffT K X` and `cutoffA K X` (for any real K; the paper fixes K ≥ 1).

Proved here, for X > 0 with L = log X ≥ 1 and K ≥ 0:

* `two_le_cutoffA`, `one_le_cutoffH`, `sqrt_log_le_cutoffT`: A ≥ 2, H_K ≥ 1 and T_K ≥ √L;
* `omitted_at_cutoff`: the normalized omitted-square bound of C2 at these cutoffs,
    ζ(A)ζ(A+1)e^(A²/2)X^A H_K^(2(1−A))/((A−1)²√X) ≤ 4 e^(1/2) e^(−2K log L)/L,
  i.e. at most 4 e^(1/2) L^(−2K−1) (the paper's O_K(L^(−2K−1))). The proof is the paper's:
  ζ(A), ζ(A+1) ≤ 2 by `norm_zeta_le_of_one_lt_re`, H_K ≥ √X e^(d_K) with a negative exponent,
  the exponent identity `omitted_square_exponent` (here in the form
  L + A − A²/2 − L/2 = 1/2 − 2rh − 2h² with h = K log L / r), and (A−1)² ≥ r² = L;
* `tail_at_cutoff`: the normalized vertical tail of C2 at these cutoffs,
    20 H_K e^(−T_K²/2)/T_K ≤ 40 e^(−K log L)/√L,
  i.e. at most 40 L^(−K−1/2), from H_K ≤ √X e^(d_K) + 1 and T_K ≥ √L.

Not proved here: the linear term at the cutoffs, which needs an estimate for M(t) (items C16–C18).
-/

/-- C15. d_K = (r + 1)/2 + K log L / r of (3.4), with L = log X and r = √L. -/
def cutoffD (K X : ℝ) : ℝ :=
  (Real.sqrt (Real.log X) + 1) / 2 + K * Real.log (Real.log X) / Real.sqrt (Real.log X)

/-- C15. The exponent A = 2 d_K used for the omitted square. -/
def cutoffA (K X : ℝ) : ℝ := 2 * cutoffD K X

/-- C15. H_K = ⌈√X e^(d_K)⌉ of (3.4). -/
def cutoffH (K X : ℝ) : ℕ := ⌈Real.sqrt X * Real.exp (cutoffD K X)⌉₊

/-- C15. T_K = √(L + 2 d_K + 2K log L) of (3.4). -/
def cutoffT (K X : ℝ) : ℝ :=
  Real.sqrt (Real.log X + 2 * cutoffD K X + 2 * K * Real.log (Real.log X))

private lemma one_le_sqrt_log {X : ℝ} (hL : 1 ≤ Real.log X) : 1 ≤ Real.sqrt (Real.log X) := by
  have h := Real.sqrt_le_sqrt hL
  rwa [Real.sqrt_one] at h

private lemma cutoffD_ge {K X : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ Real.log X) :
    (Real.sqrt (Real.log X) + 1) / 2 ≤ cutoffD K X := by
  have hr1 := one_le_sqrt_log hL
  have h : 0 ≤ K * Real.log (Real.log X) / Real.sqrt (Real.log X) :=
    div_nonneg (mul_nonneg hK (Real.log_nonneg hL)) (by linarith)
  rw [cutoffD]
  linarith

/-- C15. A = 2 d_K ≥ 2 when L ≥ 1 and K ≥ 0. -/
theorem two_le_cutoffA {K X : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ Real.log X) : 2 ≤ cutoffA K X := by
  have h1 := cutoffD_ge hK hL
  have hr1 := one_le_sqrt_log hL
  rw [cutoffA]
  linarith

/-- C15. H_K ≥ 1. -/
theorem one_le_cutoffH {K X : ℝ} (hX : 0 < X) : 1 ≤ cutoffH K X :=
  Nat.ceil_pos.mpr (mul_pos (Real.sqrt_pos.mpr hX) (Real.exp_pos _))

/-- C15. T_K ≥ √L. -/
theorem sqrt_log_le_cutoffT {K X : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ Real.log X) :
    Real.sqrt (Real.log X) ≤ cutoffT K X := by
  have h1 := cutoffD_ge hK hL
  have hr1 := one_le_sqrt_log hL
  have h2 : 0 ≤ 2 * K * Real.log (Real.log X) :=
    mul_nonneg (mul_nonneg zero_le_two hK) (Real.log_nonneg hL)
  rw [cutoffT]
  exact Real.sqrt_le_sqrt (by linarith)

/-- C15. The normalized omitted square at the cutoffs (3.4):
ζ(A)ζ(A+1)e^(A²/2)X^A H_K^(2(1−A))/((A−1)²√X) ≤ 4 e^(1/2) e^(−2K log L)/L with A = 2d_K. -/
theorem omitted_at_cutoff {K X : ℝ} (hK : 0 ≤ K) (hX : 0 < X) (hL : 1 ≤ Real.log X) :
    ‖riemannZeta (cutoffA K X)‖ * ‖riemannZeta ((cutoffA K X : ℂ) + 1)‖ *
          Real.exp (cutoffA K X ^ 2 / 2) * X ^ cutoffA K X *
          (cutoffH K X : ℝ) ^ (2 * (1 - cutoffA K X)) / (cutoffA K X - 1) ^ 2 / Real.sqrt X ≤
      4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log (Real.log X))) / Real.log X := by
  have hA2 := two_le_cutoffA hK hL
  obtain ⟨lg, hLX⟩ : ∃ lg, lg = Real.log X := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt lg := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = K * Real.log lg / r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr, hLX]; exact one_le_sqrt_log hL
  rw [← hLX] at hL
  have hL0 : 0 < lg := by linarith
  have hr2 : r ^ 2 = lg := by rw [hr]; exact Real.sq_sqrt hL0.le
  have hlogL : 0 ≤ Real.log lg := Real.log_nonneg hL
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg (mul_nonneg hK hlogL) (by linarith)
  have hrh : r * h = K * Real.log lg := by
    rw [hh, mul_comm, div_mul_cancel₀ _ (by linarith : (0 : ℝ) < r).ne']
  have hd : cutoffD K X = (r + 1) / 2 + h := by rw [cutoffD, ← hLX, ← hr, ← hh]
  have hA : cutoffA K X = r + 1 + 2 * h := by rw [cutoffA, hd]; ring
  -- the two zeta factors
  have hz1 : ‖riemannZeta (cutoffA K X)‖ ≤ 2 := by
    have hre : ((cutoffA K X : ℂ)).re = cutoffA K X := Complex.ofReal_re _
    have h1 := norm_zeta_le_of_one_lt_re (s := (cutoffA K X : ℂ)) (by rw [hre]; linarith)
    rw [hre] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hz2 : ‖riemannZeta ((cutoffA K X : ℂ) + 1)‖ ≤ 2 := by
    have hre : ((cutoffA K X : ℂ) + 1).re = cutoffA K X + 1 := by simp
    have h1 := norm_zeta_le_of_one_lt_re (s := (cutoffA K X : ℂ) + 1) (by rw [hre]; linarith)
    rw [hre] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hZ : ‖riemannZeta (cutoffA K X)‖ * ‖riemannZeta ((cutoffA K X : ℂ) + 1)‖ ≤ 4 := by
    calc _ ≤ 2 * 2 := mul_le_mul hz1 hz2 (norm_nonneg _) zero_le_two
      _ = 4 := by norm_num
  -- the exponential factors
  have hsX : Real.sqrt X = Real.exp (lg / 2) := by
    rw [hLX, ← Real.log_sqrt hX.le, Real.exp_log (Real.sqrt_pos.mpr hX)]
  have hXA : X ^ cutoffA K X = Real.exp (lg * cutoffA K X) := by
    rw [Real.rpow_def_of_pos hX, hLX]
  have hy0 : 0 < Real.sqrt X * Real.exp (cutoffD K X) :=
    mul_pos (Real.sqrt_pos.mpr hX) (Real.exp_pos _)
  have hHy : Real.sqrt X * Real.exp (cutoffD K X) ≤ (cutoffH K X : ℝ) := Nat.le_ceil _
  have hHA : (cutoffH K X : ℝ) ^ (2 * (1 - cutoffA K X)) ≤
      Real.exp ((lg / 2 + cutoffD K X) * (2 * (1 - cutoffA K X))) := by
    refine (Real.rpow_le_rpow_of_nonpos hy0 hHy (by linarith)).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hy0, Real.log_mul (Real.sqrt_pos.mpr hX).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_sqrt hX.le, hLX]
  have hexp : cutoffA K X ^ 2 / 2 + lg * cutoffA K X +
      (lg / 2 + cutoffD K X) * (2 * (1 - cutoffA K X)) ≤ 1 / 2 + lg / 2 - 2 * (K * Real.log lg) := by
    have key : cutoffA K X ^ 2 / 2 + lg * cutoffA K X +
        (lg / 2 + cutoffD K X) * (2 * (1 - cutoffA K X)) =
        lg - r ^ 2 / 2 - 2 * (r * h) - 2 * h ^ 2 + 1 / 2 := by
      rw [hA, hd]
      ring
    rw [key, hr2, hrh]
    nlinarith [sq_nonneg h]
  have hP : Real.exp (cutoffA K X ^ 2 / 2) * X ^ cutoffA K X *
      (cutoffH K X : ℝ) ^ (2 * (1 - cutoffA K X)) ≤
      Real.exp (1 / 2 + lg / 2 - 2 * (K * Real.log lg)) := by
    rw [hXA]
    calc Real.exp (cutoffA K X ^ 2 / 2) * Real.exp (lg * cutoffA K X) *
          (cutoffH K X : ℝ) ^ (2 * (1 - cutoffA K X))
        ≤ Real.exp (cutoffA K X ^ 2 / 2) * Real.exp (lg * cutoffA K X) *
          Real.exp ((lg / 2 + cutoffD K X) * (2 * (1 - cutoffA K X))) :=
          mul_le_mul_of_nonneg_left hHA (by positivity)
      _ = Real.exp (cutoffA K X ^ 2 / 2 + lg * cutoffA K X +
          (lg / 2 + cutoffD K X) * (2 * (1 - cutoffA K X))) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hexp
  have hA1 : lg ≤ (cutoffA K X - 1) ^ 2 := by
    rw [hA, ← hr2]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hh0, sq_nonneg h]
  have hq : 0 < (cutoffA K X - 1) ^ 2 := lt_of_lt_of_le hL0 hA1
  have hsplit : Real.exp (1 / 2 + lg / 2 - 2 * (K * Real.log lg)) =
      Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log lg)) * Real.exp (lg / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hPn : 0 ≤ Real.exp (cutoffA K X ^ 2 / 2) * X ^ cutoffA K X *
      (cutoffH K X : ℝ) ^ (2 * (1 - cutoffA K X)) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hX.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [← hLX, div_div, div_le_div_iff₀ (mul_pos hq (Real.sqrt_pos.mpr hX)) hL0]
  calc ‖riemannZeta (cutoffA K X)‖ * ‖riemannZeta ((cutoffA K X : ℂ) + 1)‖ *
          Real.exp (cutoffA K X ^ 2 / 2) * X ^ cutoffA K X *
          (cutoffH K X : ℝ) ^ (2 * (1 - cutoffA K X)) * lg
      = (‖riemannZeta (cutoffA K X)‖ * ‖riemannZeta ((cutoffA K X : ℂ) + 1)‖) *
          (Real.exp (cutoffA K X ^ 2 / 2) * X ^ cutoffA K X *
            (cutoffH K X : ℝ) ^ (2 * (1 - cutoffA K X))) * lg := by ring
    _ ≤ 4 * Real.exp (1 / 2 + lg / 2 - 2 * (K * Real.log lg)) * (cutoffA K X - 1) ^ 2 :=
        mul_le_mul (mul_le_mul hZ hP hPn (by norm_num)) hA1 hL0.le
          (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ = 4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log lg)) *
          ((cutoffA K X - 1) ^ 2 * Real.sqrt X) := by
        rw [hsplit, hsX]
        ring

/-- C15. The normalized vertical tail at the cutoffs (3.4):
20 H_K e^(−T_K²/2)/T_K ≤ 40 e^(−K log L)/√L. -/
theorem tail_at_cutoff {K X : ℝ} (hK : 0 ≤ K) (hX : 0 < X) (hL : 1 ≤ Real.log X) :
    20 * (cutoffH K X : ℝ) * Real.exp (-(1 / 2) * cutoffT K X ^ 2) / cutoffT K X ≤
      40 * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) := by
  have hT := sqrt_log_le_cutoffT hK hL
  have hr1 := one_le_sqrt_log hL
  have hd0 := cutoffD_ge hK hL
  obtain ⟨lg, hLX⟩ : ∃ lg, lg = Real.log X := ⟨_, rfl⟩
  rw [← hLX] at hL hT hr1 hd0
  have hL0 : 0 < lg := by linarith
  have hlogL : 0 ≤ Real.log lg := Real.log_nonneg hL
  have hs0 : 0 < Real.sqrt lg := by linarith
  have hT0 : 0 < cutoffT K X := lt_of_lt_of_le hs0 hT
  have hT2 : cutoffT K X ^ 2 = lg + 2 * cutoffD K X + 2 * K * Real.log lg := by
    have h2 : 0 ≤ 2 * K * Real.log lg := mul_nonneg (mul_nonneg zero_le_two hK) hlogL
    have h3 : 0 ≤ lg + 2 * cutoffD K X + 2 * K * Real.log lg := by linarith
    rw [cutoffT, ← hLX, Real.sq_sqrt h3]
  have hsX : Real.sqrt X = Real.exp (lg / 2) := by
    rw [hLX, ← Real.log_sqrt hX.le, Real.exp_log (Real.sqrt_pos.mpr hX)]
  have hH : (cutoffH K X : ℝ) ≤ Real.exp (lg / 2) * Real.exp (cutoffD K X) + 1 := by
    rw [← hsX]
    exact (Nat.ceil_lt_add_one (mul_pos (Real.sqrt_pos.mpr hX) (Real.exp_pos _)).le).le
  have hexpT : Real.exp (-(1 / 2) * cutoffT K X ^ 2) =
      Real.exp (-(lg / 2) - cutoffD K X - K * Real.log lg) := by
    rw [hT2]
    congr 1
    ring
  have hkey : (cutoffH K X : ℝ) * Real.exp (-(1 / 2) * cutoffT K X ^ 2) ≤
      2 * Real.exp (-(K * Real.log lg)) := by
    rw [hexpT]
    have hle : Real.exp (-(lg / 2) - cutoffD K X - K * Real.log lg) ≤
        Real.exp (-(K * Real.log lg)) := Real.exp_le_exp.mpr (by linarith)
    calc (cutoffH K X : ℝ) * Real.exp (-(lg / 2) - cutoffD K X - K * Real.log lg)
        ≤ (Real.exp (lg / 2) * Real.exp (cutoffD K X) + 1) *
            Real.exp (-(lg / 2) - cutoffD K X - K * Real.log lg) :=
          mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le
      _ = Real.exp (-(K * Real.log lg)) + Real.exp (-(lg / 2) - cutoffD K X - K * Real.log lg) := by
          rw [add_mul, one_mul, ← Real.exp_add, ← Real.exp_add,
            show lg / 2 + cutoffD K X + (-(lg / 2) - cutoffD K X - K * Real.log lg) =
              -(K * Real.log lg) by ring]
      _ ≤ 2 * Real.exp (-(K * Real.log lg)) := by linarith
  rw [← hLX]
  calc 20 * (cutoffH K X : ℝ) * Real.exp (-(1 / 2) * cutoffT K X ^ 2) / cutoffT K X
      = 20 * ((cutoffH K X : ℝ) * Real.exp (-(1 / 2) * cutoffT K X ^ 2)) / cutoffT K X := by
        ring
    _ ≤ 20 * (2 * Real.exp (-(K * Real.log lg))) / cutoffT K X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (by norm_num)) hT0.le
    _ ≤ 20 * (2 * Real.exp (-(K * Real.log lg))) / Real.sqrt lg :=
        div_le_div_of_nonneg_left (by positivity) hs0 hT
    _ = 40 * Real.exp (-(K * Real.log lg)) / Real.sqrt lg := by ring

/-!
## C16 · Reconstruction at the cutoffs

arXiv:2612.25953v1, Section 3, Theorem 3.1 and its proof. With J_K = J_{H_K,T_K} at the cutoffs
(3.4) of C15, the truncation error of C2 and the cutoff estimates of C15 give, for X > 0 with
L = log X ≥ 1, K ≥ 0 and any B with |M(n)| ≤ B for every n ≤ H_K:

* `abs_reconstruction_le`:
    |J_K(X) + V*(X)/√X| ≤ 2(L + 2)B/√X + 4 e^(1/2) e^(−2K log L)/L + 40 e^(−K log L)/√L,

that is, J_K(X) = −V*(X)/√X + O(L^(−K−1/2)) + 2(L + 2)B/√X;
* `abs_mertens_le`: the trivial bound |M(n)| ≤ n;
* `abs_reconstruction_le_trivial`: with B = H_K from the trivial bound, and no hypothesis on M,
    |J_K(X) + V*(X)/√X| ≤ 2(L + 2)(e^(d_K) + 1) + 4 e^(1/2) e^(−2K log L)/L + 40 e^(−K log L)/√L.
  Since d_K = O_K(√L), the right side is O_η(X^η) for every η > 0. This subpower form of the
  reconstruction is what the variant at the end of Theorem 4.3 asks for.

What is weaker than Theorem 3.1: the Mertens bound B on [1, H_K] is a hypothesis. The paper
inserts the Vinogradov–Korobov estimate M(t) ≪ t exp(−c(log t)^(3/5)(log log t)^(−1/5)), which
makes the first term O_K(L^(−K−1/2)); that estimate is not in Mathlib and is not formalized here
(items C17, C18).
-/

/-- C16. Reconstruction at the cutoffs (3.4) from a Mertens bound B on [1, H_K]:
|J_K(X) + V*(X)/√X| ≤ 2(L + 2)B/√X + 4 e^(1/2) e^(−2K log L)/L + 40 e^(−K log L)/√L. -/
theorem abs_reconstruction_le {K X B : ℝ} (hK : 0 ≤ K) (hX : 0 < X) (hL : 1 ≤ Real.log X)
    (hM : ∀ n ≤ cutoffH K X, |(mertens n : ℝ)| ≤ B) :
    |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
      2 * (Real.log X + 2) * B / Real.sqrt X +
        4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log (Real.log X))) / Real.log X +
        40 * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) := by
  have hX1 : 1 ≤ X := by
    by_contra hc
    have := Real.log_neg hX (not_le.mp hc)
    linarith
  have hA : 1 < cutoffA K X := lt_of_lt_of_le one_lt_two (two_le_cutoffA hK hL)
  have hT : 0 < cutoffT K X :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) (sqrt_log_le_cutoffT hK hL)
  have h1 := abs_quadJ_add_smoothV_div_le hX1 hA hT (one_le_cutoffH hX) hM
  have h2 := omitted_at_cutoff hK hX hL
  have h3 := tail_at_cutoff hK hX hL
  rw [add_div] at h1
  linarith


/-- C16. The trivial bound |M(n)| ≤ n. -/
theorem abs_mertens_le (n : ℕ) : |(mertens n : ℝ)| ≤ n := by
  rw [mertens, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.Icc 1 n, |((ArithmeticFunction.moebius j : ℤ) : ℝ)|
      ≤ ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ = n := by simp

/-- C16. Reconstruction at the cutoffs with only the trivial bound |M(n)| ≤ n:
|J_K(X) + V*(X)/√X| ≤ 2(L + 2)(e^(d_K) + 1) + 4 e^(1/2) e^(−2K log L)/L + 40 e^(−K log L)/√L. -/
theorem abs_reconstruction_le_trivial {K X : ℝ} (hK : 0 ≤ K) (hX : 0 < X)
    (hL : 1 ≤ Real.log X) :
    |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
      2 * (Real.log X + 2) * (Real.exp (cutoffD K X) + 1) +
        4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log (Real.log X))) / Real.log X +
        40 * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) := by
  have hX1 : 1 ≤ X := by
    by_contra hc
    have := Real.log_neg hX (not_le.mp hc)
    linarith
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hs1 : 1 ≤ Real.sqrt X := by
    have h := Real.sqrt_le_sqrt hX1
    rwa [Real.sqrt_one] at h
  have hM : ∀ n ≤ cutoffH K X, |(mertens n : ℝ)| ≤ (cutoffH K X : ℝ) := fun n hn =>
    (abs_mertens_le n).trans (by exact_mod_cast hn)
  have h1 := abs_reconstruction_le hK hX hL hM
  have hH : (cutoffH K X : ℝ) ≤ Real.sqrt X * Real.exp (cutoffD K X) + 1 :=
    (Nat.ceil_lt_add_one (mul_pos hs (Real.exp_pos _)).le).le
  have hlin : 2 * (Real.log X + 2) * (cutoffH K X : ℝ) / Real.sqrt X ≤
      2 * (Real.log X + 2) * (Real.exp (cutoffD K X) + 1) := by
    rw [div_le_iff₀ hs]
    have hc : 0 ≤ 2 * (Real.log X + 2) := by linarith
    have he : 0 ≤ Real.exp (cutoffD K X) := (Real.exp_pos _).le
    calc 2 * (Real.log X + 2) * (cutoffH K X : ℝ)
        ≤ 2 * (Real.log X + 2) * (Real.sqrt X * Real.exp (cutoffD K X) + 1) :=
          mul_le_mul_of_nonneg_left hH hc
      _ ≤ 2 * (Real.log X + 2) * (Real.sqrt X * Real.exp (cutoffD K X) + Real.sqrt X) :=
          mul_le_mul_of_nonneg_left (by linarith) hc
      _ = 2 * (Real.log X + 2) * (Real.exp (cutoffD K X) + 1) * Real.sqrt X := by ring
  linarith


/-!
## C17 · Linear term at the cutoffs

arXiv:2612.25953v1, Section 3, the paragraph "The linear term" in the proof of Theorem 3.1:
with the Vinogradov–Korobov estimate M(t) ≪ t exp(−c(log t)^(3/5)(log log t)^(−1/5)), splitting
max_{t≤H}|M(t)| at a small power of X shows that the normalized linear term
2(L+2) max_{t≤H_K}|M(t)|/√X is smaller than any fixed inverse power of L = log X.

The Mertens estimate enters only as an explicit hypothesis. `MertensDecay` states the form that
the argument uses: for every B > 0 there is C with |M(n)| ≤ C n e^(−B√(log n)) for all n ≥ 1.
The Vinogradov–Korobov estimate implies it, and so does any zero-free region that gives an error
term exp(−c(log t)^θ) with θ > 1/2. Proving such an estimate is item C18 and is not done here.

Proved here:

* `mertensDecay_of_vinogradovKorobov`: `VinogradovKorobovMertens` (the estimate
  |M(n)| ≤ C n exp(−c(log n)^(3/5)(log log n)^(−1/5)) for n ≥ 3, with some c > 0) implies
  `MertensDecay`. The comparison B√ℓ ≤ cℓ^(3/5)(log ℓ)^(−1/5) for ℓ ≥ (1 + 4B⁵/c⁵)⁴ comes from
  log ℓ ≤ 4ℓ^(1/4); smaller n are absorbed into the constant with |M(n)| ≤ n.
* `linear_at_cutoff_of_mertensDecay`, for K ≥ 0: under `MertensDecay` there is C such that
  2(L + 2)|M(n)|/√X ≤ C e^(−K log L)/√L = C L^(−K−1/2) for every n ≤ H_K and every X > 0 with
  L = log X ≥ 1; that is, the normalized linear term 2(L + 2) max_{n≤H_K}|M(n)|/√X is
  O_K(L^(−K−1/2)). The proof bounds |M(n)| by n for n ≤ X^(1/4) and by
  C₃ n e^(−3√(log n)) ≤ C₃ H_K e^(−3√L/2) for X^(1/4) < n ≤ H_K (the paper splits at √H; any
  small power of X works), then uses d_K ≤ √L/2 + 1/2 + 2K and x^m e^(−x/4) ≤ 4^m m!
  (from x^m/m! ≤ e^x).
* `reconstruction_of_mertensDecay`, for K ≥ 0: under `MertensDecay` there is C such that for every
  X > 0 with L = log X ≥ 1,
    |J_K(X) + V*(X)/√X| ≤ C e^(−K log L)/√L = C L^(−K−1/2),
  from the linear-term bound and `abs_reconstruction_le` (C16). This is Theorem 3.1 (3.5) with
  the Mertens input as a hypothesis, for every K ≥ 0 rather than K ≥ 1, and for all L ≥ 1 rather
  than for sufficiently large L. `reconstruction_of_vinogradovKorobov` states it with the
  Vinogradov–Korobov estimate as the hypothesis.

Not proved here: the Vinogradov–Korobov estimate itself (C18), so Theorem 3.1 remains conditional
on `VinogradovKorobovMertens` (or `MertensDecay`) in Lean.
-/

/-- C17. The Mertens input of Theorem 3.1, as a hypothesis: for every B > 0 there is C with
|M(n)| ≤ C n e^(−B√(log n)) for all n ≥ 1. It follows from the Vinogradov–Korobov estimate. -/
def MertensDecay : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(mertens n : ℝ)| ≤ C * n * Real.exp (-(B * Real.sqrt (Real.log n)))

private lemma poly_exp_bound {x K : ℝ} (hx : 1 ≤ x) :
    (x ^ 2 + 2) * x * Real.exp (K * Real.log (x ^ 2)) * Real.exp (-(x / 4)) ≤
      3 * 4 ^ (⌈2 * K⌉₊ + 3) * ((⌈2 * K⌉₊ + 3).factorial : ℝ) := by
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = ⌈2 * K⌉₊ := ⟨_, rfl⟩
  rw [← hN₀]
  have hx0 : 0 < x := by linarith
  have hpow : Real.exp (K * Real.log (x ^ 2)) ≤ x ^ N₀ := by
    have h1 : Real.exp (K * Real.log (x ^ 2)) = x ^ (2 * K) := by
      rw [Real.rpow_def_of_pos hx0, Real.log_pow]
      congr 1
      push_cast
      ring
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by rw [hN₀]; exact Nat.le_ceil _)
  have hF : (0 : ℝ) < ((N₀ + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4 : (0 : ℝ) < 4 ^ (N₀ + 3) := by positivity
  have hfac := Real.pow_div_factorial_le_exp (x / 4) (by linarith) (N₀ + 3)
  rw [div_pow, div_div, div_le_iff₀ (mul_pos h4 hF)] at hfac
  have hE : Real.exp (x / 4) * Real.exp (-(x / 4)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hkey : x ^ (N₀ + 3) * Real.exp (-(x / 4)) ≤ 4 ^ (N₀ + 3) * ((N₀ + 3).factorial : ℝ) := by
    calc x ^ (N₀ + 3) * Real.exp (-(x / 4))
        ≤ Real.exp (x / 4) * (4 ^ (N₀ + 3) * ((N₀ + 3).factorial : ℝ)) *
            Real.exp (-(x / 4)) := mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
      _ = 4 ^ (N₀ + 3) * ((N₀ + 3).factorial : ℝ) := by
          linear_combination (4 ^ (N₀ + 3) * ((N₀ + 3).factorial : ℝ)) * hE
  have hx2 : x ^ 2 + 2 ≤ 3 * x ^ 2 := by nlinarith
  calc (x ^ 2 + 2) * x * Real.exp (K * Real.log (x ^ 2)) * Real.exp (-(x / 4))
      ≤ (3 * x ^ 2) * x * x ^ N₀ * Real.exp (-(x / 4)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hx2 hx0.le) hpow
          (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
    _ = 3 * (x ^ (N₀ + 3) * Real.exp (-(x / 4))) := by ring
    _ ≤ 3 * (4 ^ (N₀ + 3) * ((N₀ + 3).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey (by norm_num)
    _ = 3 * 4 ^ (N₀ + 3) * ((N₀ + 3).factorial : ℝ) := by ring

/-- C17. The linear term at the cutoffs: under `MertensDecay`, for each K ≥ 0 there is C with
2(L + 2)|M(n)|/√X ≤ C e^(−K log L)/√L = C L^(−K−1/2) for every n ≤ H_K and every X > 0 with
L = log X ≥ 1. -/
theorem linear_at_cutoff_of_mertensDecay (hM : MertensDecay) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X → ∀ n ≤ cutoffH K X,
      2 * (Real.log X + 2) * |(mertens n : ℝ)| / Real.sqrt X ≤
        C * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) := by
  obtain ⟨C₀, hC₀⟩ := hM 3 (by norm_num)
  obtain ⟨C₁, hC₁0, hC₀₁⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ C₀ ≤ C₁ :=
    ⟨max C₀ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 3 * 4 ^ (⌈2 * K⌉₊ + 3) * ((⌈2 * K⌉₊ + 3).factorial : ℝ) :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  refine ⟨2 * (1 + 2 * C₁ * Real.exp (1 / 2 + 2 * K)) * P, ?_⟩
  intro X hX hL
  have hX1 : 1 ≤ X := by
    by_contra hc
    have := Real.log_neg hX (not_le.mp hc)
    linarith
  have hd0 : 0 ≤ cutoffD K X := by
    have := cutoffD_ge hK hL
    have := one_le_sqrt_log hL
    linarith
  obtain ⟨lg, hLX⟩ : ∃ lg, lg = Real.log X := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.sqrt lg := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hxd, hLX]; exact one_le_sqrt_log hL
  rw [← hLX] at hL
  have hlg0 : 0 < lg := by linarith
  have hx0 : 0 < x := by linarith
  have hx2 : x ^ 2 = lg := by rw [hxd]; exact Real.sq_sqrt hlg0.le
  have hxlg : x ≤ lg := by nlinarith
  have hlog : Real.log lg ≤ 2 * x := by
    have h2 : Real.log lg = 2 * Real.log x := by
      rw [← hx2, Real.log_pow, Nat.cast_ofNat]
    have h3 := Real.log_le_sub_one_of_pos hx0
    linarith
  have hd : cutoffD K X ≤ x / 2 + 1 / 2 + 2 * K := by
    have h2 : cutoffD K X = (x + 1) / 2 + K * Real.log lg / x := by
      rw [cutoffD, ← hLX, ← hxd]
    have h3 : K * Real.log lg / x ≤ 2 * K := by
      rw [div_le_iff₀ hx0]
      nlinarith [mul_le_mul_of_nonneg_left hlog hK]
    linarith
  have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hsX : Real.sqrt X = Real.exp (lg / 2) := by
    rw [hLX, ← Real.log_sqrt hX.le, Real.exp_log hs0]
  have hs1 : 1 ≤ Real.sqrt X := by rw [hsX]; exact Real.one_le_exp (by linarith)
  have hy1 : 1 ≤ Real.sqrt X * Real.exp (cutoffD K X) :=
    one_le_mul_of_one_le_of_one_le hs1 (Real.one_le_exp hd0)
  have hH : (cutoffH K X : ℝ) ≤ 2 * (Real.sqrt X * Real.exp (cutoffD K X)) := by
    have h' : (cutoffH K X : ℝ) ≤ Real.sqrt X * Real.exp (cutoffD K X) + 1 :=
      (Nat.ceil_lt_add_one (by linarith)).le
    linarith
  -- the Mertens bound on [0, H_K], split at X^(1/4) = e^(L/4)
  have hMb : ∀ n ≤ cutoffH K X, |(mertens n : ℝ)| ≤
      Real.exp (lg / 4) + C₁ * (2 * (Real.sqrt X * Real.exp (cutoffD K X))) *
        Real.exp (-(3 * x / 2)) := by
    intro n hn
    have hrest : 0 ≤ C₁ * (2 * (Real.sqrt X * Real.exp (cutoffD K X))) *
        Real.exp (-(3 * x / 2)) := by positivity
    by_cases hq : (n : ℝ) ≤ Real.exp (lg / 4)
    · linarith [abs_mertens_le n]
    · have hq' : Real.exp (lg / 4) < n := not_le.mp hq
      have hn1 : 1 ≤ n := by
        have h5 : (1 : ℝ) < n := lt_of_le_of_lt (Real.one_le_exp (by linarith)) hq'
        exact_mod_cast h5.le
      have hlogn : lg / 4 < Real.log n := by
        have h5 := Real.log_lt_log (Real.exp_pos _) hq'
        rwa [Real.log_exp] at h5
      have hsq : x / 2 ≤ Real.sqrt (Real.log n) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith
      have hexp : Real.exp (-(3 * Real.sqrt (Real.log n))) ≤ Real.exp (-(3 * x / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hnH : (n : ℝ) ≤ 2 * (Real.sqrt X * Real.exp (cutoffD K X)) :=
        (by exact_mod_cast hn : (n : ℝ) ≤ cutoffH K X).trans hH
      calc |(mertens n : ℝ)| ≤ C₀ * n * Real.exp (-(3 * Real.sqrt (Real.log n))) := hC₀ n hn1
        _ ≤ C₁ * n * Real.exp (-(3 * Real.sqrt (Real.log n))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀₁ (Nat.cast_nonneg n))
              (Real.exp_pos _).le
        _ ≤ C₁ * (2 * (Real.sqrt X * Real.exp (cutoffD K X))) * Real.exp (-(3 * x / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnH hC₁0) hexp (Real.exp_pos _).le
              (by positivity)
        _ ≤ _ := by linarith [Real.exp_pos (lg / 4)]
  rw [← hLX, ← hxd]
  -- the normalized linear term
  have hq4 : Real.exp (lg / 4) / Real.sqrt X ≤ Real.exp (-(x / 4)) := by
    rw [hsX, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd4 : Real.exp (cutoffD K X) * Real.exp (-(3 * x / 2)) ≤
      Real.exp (1 / 2 + 2 * K) * Real.exp (-(x / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hBX : (Real.exp (lg / 4) + C₁ * (2 * (Real.sqrt X * Real.exp (cutoffD K X))) *
      Real.exp (-(3 * x / 2))) / Real.sqrt X ≤
      (1 + 2 * C₁ * Real.exp (1 / 2 + 2 * K)) * Real.exp (-(x / 4)) := by
    have e : (Real.exp (lg / 4) + C₁ * (2 * (Real.sqrt X * Real.exp (cutoffD K X))) *
        Real.exp (-(3 * x / 2))) / Real.sqrt X = Real.exp (lg / 4) / Real.sqrt X +
        2 * C₁ * (Real.exp (cutoffD K X) * Real.exp (-(3 * x / 2))) := by
      rw [add_div]
      congr 1
      rw [div_eq_iff hs0.ne']
      ring
    rw [e]
    calc Real.exp (lg / 4) / Real.sqrt X +
          2 * C₁ * (Real.exp (cutoffD K X) * Real.exp (-(3 * x / 2)))
        ≤ Real.exp (-(x / 4)) + 2 * C₁ * (Real.exp (1 / 2 + 2 * K) * Real.exp (-(x / 4))) :=
          add_le_add hq4 (mul_le_mul_of_nonneg_left hd4 (by positivity))
      _ = (1 + 2 * C₁ * Real.exp (1 / 2 + 2 * K)) * Real.exp (-(x / 4)) := by ring
  have hPoly : (lg + 2) * Real.exp (-(x / 4)) * x ≤ P * Real.exp (-(K * Real.log lg)) := by
    have h := poly_exp_bound (K := K) hx1
    rw [hx2, ← hPdef] at h
    have hE : Real.exp (K * Real.log lg) * Real.exp (-(K * Real.log lg)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc (lg + 2) * Real.exp (-(x / 4)) * x
        = (lg + 2) * x * Real.exp (K * Real.log lg) * Real.exp (-(x / 4)) *
            Real.exp (-(K * Real.log lg)) := by
          linear_combination (-((lg + 2) * Real.exp (-(x / 4)) * x)) * hE
      _ ≤ P * Real.exp (-(K * Real.log lg)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hlin : 2 * (lg + 2) * (Real.exp (lg / 4) + C₁ * (2 * (Real.sqrt X *
      Real.exp (cutoffD K X))) * Real.exp (-(3 * x / 2))) / Real.sqrt X ≤
      2 * (1 + 2 * C₁ * Real.exp (1 / 2 + 2 * K)) * P * Real.exp (-(K * Real.log lg)) / x := by
    rw [mul_div_assoc, le_div_iff₀ hx0]
    calc 2 * (lg + 2) * ((Real.exp (lg / 4) + C₁ * (2 * (Real.sqrt X *
          Real.exp (cutoffD K X))) * Real.exp (-(3 * x / 2))) / Real.sqrt X) * x
        ≤ 2 * (lg + 2) * ((1 + 2 * C₁ * Real.exp (1 / 2 + 2 * K)) * Real.exp (-(x / 4))) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBX (by positivity)) hx0.le
      _ = 2 * (1 + 2 * C₁ * Real.exp (1 / 2 + 2 * K)) * ((lg + 2) * Real.exp (-(x / 4)) * x) := by
          ring
      _ ≤ 2 * (1 + 2 * C₁ * Real.exp (1 / 2 + 2 * K)) * (P * Real.exp (-(K * Real.log lg))) :=
          mul_le_mul_of_nonneg_left hPoly (by positivity)
      _ = 2 * (1 + 2 * C₁ * Real.exp (1 / 2 + 2 * K)) * P * Real.exp (-(K * Real.log lg)) := by
          ring
  intro m hm
  calc 2 * (lg + 2) * |(mertens m : ℝ)| / Real.sqrt X
      ≤ 2 * (lg + 2) * (Real.exp (lg / 4) + C₁ * (2 * (Real.sqrt X *
          Real.exp (cutoffD K X))) * Real.exp (-(3 * x / 2))) / Real.sqrt X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hMb m hm) (by linarith)) hs0.le
    _ ≤ _ := hlin

/-- C17. Theorem 3.1 with the Mertens input as a hypothesis: under `MertensDecay`, for each
K ≥ 0 there is C with |J_K(X) + V*(X)/√X| ≤ C e^(−K log L)/√L = C L^(−K−1/2) for every X > 0
with L = log X ≥ 1. -/
theorem reconstruction_of_mertensDecay (hM : MertensDecay) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
        C * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) := by
  obtain ⟨C₂, hC₂⟩ := linear_at_cutoff_of_mertensDecay hM hK
  refine ⟨C₂ + 4 * Real.exp (1 / 2) + 40, ?_⟩
  intro X hX hL
  have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hL0 : 0 < Real.log X := by linarith
  have hL2 : 0 < 2 * (Real.log X + 2) := by linarith
  have hr0 : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hL0
  have hr1 : 1 ≤ Real.sqrt (Real.log X) := one_le_sqrt_log hL
  have hr2 : Real.sqrt (Real.log X) ^ 2 = Real.log X := Real.sq_sqrt hL0.le
  have hrL : Real.sqrt (Real.log X) ≤ Real.log X := by nlinarith
  have hlog0 : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hL
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = C₂ * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) := ⟨_, rfl⟩
  have hMB : ∀ n ≤ cutoffH K X,
      |(mertens n : ℝ)| ≤ Q * Real.sqrt X / (2 * (Real.log X + 2)) := by
    intro n hn
    have h := hC₂ X hX hL n hn
    rw [← hQ, div_le_iff₀ hs0] at h
    rw [le_div_iff₀ hL2]
    calc |(mertens n : ℝ)| * (2 * (Real.log X + 2))
        = 2 * (Real.log X + 2) * |(mertens n : ℝ)| := by ring
      _ ≤ Q * Real.sqrt X := h
  have h1 := abs_reconstruction_le hK hX hL hMB
  have hB : 2 * (Real.log X + 2) * (Q * Real.sqrt X / (2 * (Real.log X + 2))) / Real.sqrt X =
      Q := by
    calc 2 * (Real.log X + 2) * (Q * Real.sqrt X / (2 * (Real.log X + 2))) / Real.sqrt X
        = Q * ((2 * (Real.log X + 2)) / (2 * (Real.log X + 2))) *
            (Real.sqrt X / Real.sqrt X) := by ring
      _ = Q * 1 * 1 := by rw [div_self hL2.ne', div_self hs0.ne']
      _ = Q := by ring
  have hom : 4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log (Real.log X))) / Real.log X ≤
      4 * Real.exp (1 / 2) * Real.exp (-(K * Real.log (Real.log X))) /
        Real.sqrt (Real.log X) := by
    have he : Real.exp (-(2 * K * Real.log (Real.log X))) ≤
        Real.exp (-(K * Real.log (Real.log X))) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hK hlog0])
    calc 4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log (Real.log X))) / Real.log X
        ≤ 4 * Real.exp (1 / 2) * Real.exp (-(K * Real.log (Real.log X))) / Real.log X :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hL0.le
      _ ≤ 4 * Real.exp (1 / 2) * Real.exp (-(K * Real.log (Real.log X))) /
            Real.sqrt (Real.log X) :=
          div_le_div_of_nonneg_left (by positivity) hr0 hrL
  have heq : (C₂ + 4 * Real.exp (1 / 2) + 40) * Real.exp (-(K * Real.log (Real.log X))) /
      Real.sqrt (Real.log X) =
      Q + 4 * Real.exp (1 / 2) * Real.exp (-(K * Real.log (Real.log X))) /
        Real.sqrt (Real.log X) +
      40 * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) := by
    rw [hQ]
    ring
  linarith


/-- C17. The Vinogradov–Korobov estimate for M(t), as a hypothesis: there are c > 0 and C with
|M(n)| ≤ C n exp(−c (log n)^(3/5) (log log n)^(−1/5)) for every n ≥ 3. Proving it is item C18. -/
def VinogradovKorobovMertens : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    |(mertens n : ℝ)| ≤ C * n *
      Real.exp (-(c * Real.log n ^ (3 / 5 : ℝ) * Real.log (Real.log n) ^ (-(1 / 5 : ℝ))))

private lemma vk_exponent_ge {B c ℓ : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hℓ : (1 + 4 * B ^ 5 / c ^ 5) ^ 4 ≤ ℓ) :
    B * Real.sqrt ℓ ≤ c * ℓ ^ (3 / 5 : ℝ) * Real.log ℓ ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = 4 * B ^ 5 / c ^ 5 := ⟨_, rfl⟩
  rw [← ha_def] at hℓ
  have hc5 : c ^ 5 ≠ 0 := by positivity
  have ha : 0 < a := by rw [ha_def]; positivity
  have hca : c ^ 5 * a = 4 * B ^ 5 := by
    rw [ha_def, mul_comm, div_mul_cancel₀ _ hc5]
  have hℓ1 : 1 < ℓ := by
    have h1 : (1 : ℝ) < (1 + a) ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlog : 0 < Real.log ℓ := Real.log_pos hℓ1
  obtain ⟨p, hp⟩ : ∃ p, p = ℓ ^ (1 / 20 : ℝ) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos hℓ0 _
  have hpow : ∀ k : ℕ, p ^ k = ℓ ^ ((k : ℝ) / 20) := by
    intro k
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
    congr 1
    ring
  have hsqrt : Real.sqrt ℓ = p ^ 10 := by
    rw [hpow, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have h35 : ℓ ^ (3 / 5 : ℝ) = p ^ 12 := by
    rw [hpow]
    congr 1
    norm_num
  have h14 : ℓ ^ (1 / 4 : ℝ) = p ^ 5 := by
    rw [hpow]
    congr 1
    norm_num
  obtain ⟨w, hw⟩ : ∃ w, w = Real.log ℓ ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact Real.rpow_pos_of_pos hlog _
  have hw5 : w ^ 5 = Real.log ℓ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
    norm_num
  have hneg : Real.log ℓ ^ (-(1 / 5 : ℝ)) = w⁻¹ := by
    rw [Real.rpow_neg hlog.le, hw]
  have hq5 : 1 + a ≤ p ^ 5 := by
    have h1 : ((1 + a) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 1 + a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [← h14, ← h1]
    exact Real.rpow_le_rpow (by positivity) hℓ (by norm_num)
  have hl5 : w ^ 5 ≤ 4 * p ^ 5 := by
    have h1 := Real.log_le_rpow_div hℓ0.le (by norm_num : (0 : ℝ) < 1 / 4)
    rw [hw5, ← h14]
    calc Real.log ℓ ≤ ℓ ^ (1 / 4 : ℝ) / (1 / 4) := h1
      _ = 4 * ℓ ^ (1 / 4 : ℝ) := by ring
  have key : B * w ≤ c * p ^ 2 := by
    by_contra hcon
    have hlt : c * p ^ 2 < B * w := not_le.mp hcon
    have h5 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (5 : ℕ) ≠ 0)
    have h6 : B ^ 5 * w ^ 5 ≤ B ^ 5 * (4 * p ^ 5) :=
      mul_le_mul_of_nonneg_left hl5 (by positivity)
    have h7 : 0 ≤ c ^ 5 * p ^ 5 * (p ^ 5 - (1 + a)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hq5)
    have h8 : 0 < c ^ 5 * p ^ 5 := by positivity
    have h9 : c ^ 5 * a * p ^ 5 = 4 * B ^ 5 * p ^ 5 := by rw [hca]
    linarith
  rw [hsqrt, h35, hneg, show c * p ^ 12 * w⁻¹ = c * p ^ 12 / w by ring, le_div_iff₀ hw0]
  calc B * p ^ 10 * w = p ^ 10 * (B * w) := by ring
    _ ≤ p ^ 10 * (c * p ^ 2) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = c * p ^ 12 := by ring

/-- C17. The Vinogradov–Korobov estimate implies `MertensDecay`. -/
theorem mertensDecay_of_vinogradovKorobov (h : VinogradovKorobovMertens) : MertensDecay := by
  obtain ⟨c, hc, C, hC⟩ := h
  intro B hB
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (1 + 4 * B ^ 5 / c ^ 5) ^ 4 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max 3 ⌈Real.exp T⌉₊ := ⟨_, rfl⟩
  refine ⟨max (max C 0) (Real.exp (B * Real.sqrt (Real.log N))), fun n hn => ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hnN : n < N
  · have hlogn : Real.sqrt (Real.log n) ≤ Real.sqrt (Real.log N) :=
      Real.sqrt_le_sqrt (Real.log_le_log hn0 (by exact_mod_cast hnN.le))
    have hE : 1 ≤ Real.exp (B * Real.sqrt (Real.log N)) *
        Real.exp (-(B * Real.sqrt (Real.log n))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hlogn hB.le])
    calc |(mertens n : ℝ)| ≤ n := abs_mertens_le n
      _ = n * 1 := (mul_one _).symm
      _ ≤ n * (Real.exp (B * Real.sqrt (Real.log N)) *
            Real.exp (-(B * Real.sqrt (Real.log n)))) := mul_le_mul_of_nonneg_left hE hn0.le
      _ = Real.exp (B * Real.sqrt (Real.log N)) * n *
            Real.exp (-(B * Real.sqrt (Real.log n))) := by ring
      _ ≤ max (max C 0) (Real.exp (B * Real.sqrt (Real.log N))) * n *
            Real.exp (-(B * Real.sqrt (Real.log n))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))
            (Real.exp_pos _).le
  · have hnN' : N ≤ n := not_lt.mp hnN
    have hn3 : 3 ≤ n := le_trans (by rw [hN]; exact le_max_left _ _) hnN'
    have hexpT : Real.exp T ≤ n := by
      have h1 : Real.exp T ≤ (⌈Real.exp T⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈Real.exp T⌉₊ ≤ n := le_trans (by rw [hN]; exact le_max_right _ _) hnN'
      exact h1.trans (by exact_mod_cast h2)
    have hlogT : T ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hexpT
    have hkey := vk_exponent_ge (ℓ := Real.log n) hB hc (by rw [← hT]; exact hlogT)
    have hexp : Real.exp (-(c * Real.log n ^ (3 / 5 : ℝ) *
        Real.log (Real.log n) ^ (-(1 / 5 : ℝ)))) ≤
        Real.exp (-(B * Real.sqrt (Real.log n))) :=
      Real.exp_le_exp.mpr (by linarith)
    calc |(mertens n : ℝ)| ≤ C * n * Real.exp (-(c * Real.log n ^ (3 / 5 : ℝ) *
          Real.log (Real.log n) ^ (-(1 / 5 : ℝ)))) := hC n hn3
      _ ≤ max C 0 * n * Real.exp (-(c * Real.log n ^ (3 / 5 : ℝ) *
          Real.log (Real.log n) ^ (-(1 / 5 : ℝ)))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
            (Real.exp_pos _).le
      _ ≤ max C 0 * n * Real.exp (-(B * Real.sqrt (Real.log n))) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hC0 (Nat.cast_nonneg n))
      _ ≤ max (max C 0) (Real.exp (B * Real.sqrt (Real.log N))) * n *
            Real.exp (-(B * Real.sqrt (Real.log n))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
            (Real.exp_pos _).le

/-- C17. Theorem 3.1 with the Vinogradov–Korobov estimate as a hypothesis: for each K ≥ 0
there is C with |J_K(X) + V*(X)/√X| ≤ C e^(−K log L)/√L = C L^(−K−1/2) for every X > 0 with
L = log X ≥ 1. -/
theorem reconstruction_of_vinogradovKorobov (h : VinogradovKorobovMertens) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
        C * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) :=
  reconstruction_of_mertensDecay (mertensDecay_of_vinogradovKorobov h) hK

/-! ### Reconstruction with the finite maximum of the Mertens function -/

/-- The ordinary square in (3.3) makes the residue contribution nonnegative. -/
theorem criticalI_le_quadJ (X : ℝ) (H : ℕ) (T : ℝ) :
    criticalI X H T ≤ quadJ X H T := by
  have := residueConst_pos
  unfold quadJ
  exact le_add_of_nonneg_right (by positivity)

/-- The finite truncation error with the actual maximum, for arbitrary cutoffs. -/
theorem abs_quadJ_add_smoothV_div_le_max {X A T : ℝ} (hX : 1 ≤ X) (hA : 1 < A) (hT : 0 < T)
    {H : ℕ} (hH : 1 ≤ H) :
    |quadJ X H T + smoothV X / Real.sqrt X| ≤
      (2 * (Real.log X + 2) * (Finset.range (H + 1)).sup' Finset.nonempty_range_add_one
        (fun n => |(mertens n : ℝ)|) +
        ‖riemannZeta A‖ * ‖riemannZeta ((A : ℂ) + 1)‖ * Real.exp (A ^ 2 / 2) *
          X ^ A * (H : ℝ) ^ (2 * (1 - A)) / (A - 1) ^ 2) / Real.sqrt X +
        20 * H * Real.exp (-(1 / 2) * T ^ 2) / T :=
  abs_quadJ_add_smoothV_div_le hX hA hT hH fun n hn =>
    Finset.le_sup' (fun n => |(mertens n : ℝ)|) (Finset.mem_range.mpr (by omega))

/-- At (3.4), the linear term needs only the maximum over the explicit finite range. -/
theorem abs_reconstruction_le_max {K X : ℝ} (hK : 0 ≤ K) (hX : 0 < X) (hL : 1 ≤ Real.log X) :
    |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
      2 * (Real.log X + 2) * (Finset.range (cutoffH K X + 1)).sup'
        Finset.nonempty_range_add_one (fun n => |(mertens n : ℝ)|) / Real.sqrt X +
        4 * Real.exp (1 / 2) * Real.exp (-(2 * K * Real.log (Real.log X))) / Real.log X +
        40 * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) :=
  abs_reconstruction_le hK hX hL fun n hn =>
    Finset.le_sup' (fun n => |(mertens n : ℝ)|) (Finset.mem_range.mpr (by omega))

end
end Farey
