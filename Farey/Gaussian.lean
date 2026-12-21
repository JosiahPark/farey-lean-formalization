import Farey.Mellin
import Mathlib.Probability.Distributions.Gaussian.Real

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

end
end Farey
