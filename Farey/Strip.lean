import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.PSeries

/-!
# C6 · Zeta in the strip

Source: arXiv:2612.25953v1, proof of Theorem 3.1, paragraph "The quadratic term": on the line
Re s = 1/2 one has |ζ(s+1)| ≤ 3 and |ζ(s)/s| ≤ |s−1|⁻¹ + 2 ≤ 4 "from the integral
representation of ζ", and the horizontal sides of the contour shift vanish by Gaussian decay,
which needs at most polynomial growth of ζ.

With `fractIntegral s = ∫₁^∞ {x} x^(−s−1) dx` this file proves:

* `zeta_eq_fractIntegral`: ζ(s) = s/(s−1) − s · fractIntegral s for Re s > 0 and s ≠ 1.
  For Re s > 1 this is Abel summation (Mathlib's `LSeries_eq_mul_integral` with coefficients 1).
  It is continued to Re s > 0 by the identity theorem, applied on the half-plane to Mathlib's
  entire function `riemannZeta₁` = (s−1)ζ(s) and to s − s(s−1) · fractIntegral s, which is
  holomorphic there because fractIntegral is a Mellin transform of a bounded function supported
  on [1, ∞) (`differentiableAt_fractIntegral`).
* `norm_fractIntegral_le`: |fractIntegral s| ≤ 1/Re s for Re s > 0.
* `norm_zeta_div_le`: |ζ(s)/s| ≤ |s−1|⁻¹ + 1/Re s for Re s > 0, s ≠ 1. On Re s = 1/2 this gives
  `norm_zeta_div_le_of_re_eq_half` (|ζ(s)/s| ≤ |s−1|⁻¹ + 2) and `norm_zeta_div_le_four` (≤ 4).
* `norm_zeta_le_of_one_lt_re`: |ζ(s)| ≤ Re s/(Re s − 1) for Re s > 1, hence
  `norm_zeta_add_one_le_three`: |ζ(s+1)| ≤ 3 whenever Re s ≥ 1/2 (in particular on Re s = 1/2,
  and on the whole rectangle crossed by the contour shift).
* `norm_zeta_le_mul`: |ζ(s)| ≤ |s|(|s−1|⁻¹ + 1/Re s) for Re s > 0, s ≠ 1, and
  `norm_zeta_le_three_mul`: |ζ(s)| ≤ 3|s| for Re s ≥ 1/2 and |Im s| ≥ 1. This is the linear
  growth "away from s = 1" required for the horizontal sides. It holds on the whole half-plane
  Re s ≥ 1/2, not only on the strip 1/2 ≤ Re s ≤ 2 named in the roadmap.

Not proved here: the contour shift itself, its residue at s = 1 and the vertical-tail bound
(item C7), which will use these estimates.
-/

namespace Farey
open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable section

/-- The integral ∫₁^∞ {x} x^(−s−1) dx in the integral representation of ζ. -/
def fractIntegral (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

private lemma norm_fract_ofReal_le (x : ℝ) : ‖((Int.fract x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
  exact (Int.fract_lt_one x).le

private lemma measurable_fract_ofReal : Measurable fun x : ℝ => ((Int.fract x : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp measurable_fract

theorem integrableOn_fractIntegrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt
      (by simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith) zero_lt_one
  exact Integrable.bdd_mul hint measurable_fract_ofReal.aestronglyMeasurable
    (ae_of_all _ norm_fract_ofReal_le)

/-- Abel summation for ζ with coefficients 1, for Re s > 1. -/
private lemma zeta_eq_floor_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    isBigO_of_le _ fun n => by simp
  have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs
    (LSeriesSummable_one_iff.mpr hs) hO
  have hsum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k = (⌊t⌋₊ : ℂ) := fun t => by
    simp
  rw [LSeries_one_eq_riemannZeta hs] at h
  simp only [hsum] at h
  exact h

private lemma zeta_eq_fract_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * fractIntegral s := by
  have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) zero_lt_one
  have h2 := integrableOn_fractIntegrand (s := s) (by linarith)
  have hpt : ∀ t ∈ Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hr : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
      rw [Int.self_sub_fract, ← Int.natCast_floor_eq_floor (by linarith : (0 : ℝ) ≤ t),
        Int.cast_natCast]
    have hfl : (⌊t⌋₊ : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, hr, Complex.ofReal_sub]
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * (t : ℂ) := by
      rw [show -s = -(s + 1) + 1 by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]
    rw [hfl, hpow]
    ring
  rw [zeta_eq_floor_integral hs, setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_sub h1 h2,
    integral_Ioi_cpow_of_lt (a := -s) (by rw [Complex.neg_re]; linarith) zero_lt_one,
    fractIntegral, Complex.ofReal_one, Complex.one_cpow]
  have e : -(1 : ℂ) / (-s + 1) = 1 / (s - 1) := by
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  rw [e]
  ring

/-- The integrand of `fractIntegral` as a function on (0, ∞), for the Mellin transform. -/
private def fractTail : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun x => ((Int.fract x : ℝ) : ℂ)

private lemma norm_fractTail_le (x : ℝ) : ‖fractTail x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [fractTail, Set.indicator_of_mem hx]
    exact norm_fract_ofReal_le x
  · rw [fractTail, Set.indicator_of_notMem hx, norm_zero]
    exact zero_le_one

private lemma fractIntegral_eq_mellin (s : ℂ) : fractIntegral s = mellin fractTail (-s) := by
  have h : ∀ x : ℝ, (x : ℂ) ^ (-s - 1) • fractTail x =
      (Ioi (1 : ℝ)).indicator
        (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) x := by
    intro x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · simp only [fractTail, Set.indicator_of_mem hx, smul_eq_mul]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · simp only [fractTail, Set.indicator_of_notMem hx, smul_zero]
  rw [mellin, fractIntegral]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

private lemma differentiableAt_mellin_fractTail {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin fractTail) (-s) := by
  have hmeas : Measurable fractTail := measurable_fract_ofReal.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn fractTail (Ioi 0) := by
    have hli : LocallyIntegrable fractTail := fun x =>
      ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
        Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne hmeas.aestronglyMeasurable
          (ae_of_all _ norm_fractTail_le)⟩
    exact hli.locallyIntegrableOn _
  refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) hloc ?_ ?_ ?_ ?_
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact norm_fractTail_le x
  · rw [Complex.neg_re]
    linarith
  · refine IsBigO.of_bound 0 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx
    have hx' : x ∉ Ioi (1 : ℝ) := fun h => lt_asymm (show x < 1 from hx) (show 1 < x from h)
    simp only [fractTail, Set.indicator_of_notMem hx', norm_zero, zero_mul, le_refl]
  · rw [Complex.neg_re]
    linarith

theorem differentiableAt_fractIntegral {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ fractIntegral s := by
  have h : fractIntegral = fun z => mellin fractTail (-z) := funext fractIntegral_eq_mellin
  have hneg : DifferentiableAt ℂ (fun z : ℂ => -z) s := by fun_prop
  rw [h]
  exact DifferentiableAt.fun_comp' (f := fun z : ℂ => -z) s (differentiableAt_mellin_fractTail hs)
    hneg

/-- The integral representation ζ(s) = s/(s−1) − s ∫₁^∞ {x} x^(−s−1) dx on Re s > 0, s ≠ 1. -/
theorem zeta_eq_fractIntegral {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * fractIntegral s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun z => z - z * (z - 1) * fractIntegral z)
      {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    have hF : DifferentiableAt ℂ fractIntegral z := differentiableAt_fractIntegral hz
    have hd : DifferentiableAt ℂ (fun z => z - z * (z - 1) * fractIntegral z) z := by
      fun_prop
    exact hd.differentiableWithinAt
  have hev : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] fun z => z - z * (z - 1) * fractIntegral z := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    have hz' : 1 < z.re := hz
    have hz1 : z ≠ 1 := by
      rintro rfl
      norm_num at hz'
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have key : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ hz1', one_mul]
    rw [key, zeta_eq_fract_of_one_lt hz']
    linear_combination z * mul_inv_cancel₀ hz1'
  have hEq := hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) hev
  have h1 : riemannZeta₁ s = s - s * (s - 1) * fractIntegral s :=
    hEq (show s ∈ {z : ℂ | 0 < z.re} from hs)
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, h1]
  linear_combination (-(s * fractIntegral s)) * mul_inv_cancel₀ hs1'

private lemma norm_fractIntegrand_le {s : ℂ} {x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) :
    ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ x ^ (-s.re - 1) := by
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hre : (-(s + 1)).re = -s.re - 1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    ring
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) (norm_fract_ofReal_le x)

/-- |∫₁^∞ {x} x^(−s−1) dx| ≤ 1/Re s. -/
theorem norm_fractIntegral_le {s : ℂ} (hs : 0 < s.re) : ‖fractIntegral s‖ ≤ 1 / s.re := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hle : ‖fractIntegral s‖ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-s.re - 1) := by
    rw [fractIntegral]
    exact norm_integral_le_of_norm_le hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => norm_fractIntegrand_le hx)
  rw [integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) zero_lt_one, Real.one_rpow,
    show -s.re - 1 + 1 = -s.re by ring, div_neg, neg_div, neg_neg] at hle
  exact hle

/-- |ζ(s)/s| ≤ |s−1|⁻¹ + 1/Re s for Re s > 0 and s ≠ 1. -/
theorem norm_zeta_div_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s / s‖ ≤ ‖s - 1‖⁻¹ + 1 / s.re := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hdiv : riemannZeta s / s = (s - 1)⁻¹ - fractIntegral s := by
    rw [zeta_eq_fractIntegral hs hs1]
    linear_combination ((s - 1)⁻¹ - fractIntegral s) * mul_inv_cancel₀ hs0
  rw [hdiv, ← norm_inv]
  linarith [norm_sub_le (s - 1)⁻¹ (fractIntegral s), norm_fractIntegral_le hs]

/-- On Re s = 1/2: |ζ(s)/s| ≤ |s−1|⁻¹ + 2. -/
theorem norm_zeta_div_le_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) :
    ‖riemannZeta s / s‖ ≤ ‖s - 1‖⁻¹ + 2 := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  have h := norm_zeta_div_le (by rw [hs]; norm_num) hs1
  rwa [hs, one_div_one_div] at h

/-- On Re s = 1/2: |ζ(s)/s| ≤ 4. -/
theorem norm_zeta_div_le_four {s : ℂ} (hs : s.re = 1 / 2) : ‖riemannZeta s / s‖ ≤ 4 := by
  have h := norm_zeta_div_le_of_re_eq_half hs
  have hre : (1 : ℝ) / 2 ≤ ‖s - 1‖ := by
    have h1 := Complex.abs_re_le_norm (s - 1)
    have h2 : (s - 1).re = -(1 / 2) := by
      rw [Complex.sub_re, Complex.one_re, hs]
      norm_num
    rwa [h2, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  have hinv : ‖s - 1‖⁻¹ ≤ 2 := by
    calc ‖s - 1‖⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) hre
      _ = 2 := by norm_num
  linarith

/-- |ζ(s)| ≤ Re s/(Re s − 1) for Re s > 1, from the Dirichlet series and the integral
representation at the real point Re s. -/
theorem norm_zeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ s.re / (s.re - 1) := by
  have hsum : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s.re := by
    exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have hnorm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = 1 / ((n : ℝ) + 1) ^ s.re := by
    intro n
    have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by simp
    rw [hc, norm_div, norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos (x := (n : ℝ) + 1) (by positivity)]
  have hle : ‖riemannZeta s‖ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    calc ‖∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s‖ ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ :=
          norm_tsum_le_tsum_norm (hsum.congr fun n => (hnorm n).symm)
      _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := tsum_congr hnorm
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hs
  have hζ : riemannZeta (s.re : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hσ, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow (x := (n : ℝ) + 1) (by positivity)]
    simp
  have hpt : ∀ x ∈ Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-((s.re : ℂ) + 1)) =
      ((Int.fract x * x ^ (-s.re - 1) : ℝ) : ℂ) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans zero_lt_one hx1)
    have he : ((-s.re - 1 : ℝ) : ℂ) = -((s.re : ℂ) + 1) := by
      rw [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0, he]
  have hG : fractIntegral (s.re : ℂ) =
      ((∫ x in Ioi (1 : ℝ), Int.fract x * x ^ (-s.re - 1) : ℝ) : ℂ) := by
    rw [fractIntegral, setIntegral_congr_fun measurableSet_Ioi hpt, integral_complex_ofReal]
  have hGnn : 0 ≤ ∫ x in Ioi (1 : ℝ), Int.fract x * x ^ (-s.re - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (Int.fract_nonneg x)
        (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one (show (1 : ℝ) < x from hx))) _)
  have hreal := zeta_eq_fract_of_one_lt hσ
  rw [hζ, hG] at hreal
  have hR : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re) =
      s.re / (s.re - 1) - s.re * ∫ x in Ioi (1 : ℝ), Int.fract x * x ^ (-s.re - 1) := by
    exact_mod_cast hreal
  have hpos : 0 < s.re := by linarith
  calc ‖riemannZeta s‖ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := hle
    _ = s.re / (s.re - 1) - s.re * ∫ x in Ioi (1 : ℝ), Int.fract x * x ^ (-s.re - 1) := hR
    _ ≤ s.re / (s.re - 1) := sub_le_self _ (mul_nonneg hpos.le hGnn)

/-- |ζ(s+1)| ≤ 3 for Re s ≥ 1/2, in particular on the line Re s = 1/2. -/
theorem norm_zeta_add_one_le_three {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖riemannZeta (s + 1)‖ ≤ 3 := by
  have h1 : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hpos : 0 < s.re := by linarith
  refine (norm_zeta_le_of_one_lt_re h1).trans ?_
  rw [Complex.add_re, Complex.one_re, add_sub_cancel_right, div_le_iff₀ hpos]
  linarith

/-- Linear growth: |ζ(s)| ≤ |s|(|s−1|⁻¹ + 1/Re s) for Re s > 0 and s ≠ 1. -/
theorem norm_zeta_le_mul {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (‖s - 1‖⁻¹ + 1 / s.re) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have h := norm_zeta_div_le hs hs1
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hs0)] at h
  calc ‖riemannZeta s‖ ≤ (‖s - 1‖⁻¹ + 1 / s.re) * ‖s‖ := h
    _ = ‖s‖ * (‖s - 1‖⁻¹ + 1 / s.re) := mul_comm _ _

/-- Away from s = 1: |ζ(s)| ≤ 3|s| for Re s ≥ 1/2 and |Im s| ≥ 1. -/
theorem norm_zeta_le_three_mul {s : ℂ} (hs : 1 / 2 ≤ s.re) (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 * ‖s‖ := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at him
  have hpos : 0 < s.re := by linarith
  have hn : 1 ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at h
    linarith
  have h2 : ‖s - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have h3 : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  calc ‖riemannZeta s‖ ≤ ‖s‖ * (‖s - 1‖⁻¹ + 1 / s.re) := norm_zeta_le_mul hpos hs1
    _ ≤ ‖s‖ * 3 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)
    _ = 3 * ‖s‖ := mul_comm _ _

end

end Farey
