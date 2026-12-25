import Farey.Reciprocal
import Farey.PowerSaving
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# E3 · The explicit smoothed estimate, Theorem 5.2

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 5, Theorem 5.2.

With L = log X, B(L) = 16 + 9 log(4L) (`smoothBexp`), M(L) = 2B(L) + 1 (`smoothMexp`) and
`smoothMajor L` = 20^B (5 + √(2M))^M:

* `abs_smoothV_le_of_rh`: under RH, for log X ≥ 1, |V*(X)| ≤ (6e³/√π) √X · `smoothMajor` (log X).
* `abs_smoothV_div_sqrt_le_of_rh`: hence |V*(X)|/√X ≤ 100 · `smoothMajor` (log X), (5.5).
* `abs_quadJ_le_of_rh`: with Theorem 3.1 under RH (H1, `reconstruction_of_rh`), for K ≥ 0 there
  is C_K with |J_K(X)| ≤ 100 · `smoothMajor` (log X) + C_K e^(−K log log X)/√(log X) for
  log X ≥ 1.
* `abs_quadJ_le_exp_of_rh`: hence, as in (5.6), there is C with
  |J_K(X)| ≤ exp(9 log log X · log log log X + C log log X) for log X ≥ e, that is
  |J_K(X)| ≤ exp{9 log log X log log log X + O_K(log log X)}.

Proof. Under RH the integrand e^(s²/2) V̂(s) X^s of the Gaussian Mellin inversion (C1) is
holomorphic on Re s > 1/2 and, by the local reciprocal bound (E2) and `gaussian_power_bound`, at
most 6e² X^σ `smoothMajor` L e^(−t²/4) on 1/2 + 1/L ≤ σ ≤ 2. Shift the line Re s = 2 to
σ = 1/2 + 1/L (C13): X^σ = e√X and ∫ e^(−t²/4) dt = 2√π give |V*(X)| ≤ (2π)⁻¹ · 6e² · e√X ·
`smoothMajor` L · 2√π = (6e³/√π) √X `smoothMajor` L, and 6e³/√π < 68.1 < 100.
-/

namespace Farey
noncomputable section

open MeasureTheory Filter
open scoped Topology

def smoothBexp (L : ℝ) := 16 + 9 * Real.log (4 * L)
def smoothMexp (L : ℝ) := 2 * smoothBexp L + 1
def smoothMajor (L : ℝ) :=
  (20 : ℝ) ^ smoothBexp L * (5 + Real.sqrt (2 * smoothMexp L)) ^ smoothMexp L

/-- The polynomial factor can be absorbed by half the Gaussian. -/
theorem gaussian_power_bound {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    Real.exp (-(1 / 2) * t ^ 2) * (|t| + 5) ^ m ≤
      (5 + Real.sqrt (2 * m)) ^ m * Real.exp (-(1 / 4) * t ^ 2) := by
  let a := Real.sqrt (2 * m)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hy : 0 < 5 + a := by positivity
  have hx : 0 < |t| + 5 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have hlin : (|t| + 5) / (5 + a) - 1 ≤ (|t| - a) / (5 + a) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hy, add_mul, div_mul_cancel₀ _ hy.ne']
    linarith
  have h : (Real.log (|t| + 5) - Real.log (5 + a)) * m ≤ t ^ 2 / 4 := by
    refine (mul_le_mul_of_nonneg_right (hlog.trans hlin) hm).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hy (by norm_num)]
    have hq : 2 * |t| * a ≤ t ^ 2 + a ^ 2 := by
      have := sq_nonneg (|t| - a)
      rw [sub_sq, sq_abs] at this
      linarith
    have he : 4 * ((|t| - a) * m) = 2 * (|t| - a) * a ^ 2 := by rw [ha2]; ring
    nlinarith [mul_le_mul_of_nonneg_right hq ha, mul_nonneg ha (sq_nonneg a)]
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private def shifted (X : ℝ) (s : ℂ) :=
  Complex.exp (s ^ 2 / 2) * signedTransform s * (X : ℂ) ^ s

private lemma shifted_diff (hrh : RiemannHypothesis) {X : ℝ} (hx : 0 < X)
    {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (shifted X) s := by
  have hn : riemannZeta s ≠ 0 := by
    intro hz
    by_cases he : s = 1
    · exact riemannZeta_ne_zero_of_one_le_re (by simp [he]) hz
    have htr : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, h⟩
      have h' := congrArg Complex.re h
      simp at h'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hs.ne' (hrh s hz htr he)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have htr := (analyticAt_signedTransform (by linarith) hn).differentiableAt
  unfold shifted
  exact ((show DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z ^ 2 / 2)) s by
    fun_prop).mul htr).mul hpow

private lemma shifted_bound (hrh : RiemannHypothesis) {X L σ : ℝ} (hx : 0 < X)
    (hL : 1 ≤ L) (hσ : 1 / 2 + 1 / L ≤ σ) (hu : σ ≤ 2) (t : ℝ) :
    ‖shifted X (contourPoint σ t)‖ ≤
      6 * Real.exp 2 * X ^ σ * smoothMajor L * Real.exp (-(1 / 4) * t ^ 2) := by
  let s := contourPoint σ t
  have hr : s.re = σ := by simp [s, contourPoint]
  have hi : s.im = t := by simp [s, contourPoint]
  have hl : 0 < L := by linarith
  have hs : 1 / 2 ≤ σ := by linarith [one_div_pos.mpr hl]
  have hs0 : 0 < σ := by linarith
  have hm : 0 ≤ smoothMexp L := by
    unfold smoothMexp smoothBexp
    linarith [Real.log_nonneg (by linarith : 1 ≤ 4 * L)]
  have hrec := local_reciprocal_polynomial (s := s) le_rfl (rh_iff_zero_upper_bound.mp hrh)
    hL (by rwa [hr]) (by rwa [hr])
  change ‖zetaReciprocal s‖ ≤ (20 : ℝ) ^ smoothBexp L * (|s.im| + 5) ^ smoothMexp L at hrec
  rw [hi] at hrec
  have hfac : shifted X s = perronWeight σ t * riemannZeta (s + 1) *
      zetaReciprocal s * (X : ℂ) ^ s := by
    by_cases he : s = 1
    · rw [shifted, he, signedTransform_one, zetaReciprocal_one]
      ring
    rw [shifted, signedTransform_eq he, zetaReciprocal_eq he, perronWeight]
    unfold s
    ring
  have hq : Real.exp (σ ^ 2 / 2) / σ ≤ Real.exp 2 * 2 := by
    rw [div_le_iff₀ hs0]
    exact (Real.exp_le_exp.mpr (by nlinarith : σ ^ 2 / 2 ≤ 2)).trans
      (by nlinarith [Real.exp_pos 2])
  change ‖shifted X s‖ ≤ _
  rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hr]
  have hp := (norm_perronWeight_le hs0 t).trans
    (mul_le_mul_of_nonneg_right hq (by positivity))
  have hz := norm_zeta_add_one_le_three (s := s) (by rwa [hr])
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hp hz (norm_nonneg _)
    (by positivity)) hrec (norm_nonneg _) (by positivity)) (by positivity : 0 ≤ X ^ σ)).trans ?_
  have h := mul_le_mul_of_nonneg_left (gaussian_power_bound hm t)
    (by positivity : 0 ≤ 6 * Real.exp 2 * X ^ σ * (20 : ℝ) ^ smoothBexp L)
  unfold smoothMajor
  convert h using 1 <;> ring

private lemma shifted_integrable (hrh : RiemannHypothesis) {X L σ : ℝ} (hx : 0 < X)
    (hL : 1 ≤ L) (hσ : 1 / 2 + 1 / L ≤ σ) (hu : σ ≤ 2) :
    Integrable (fun t => shifted X (contourPoint σ t)) := by
  have hcont : Continuous (fun t => shifted X (contourPoint σ t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd := shifted_diff hrh hx (s := contourPoint σ t) (by
      simp only [contourPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero]
      linarith [one_div_pos.mpr (by linarith : 0 < L)])
    exact hd.continuousAt.comp (f := contourPoint σ) (by unfold contourPoint; fun_prop)
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (6 * Real.exp 2 * X ^ σ * smoothMajor L)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ (shifted_bound hrh hx hL hσ hu))

/-! ## E3 · Theorem 5.2 -/

/-- X^a ≤ X^σ + X² for σ ≤ a ≤ 2 and X > 0. -/
private lemma rpow_le_add_rpow_of_mem {X a σ : ℝ} (hX : 0 < X) (ha : a ∈ Set.Icc σ 2) :
    X ^ a ≤ X ^ σ + X ^ (2 : ℝ) := by
  have h0 : 0 ≤ X ^ σ := Real.rpow_nonneg hX.le _
  have h2 : 0 ≤ X ^ (2 : ℝ) := Real.rpow_nonneg hX.le _
  rcases le_total X 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hX h ha.1
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h ha.2
    linarith

/-- 6e³/√π ≤ 100. -/
private lemma six_exp_three_div_sqrt_pi_le : 6 * Real.exp 3 / Real.sqrt Real.pi ≤ 100 := by
  have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hs : (17 / 10 : ℝ) ≤ Real.sqrt Real.pi := by
    nlinarith [Real.pi_gt_three]
  have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he : Real.exp 3 ≤ 21 := by
    rw [he3]
    have h1 := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 3
      _ ≤ 21 := by norm_num
  rw [div_le_iff₀ hs0]
  linarith

/-- E3, Theorem 5.2. Under RH, for log X ≥ 1 and L = log X,
|V*(X)| ≤ (6e³/√π) √X · `smoothMajor` L. The integrand of C1 on Re s = 2 is shifted to
σ = 1/2 + 1/L, where it is at most 6e² X^σ `smoothMajor` L e^(−t²/4), with X^σ = e√X. -/
theorem abs_smoothV_le_of_rh (hrh : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hL : 1 ≤ Real.log X) :
    |smoothV X| ≤
      6 * Real.exp 3 / Real.sqrt Real.pi * Real.sqrt X * smoothMajor (Real.log X) := by
  set L := Real.log X with hLdef
  set σ : ℝ := 1 / 2 + 1 / L with hσdef
  have hL0 : 0 < L := by linarith
  have hσ2 : σ ≤ 2 := by
    have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
    linarith
  have hσ1 : 1 / 2 < σ := by
    have : 0 < 1 / L := by positivity
    linarith
  have hM : 0 ≤ smoothMajor L := by unfold smoothMajor; positivity
  set K := 6 * Real.exp 2 * smoothMajor L with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ a ∈ Set.Icc σ 2, ∀ t : ℝ,
      ‖shifted X ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * X ^ a * Real.exp (-(1 / 4) * t ^ 2) := by
    intro a ha t
    have h := shifted_bound hrh hX hL ha.1 ha.2 t
    exact h.trans (le_of_eq (by rw [hK]; ring))
  have hdiff : DifferentiableOn ℂ (shifted X) {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2} :=
    fun s hs => (shifted_diff hrh hX (by linarith [hs.1])).differentiableWithinAt
  have hcont : ∀ a ∈ Set.Icc σ 2,
      Continuous (fun t : ℝ => shifted X ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    intro a ha
    exact hdiff.continuousOn.comp_continuous (by fun_prop) fun t => by simpa using ha
  have hint : ∀ a ∈ Set.Icc σ 2,
      Integrable (fun t : ℝ => shifted X ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    intro a ha
    exact Integrable.mono' ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (K * X ^ a)) (hcont a ha).aestronglyMeasurable (ae_of_all _ (hpt a ha))
  have hdecay : ∀ ε > 0, ∃ U₀ : ℝ, ∀ a ∈ Set.Icc σ 2, ∀ t : ℝ, U₀ ≤ |t| →
      ‖shifted X ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
    have h0 : Tendsto (fun u : ℝ => 1 / 4 * u ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
    have h1 : Tendsto (fun u : ℝ => Real.exp (-(1 / 4 * u ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h0
    have hg := h1.const_mul (K * (X ^ σ + X ^ (2 : ℝ)))
    rw [mul_zero] at hg
    refine strip_decay_of_le (T₀ := 0) hg fun a ha t _ => ?_
    have h := hpt a ha t
    rw [neg_mul, ← sq_abs t] at h
    refine h.trans ?_
    have hXa := rpow_le_add_rpow_of_mem hX ha
    have hE : 0 ≤ Real.exp (-(1 / 4 * |t| ^ 2)) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXa hK0) hE
  have hshift := integral_vertical_eq_of_differentiableOn hσ2 hdiff
    (hint σ ⟨le_rfl, hσ2⟩) (hint 2 ⟨hσ2, le_rfl⟩) hdecay
  have hline : ∀ t : ℝ, smoothIntegrand X 2 t =
      shifted X (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    have hs1 : ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    simp only [smoothIntegrand, contourPoint, shifted, signedTransform_eq hs1]
  have hV : ((smoothV X : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, shifted X ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [smoothV_eq_contour hX (by norm_num : (1 : ℝ) < 2), hshift]
    congr 1
    exact integral_congr_ae (ae_of_all _ hline)
  have hnorm : ‖∫ t : ℝ, shifted X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      K * X ^ σ * Real.sqrt (Real.pi / (1 / 4)) := by
    refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (K * X ^ σ))
      (ae_of_all _ (hpt σ ⟨le_rfl, hσ2⟩))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_gaussian]
  have h2pi : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  have habs : |smoothV X| = ‖((smoothV X : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hXσ : X ^ σ = Real.sqrt X * Real.exp 1 := by
    rw [hσdef, Real.rpow_add hX, ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX, ← hLdef,
      mul_one_div_cancel hL0.ne']
  have hsqrt : Real.sqrt (Real.pi / (1 / 4)) = 2 * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / 4) = 2 ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [habs, hV, norm_mul, h2pi]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, shifted X ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * (K * X ^ σ * Real.sqrt (Real.pi / (1 / 4))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 6 * Real.exp 3 / Real.sqrt Real.pi * Real.sqrt X * smoothMajor L := by
      rw [hXσ, hsqrt, hK, he3]
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt Real.pi := ⟨_, rfl⟩
      have hπr : Real.pi = r ^ 2 := by rw [hr, Real.sq_sqrt Real.pi_pos.le]
      have hr0 : r ≠ 0 := by rw [hr]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
      rw [← hr, hπr]
      field_simp

/-- E3, Theorem 5.2, (5.5): under RH, for log X ≥ 1,
|V*(X)|/√X ≤ 100 · 20^B (5 + √(2M))^M with L = log X, B = 16 + 9 log(4L) and M = 2B + 1. -/
theorem abs_smoothV_div_sqrt_le_of_rh (hrh : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hL : 1 ≤ Real.log X) :
    |smoothV X| / Real.sqrt X ≤ 100 * smoothMajor (Real.log X) := by
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hM : 0 ≤ smoothMajor (Real.log X) := by unfold smoothMajor; positivity
  have hc := six_exp_three_div_sqrt_pi_le
  have h := abs_smoothV_le_of_rh hrh hX hL
  rw [div_le_iff₀ hs]
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (mul_nonneg hs.le hM)]

/-- E3, Theorem 5.2, (5.6): under RH, for K ≥ 0 there is C_K with
|J_K(X)| ≤ 100 · `smoothMajor` (log X) + C_K e^(−K log log X)/√(log X) for log X ≥ 1, from (5.5)
and Theorem 3.1 under RH (H1, `reconstruction_of_rh`). -/
theorem abs_quadJ_le_of_rh (hrh : RiemannHypothesis) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X)| ≤ 100 * smoothMajor (Real.log X) +
        C * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) := by
  obtain ⟨C, hC⟩ := reconstruction_of_rh hrh hK
  refine ⟨C, fun X hX hL => ?_⟩
  have h1 := abs_le.mp (hC X hX hL)
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have h2 : |smoothV X / Real.sqrt X| ≤ 100 * smoothMajor (Real.log X) := by
    rw [abs_div, abs_of_pos hs]
    exact abs_smoothV_div_sqrt_le_of_rh hrh hX hL
  have h3 := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith [h1.1, h3.2], by linarith [h1.2, h3.1]⟩

/-! ## E3 · The asymptotic form of (5.6) -/

/-- 1 ≤ `smoothMajor` L for L ≥ 1. -/
private lemma one_le_smoothMajor {L : ℝ} (hL : 1 ≤ L) : 1 ≤ smoothMajor L := by
  have hB : 0 ≤ smoothBexp L := by
    unfold smoothBexp
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * L)]
  have hm : 0 ≤ smoothMexp L := by unfold smoothMexp; linarith
  unfold smoothMajor
  have h1 : 1 ≤ (20 : ℝ) ^ smoothBexp L := Real.one_le_rpow (by norm_num) hB
  have h2 : 1 ≤ (5 + Real.sqrt (2 * smoothMexp L)) ^ smoothMexp L :=
    Real.one_le_rpow (by linarith [Real.sqrt_nonneg (2 * smoothMexp L)]) hm
  nlinarith

/-- For L ≥ e, 100 · `smoothMajor` L ≤ exp(9 log L log log L + 500 log L): with p = log L,
B ≤ 34 + 9p, M ≤ 69 + 18p, log 20 ≤ 3 and (5 + √(2M))² ≤ 398p. -/
private lemma hundred_smoothMajor_le_exp {L : ℝ} (hL : Real.exp 1 ≤ L) :
    100 * smoothMajor L ≤
      Real.exp (9 * Real.log L * Real.log (Real.log L) + 500 * Real.log L) := by
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hpow : ∀ n : ℕ, (2.7182818283 : ℝ) ^ n ≤ Real.exp 1 ^ n := fun n =>
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (by norm_num) (hpow 2)
  have e3 : (20 : ℝ) ≤ Real.exp 3 := by
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (by norm_num) (hpow 3)
  have e5 : (100 : ℝ) ≤ Real.exp 5 := by
    rw [show Real.exp 5 = Real.exp 1 ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (by norm_num) (hpow 5)
  have e6 : (398 : ℝ) ≤ Real.exp 6 := by
    rw [show Real.exp 6 = Real.exp 1 ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (by norm_num) (hpow 6)
  have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).2 e2
  have hlog20 : Real.log 20 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).2 e3
  have hlog100 : Real.log 100 ≤ 5 := (Real.log_le_iff_le_exp (by norm_num)).2 e5
  have hlog398 : Real.log 398 ≤ 6 := (Real.log_le_iff_le_exp (by norm_num)).2 e6
  have hlog20' : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have hp1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hL
  have hB : smoothBexp L ≤ 34 + 9 * Real.log L := by
    unfold smoothBexp
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hL0.ne']
    linarith
  have hB0 : 0 ≤ smoothBexp L := by
    unfold smoothBexp
    linarith [Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ 4 * L)]
  have hm : smoothMexp L ≤ 69 + 18 * Real.log L := by unfold smoothMexp; linarith
  have hm0 : 0 ≤ smoothMexp L := by unfold smoothMexp; linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.log L := ⟨_, rfl⟩
  rw [← hp] at hp1 hB hm ⊢
  have hbase : 0 < 5 + Real.sqrt (2 * smoothMexp L) := by positivity
  have hs2 : Real.sqrt (2 * smoothMexp L) ^ 2 = 2 * smoothMexp L := Real.sq_sqrt (by linarith)
  have hsq : (5 + Real.sqrt (2 * smoothMexp L)) ^ 2 ≤ 398 * p := by
    nlinarith [sq_nonneg (5 - Real.sqrt (2 * smoothMexp L))]
  have hlp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hlp : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlb0 : 0 ≤ Real.log (5 + Real.sqrt (2 * smoothMexp L)) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (2 * smoothMexp L)])
  have hlb : 2 * Real.log (5 + Real.sqrt (2 * smoothMexp L)) ≤ 6 + Real.log p := by
    have h := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow, Real.log_mul (by norm_num : (398 : ℝ) ≠ 0)
      (by linarith : (0 : ℝ) < p).ne'] at h
    push_cast at h
    linarith
  have hexpo : Real.log 100 + Real.log 20 * smoothBexp L +
      Real.log (5 + Real.sqrt (2 * smoothMexp L)) * smoothMexp L ≤
        9 * p * Real.log p + 500 * p := by
    have h1 : Real.log 20 * smoothBexp L ≤ 3 * (34 + 9 * p) :=
      mul_le_mul hlog20 hB hB0 (by norm_num)
    have h2 : Real.log (5 + Real.sqrt (2 * smoothMexp L)) * smoothMexp L ≤
        Real.log (5 + Real.sqrt (2 * smoothMexp L)) * (69 + 18 * p) :=
      mul_le_mul_of_nonneg_left hm hlb0
    have h3 : Real.log (5 + Real.sqrt (2 * smoothMexp L)) * (69 + 18 * p) ≤
        (6 + Real.log p) / 2 * (69 + 18 * p) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  calc 100 * smoothMajor L
      = Real.exp (Real.log 100 + Real.log 20 * smoothBexp L +
          Real.log (5 + Real.sqrt (2 * smoothMexp L)) * smoothMexp L) := by
        unfold smoothMajor
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 20), Real.rpow_def_of_pos hbase,
          Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 100)]
        ring
    _ ≤ Real.exp (9 * p * Real.log p + 500 * p) := Real.exp_le_exp.mpr hexpo

/-- E3, Theorem 5.2, (5.6) in the form of the paper: under RH, for K ≥ 0 there is C with
|J_K(X)| ≤ exp(9 log log X · log log log X + C log log X) for every X > 0 with log X ≥ e, that is
|J_K(X)| ≤ exp{9 log log X log log log X + O_K(log log X)} as X → ∞. With L = log X and
p = log L, (5.5) bounds the smoothed term by exp(9p log p + 500p) and H1 bounds the
reconstruction error by a constant. -/
theorem abs_quadJ_le_exp_of_rh (hrh : RiemannHypothesis) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → Real.exp 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X)| ≤
        Real.exp (9 * Real.log (Real.log X) * Real.log (Real.log (Real.log X)) +
          C * Real.log (Real.log X)) := by
  obtain ⟨C, hC⟩ := abs_quadJ_le_of_rh hrh hK
  refine ⟨500 + Real.log (1 + |C|), fun X hX hLe => ?_⟩
  have hL1 : 1 ≤ Real.log X := le_trans (Real.one_le_exp (by norm_num)) hLe
  have hL0 : 0 < Real.log X := by linarith
  have hp1 : 1 ≤ Real.log (Real.log X) := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have hJ := hC X hX hL1
  have hM := hundred_smoothMajor_le_exp hLe
  have hM1 : 1 ≤ 100 * smoothMajor (Real.log X) := by
    have := one_le_smoothMajor hL1
    linarith
  have he : Real.exp (-(K * Real.log (Real.log X))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ Real.log (Real.log X))])
  have hs : 1 ≤ Real.sqrt (Real.log X) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hL1
  have hrem : C * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) ≤ |C| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self C)) (Real.exp_pos (-(K * Real.log (Real.log X)))).le,
      mul_nonneg (abs_nonneg C) (sub_nonneg.2 he), mul_nonneg (abs_nonneg C) (sub_nonneg.2 hs)]
  have hc0 : 0 ≤ Real.log (1 + |C|) := Real.log_nonneg (by linarith [abs_nonneg C])
  have hc1 : 0 < 1 + |C| := by linarith [abs_nonneg C]
  calc |quadJ X (cutoffH K X) (cutoffT K X)|
      ≤ 100 * smoothMajor (Real.log X) + |C| := by linarith
    _ ≤ (1 + |C|) * (100 * smoothMajor (Real.log X)) := by nlinarith [abs_nonneg C]
    _ ≤ (1 + |C|) * Real.exp (9 * Real.log (Real.log X) * Real.log (Real.log (Real.log X)) +
          500 * Real.log (Real.log X)) := mul_le_mul_of_nonneg_left hM hc1.le
    _ = Real.exp (Real.log (1 + |C|) + (9 * Real.log (Real.log X) *
          Real.log (Real.log (Real.log X)) + 500 * Real.log (Real.log X))) := by
        rw [Real.exp_add (Real.log (1 + |C|)), Real.exp_log hc1]
    _ ≤ Real.exp (9 * Real.log (Real.log X) * Real.log (Real.log (Real.log X)) +
          (500 + Real.log (1 + |C|)) * Real.log (Real.log X)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left hp1 hc0]

end
end Farey
