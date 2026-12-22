import Farey.Reciprocal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The explicit smoothed estimate, Theorem 5.2 -/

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

end
end Farey
