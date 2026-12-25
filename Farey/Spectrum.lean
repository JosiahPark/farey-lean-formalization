import Farey.MeanSquare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# F2 · Spectral input (Lemma 7.2)

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 7.2, Lemma 7.2 and its proof. Item F2 is split
into F5 (mean values of trigonometric polynomials, this part), F6 (the spectral constant κ_F),
F7 (the transfer of Ng's mean-square approximation from M to F, (7.11)) and the assembly F2
((7.12), I_F(X) ~ κ_F log X).

## Proved here (F5)

For a finite set s of real frequencies and coefficients c, with P(u) = ∑_{γ∈s} c(γ) e^{iγu}
(`trigPoly`):

* `abs_integral_trigPoly_sq_sub_le`: |∫₀^Y |P(u)|² du − Y ∑_{γ∈s} |c(γ)|²| ≤ K for every Y, with
  K = ∑_{γ ≠ γ'} |c(γ)| |c(γ')| · 2/|γ − γ'| independent of Y;
* `tendsto_mean_sq_trigPoly`: hence (1/Y) ∫₀^Y |P(u)|² du → ∑_{γ∈s} |c(γ)|² as Y → ∞, the
  statement "distinct frequencies in each finite polynomial satisfy lim ‖P_T‖_Y² = κ_{F,T}" in
  the proof of Lemma 7.2.
-/

namespace Farey
noncomputable section

open Complex Finset Filter Topology

/-- F5. The trigonometric polynomial P(u) = ∑_{γ∈s} c(γ) e^{iγu}. -/
def trigPoly (s : Finset ℝ) (c : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ γ ∈ s, c γ * Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I)

private lemma conj_exp_ofReal_mul_I (x : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  first
  | (push_cast; ring)
  | simp
  | ring

private lemma exp_ofReal_mul_I_mul (a b : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  first
  | (push_cast; ring)
  | simp
  | ring

private lemma norm_exp_ofReal_mul_I' (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private lemma ofReal_norm_sq (z : ℂ) : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- |∫₀^Y e^{iδu} du| ≤ 2/|δ| for δ ≠ 0. -/
private lemma norm_integral_exp_le {δ : ℝ} (hδ : δ ≠ 0) (Y : ℝ) :
    ‖∫ u in (0 : ℝ)..Y, Complex.exp (((δ * u : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / |δ| := by
  have hc : (δ : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ) Complex.I_ne_zero
  have hfun : (fun u : ℝ => Complex.exp (((δ * u : ℝ) : ℂ) * Complex.I)) =
      fun u : ℝ => Complex.exp ((δ : ℂ) * Complex.I * u) := by
    funext u
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex hc]
  have h1 : ‖Complex.exp ((δ : ℂ) * Complex.I * Y)‖ = 1 := by
    rw [show (δ : ℂ) * Complex.I * Y = ((δ * Y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact norm_exp_ofReal_mul_I' _
  have h0 : ‖Complex.exp ((δ : ℂ) * Complex.I * ((0 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_one]
  have hn : ‖(δ : ℂ) * Complex.I‖ = |δ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_div, hn]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [h1, h0]; norm_num))
    (abs_nonneg δ)

private lemma continuous_exp_freq (δ : ℝ) :
    Continuous fun u : ℝ => Complex.exp (((δ * u : ℝ) : ℂ) * Complex.I) := by
  fun_prop

/-- F5. The bound K = ∑_{γ ≠ γ'} |c(γ)| |c(γ')| · 2/|γ − γ'|. -/
def trigPolyBound (s : Finset ℝ) (c : ℝ → ℂ) : ℝ :=
  ∑ γ ∈ s, ∑ γ' ∈ s, if γ = γ' then 0 else ‖c γ‖ * ‖c γ'‖ * (2 / |γ - γ'|)

/-- F5. |∫₀^Y |P(u)|² du − Y ∑_{γ∈s} |c(γ)|²| ≤ K, uniformly in Y. -/
theorem abs_integral_trigPoly_sq_sub_le (s : Finset ℝ) (c : ℝ → ℂ) (Y : ℝ) :
    |(∫ u in (0 : ℝ)..Y, ‖trigPoly s c u‖ ^ 2) - Y * ∑ γ ∈ s, ‖c γ‖ ^ 2| ≤
      trigPolyBound s c := by
  -- the pointwise expansion of |P(u)|²
  have hpt : ∀ u : ℝ, (((‖trigPoly s c u‖ ^ 2 : ℝ)) : ℂ) =
      ∑ γ ∈ s, ∑ γ' ∈ s, c γ * (starRingEnd ℂ) (c γ') *
        Complex.exp ((((γ - γ') * u : ℝ)) * Complex.I) := by
    intro u
    rw [ofReal_norm_sq, trigPoly, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
    rw [map_mul, conj_exp_ofReal_mul_I]
    have h := exp_ofReal_mul_I_mul (γ * u) (-(γ' * u))
    rw [show γ * u + -(γ' * u) = (γ - γ') * u by ring] at h
    rw [← h]
    ring
  have hint : ∀ γ γ' : ℝ, IntervalIntegrable
      (fun u : ℝ => c γ * (starRingEnd ℂ) (c γ') * Complex.exp ((((γ - γ') * u : ℝ)) * Complex.I))
      MeasureTheory.volume 0 Y :=
    fun γ γ' => (continuous_const.mul (continuous_exp_freq (γ - γ'))).intervalIntegrable _ _
  have hI : (((∫ u in (0 : ℝ)..Y, ‖trigPoly s c u‖ ^ 2 : ℝ)) : ℂ) =
      ∑ γ ∈ s, ∑ γ' ∈ s, c γ * (starRingEnd ℂ) (c γ') *
        ∫ u in (0 : ℝ)..Y, Complex.exp ((((γ - γ') * u : ℝ)) * Complex.I) := by
    have h1 : (((∫ u in (0 : ℝ)..Y, ‖trigPoly s c u‖ ^ 2 : ℝ)) : ℂ) =
        ∫ u in (0 : ℝ)..Y, (((‖trigPoly s c u‖ ^ 2 : ℝ)) : ℂ) :=
      intervalIntegral.integral_ofReal.symm
    rw [h1, intervalIntegral.integral_congr fun u _ => hpt u]
    have h2 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (a := 0) (b := Y)
      (s := s) (f := fun γ u => ∑ γ' ∈ s, c γ * (starRingEnd ℂ) (c γ') *
        Complex.exp ((((γ - γ') * u : ℝ)) * Complex.I))
      (fun γ _ => by
        have h := IntervalIntegrable.sum s fun γ' _ => hint γ γ'
        rw [Finset.sum_fn] at h
        exact h)
    try simp only at h2
    rw [h2]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have h3 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (a := 0) (b := Y)
      (s := s) (f := fun γ' u => c γ * (starRingEnd ℂ) (c γ') *
        Complex.exp ((((γ - γ') * u : ℝ)) * Complex.I))
      (fun γ' _ => hint γ γ')
    try simp only at h3
    rw [h3]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  -- the diagonal
  have hdiag : ((Y * ∑ γ ∈ s, ‖c γ‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ s, ∑ γ' ∈ s, if γ = γ' then c γ * (starRingEnd ℂ) (c γ') * (Y : ℂ) else 0 := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [Finset.sum_ite_eq s γ (fun γ' => c γ * (starRingEnd ℂ) (c γ') * (Y : ℂ)), if_pos hγ,
      ← ofReal_norm_sq]
    push_cast
    ring
  have hdiff : (((∫ u in (0 : ℝ)..Y, ‖trigPoly s c u‖ ^ 2) - Y * ∑ γ ∈ s, ‖c γ‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ s, ∑ γ' ∈ s, (c γ * (starRingEnd ℂ) (c γ') *
        (∫ u in (0 : ℝ)..Y, Complex.exp ((((γ - γ') * u : ℝ)) * Complex.I)) -
          if γ = γ' then c γ * (starRingEnd ℂ) (c γ') * (Y : ℂ) else 0) := by
    rw [Complex.ofReal_sub, hI, hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, trigPolyBound]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ' _ => ?_)
  by_cases h : γ = γ'
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hz : ∫ u in (0 : ℝ)..Y, Complex.exp ((((γ - γ) * u : ℝ)) * Complex.I) = Y := by
      simp
    rw [hz, sub_self, norm_zero]
  · rw [if_neg h, if_neg h, sub_zero, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_integral_exp_le (sub_ne_zero.mpr h) Y)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- F5. (1/Y) ∫₀^Y |P(u)|² du → ∑_{γ∈s} |c(γ)|² as Y → ∞. -/
theorem tendsto_mean_sq_trigPoly (s : Finset ℝ) (c : ℝ → ℂ) :
    Tendsto (fun Y : ℝ => (1 / Y) * ∫ u in (0 : ℝ)..Y, ‖trigPoly s c u‖ ^ 2) atTop
      (𝓝 (∑ γ ∈ s, ‖c γ‖ ^ 2)) := by
  have hK : Tendsto (fun Y : ℝ => trigPolyBound s c / Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h0 : Tendsto (fun Y : ℝ =>
      (1 / Y) * (∫ u in (0 : ℝ)..Y, ‖trigPoly s c u‖ ^ 2) - ∑ γ ∈ s, ‖c γ‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    have hb := abs_integral_trigPoly_sq_sub_le s c Y
    rw [Real.norm_eq_abs]
    have he : (1 / Y) * (∫ u in (0 : ℝ)..Y, ‖trigPoly s c u‖ ^ 2) - ∑ γ ∈ s, ‖c γ‖ ^ 2 =
        ((∫ u in (0 : ℝ)..Y, ‖trigPoly s c u‖ ^ 2) - Y * ∑ γ ∈ s, ‖c γ‖ ^ 2) / Y := by
      field_simp
    rw [he, abs_div, abs_of_pos hY]
    exact div_le_div_of_nonneg_right hb hY.le
  have h1 := h0.add_const (∑ γ ∈ s, ‖c γ‖ ^ 2)
  rw [zero_add] at h1
  exact h1.congr fun Y => sub_add_cancel _ _

end
end Farey
