import Farey.MeanSquare
import Farey.Zeros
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

/-! ## F6 · The spectral constant -/

/-- F6. The ordinates γ of the zeros ρ = 1/2 + iγ of ζ on the critical line. Under RH these are
all the nontrivial zeros. -/
def zetaOrdinates : Set ℝ := {γ | riemannZeta (1 / 2 + (γ : ℂ) * I) = 0}

/-- F6. c_ρ = ζ(1 + ρ)/(ρ ζ′(ρ)) of (7.9), with ρ = 1/2 + iγ. -/
def spectralCoeff (γ : ℝ) : ℂ :=
  riemannZeta (1 + (1 / 2 + (γ : ℂ) * I)) /
    ((1 / 2 + (γ : ℂ) * I) * deriv riemannZeta (1 / 2 + (γ : ℂ) * I))

/-- F6. A compact set K in Re s > 0 that avoids 1 contains only finitely many zeros of ζ. -/
theorem finite_zeta_zeros {K : Set ℂ} (hK : IsCompact K) (hK1 : ∀ s ∈ K, 0 < s.re ∧ s ≠ 1) :
    {s : ℂ | s ∈ K ∧ riemannZeta s = 0}.Finite := by
  -- E(s) = s(1 − s)Λ₀(s) − 1 is entire, E(0) = −1, and it vanishes at the zeros of ζ in K
  have hEd : Differentiable ℂ (fun s : ℂ => s * (1 - s) * completedRiemannZeta₀ s - 1) := by
    have hΛ := differentiable_completedZeta₀
    first
      | fun_prop
      | exact ((differentiable_id.mul ((differentiable_const _).sub differentiable_id)).mul
          hΛ).sub (differentiable_const _)
  have hE0 : (fun s : ℂ => s * (1 - s) * completedRiemannZeta₀ s - 1) 0 ≠ 0 := by simp
  have hsub : ∀ s ∈ K, riemannZeta s = 0 → s * (1 - s) * completedRiemannZeta₀ s - 1 = 0 := by
    intro s hs hz
    obtain ⟨hre, hs1⟩ := hK1 s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hg : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
    have hΛ := hz.resolve_right hg
    rw [completedRiemannZeta_eq] at hΛ
    have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hΛ0 : completedRiemannZeta₀ s = 1 / s + 1 / (1 - s) := by linear_combination hΛ
    have ha : s * (1 - s) * (1 / s) = 1 - s := by
      rw [mul_comm s, mul_assoc, mul_one_div_cancel hs0, mul_one]
    have hb : s * (1 - s) * (1 / (1 - s)) = s := by
      rw [mul_assoc, mul_one_div_cancel h1s, mul_one]
    rw [hΛ0, mul_add, ha, hb]
    ring
  have hcod := AnalyticOnNhd.preimage_zero_mem_codiscrete
    (fun z _ => hEd.analyticAt z :
      AnalyticOnNhd ℂ (fun s : ℂ => s * (1 - s) * completedRiemannZeta₀ s - 1) Set.univ) hE0
  obtain ⟨hopen, hdisc⟩ := mem_codiscrete'.mp hcod
  rw [Set.preimage_compl, compl_compl] at hdisc
  rw [Set.preimage_compl, isOpen_compl_iff] at hopen
  refine ((hK.inter_right hopen).finite (hdisc.mono Set.inter_subset_right)).subset ?_
  rintro s ⟨hsK, hz⟩
  exact ⟨hsK, hsub s hsK hz⟩

/-- F6. Only finitely many ordinates satisfy |γ| ≤ T. -/
theorem finite_ordinates (T : ℝ) :
    {γ : ℝ | |γ| ≤ T ∧ riemannZeta (1 / 2 + (γ : ℂ) * I) = 0}.Finite := by
  have hcont : Continuous (fun γ : ℝ => (1 / 2 + (γ : ℂ) * I)) := by fun_prop
  have hK : IsCompact ((fun γ : ℝ => (1 / 2 + (γ : ℂ) * I)) '' Set.Icc (-T) T) :=
    isCompact_Icc.image hcont
  have hK1 : ∀ s ∈ (fun γ : ℝ => (1 / 2 + (γ : ℂ) * I)) '' Set.Icc (-T) T,
      0 < s.re ∧ s ≠ 1 := by
    rintro s ⟨γ, -, rfl⟩
    have hre : (1 / 2 + (γ : ℂ) * I).re = 1 / 2 := by simp
    refine ⟨by rw [hre]; norm_num, fun h => ?_⟩
    have := congrArg Complex.re h
    rw [hre, Complex.one_re] at this
    norm_num at this
  have hfin := finite_zeta_zeros hK hK1
  have hinj : Function.Injective (fun γ : ℝ => (1 / 2 + (γ : ℂ) * I)) := by
    intro a b hab
    have := congrArg Complex.im hab
    simpa using this
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro γ ⟨hγ, hz⟩
  exact ⟨⟨γ, abs_le.mp hγ, rfl⟩, hz⟩

/-- F6. The ordinates with |γ| ≤ T, as a finite set. -/
def zerosUpTo (T : ℝ) : Finset ℝ := (finite_ordinates T).toFinset

theorem mem_zerosUpTo {T γ : ℝ} :
    γ ∈ zerosUpTo T ↔ |γ| ≤ T ∧ riemannZeta (1 / 2 + (γ : ℂ) * I) = 0 := by
  rw [zerosUpTo, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

/-- F6. Simplicity of the zeros on the critical line. -/
def SimpleZeros : Prop := ∀ γ ∈ zetaOrdinates, deriv riemannZeta (1 / 2 + (γ : ℂ) * I) ≠ 0

/-- F6. The negative-moment hypothesis (7.6) with constant C:
J₋₁(T) = ∑_{0<γ≤T} 1/|ζ′(ρ)|² ≤ C T for T ≥ 1. -/
def NegativeMoment (C : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∑ γ ∈ (zerosUpTo T).filter (fun γ => 0 < γ),
    1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2 ≤ C * T

/-- F6. |c_ρ|² ≤ 9/(γ² |ζ′(ρ)|²) for γ ≠ 0, from |ζ(1 + ρ)| ≤ 3 (C6) and |ρ| ≥ |γ|. -/
theorem norm_spectralCoeff_sq_le {γ : ℝ} (hγ : γ ≠ 0) :
    ‖spectralCoeff γ‖ ^ 2 ≤ 9 / γ ^ 2 * (1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2) := by
  have h3 : ‖riemannZeta (1 + (1 / 2 + (γ : ℂ) * I))‖ ≤ 3 := by
    rw [add_comm]
    exact norm_zeta_add_one_le_three (by simp)
  have hρ : |γ| ≤ ‖(1 / 2 + (γ : ℂ) * I)‖ := by
    have := Complex.abs_im_le_norm (1 / 2 + (γ : ℂ) * I)
    simpa using this
  rw [spectralCoeff, norm_div, norm_mul, div_pow, mul_pow]
  by_cases hd : ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ = 0
  · rw [hd]
    simp
  have hd0 : 0 < ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
  have hγ2 : 0 < γ ^ 2 := lt_of_le_of_ne (sq_nonneg γ) (Ne.symm (pow_ne_zero 2 hγ))
  have hz2 : ‖riemannZeta (1 + (1 / 2 + (γ : ℂ) * I))‖ ^ 2 ≤ 9 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h3 2
    norm_num at this
    exact this
  have hρ2 : γ ^ 2 ≤ ‖(1 / 2 + (γ : ℂ) * I)‖ ^ 2 := by
    rw [← sq_abs γ]
    exact pow_le_pow_left₀ (abs_nonneg γ) hρ 2
  calc ‖riemannZeta (1 + (1 / 2 + (γ : ℂ) * I))‖ ^ 2 /
        (‖(1 / 2 + (γ : ℂ) * I)‖ ^ 2 * ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2)
      ≤ 9 / (γ ^ 2 * ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2) :=
        div_le_div₀ (by norm_num) hz2 (mul_pos hγ2 (pow_pos hd0 2))
          (mul_le_mul_of_nonneg_right hρ2 (sq_nonneg _))
    _ = 9 / γ ^ 2 * (1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2) := by
        rw [div_mul_div_comm, mul_one]

/-- F6. The tail: under (7.6) with constant C, ∑_{T<γ} |c_ρ|² ≤ 36C/T for T ≥ 1 (dyadic summation
over (2^j T, 2^(j+1) T]). The sum runs over the finitely many ordinates up to any height U. -/
theorem spectral_tail_le {C : ℝ} (hC : NegativeMoment C) {T : ℝ} (hT : 1 ≤ T) (U : ℝ) :
    ∑ γ ∈ (zerosUpTo U).filter (fun γ => T < γ), ‖spectralCoeff γ‖ ^ 2 ≤ 36 * C / T := by
  have hT0 : 0 < T := by linarith
  have hTne : T ≠ 0 := hT0.ne'
  have hw0 : ∀ γ : ℝ, 0 ≤ 1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2 :=
    fun γ => by positivity
  have hC0 : 0 ≤ C := by
    have h := hC 1 le_rfl
    have : 0 ≤ ∑ γ ∈ (zerosUpTo 1).filter (fun γ => 0 < γ),
        1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2 :=
      Finset.sum_nonneg fun γ _ => hw0 γ
    linarith
  -- one dyadic block (2^J T, 2^(J+1) T]
  have hblock : ∀ J : ℕ, ∑ γ ∈ (((zerosUpTo U).filter (fun γ => T < γ)).filter
      (fun γ => γ ≤ 2 ^ (J + 1) * T)).filter (fun γ => ¬ γ ≤ 2 ^ J * T),
        ‖spectralCoeff γ‖ ^ 2 ≤ 18 * C / (2 ^ J * T) := by
    intro J
    have h2J : (0 : ℝ) < 2 ^ J * T := mul_pos (pow_pos two_pos J) hT0
    have hmemB : ∀ γ ∈ (((zerosUpTo U).filter (fun γ => T < γ)).filter
        (fun γ => γ ≤ 2 ^ (J + 1) * T)).filter (fun γ => ¬ γ ≤ 2 ^ J * T),
        2 ^ J * T < γ ∧ γ ≤ 2 ^ (J + 1) * T ∧ riemannZeta (1 / 2 + (γ : ℂ) * I) = 0 := by
      intro γ hγ
      simp only [Finset.mem_filter, mem_zerosUpTo] at hγ
      exact ⟨not_le.mp hγ.2, hγ.1.2, hγ.1.1.1.2⟩
    have hpt : ∀ γ ∈ (((zerosUpTo U).filter (fun γ => T < γ)).filter
        (fun γ => γ ≤ 2 ^ (J + 1) * T)).filter (fun γ => ¬ γ ≤ 2 ^ J * T),
        ‖spectralCoeff γ‖ ^ 2 ≤
          9 / (2 ^ J * T) ^ 2 * (1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2) := by
      intro γ hγ
      obtain ⟨h1, -, -⟩ := hmemB γ hγ
      have hγ0 : 0 < γ := h2J.trans h1
      have h := norm_spectralCoeff_sq_le hγ0.ne'
      have hsq : (2 ^ J * T) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ h2J.le h1.le 2
      have h9 : 9 / γ ^ 2 ≤ 9 / (2 ^ J * T) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos h2J 2) hsq
      exact h.trans (mul_le_mul_of_nonneg_right h9 (hw0 γ))
    have hsub : (((zerosUpTo U).filter (fun γ => T < γ)).filter
        (fun γ => γ ≤ 2 ^ (J + 1) * T)).filter (fun γ => ¬ γ ≤ 2 ^ J * T) ⊆
          (zerosUpTo (2 ^ (J + 1) * T)).filter (fun γ => 0 < γ) := by
      intro γ hγ
      obtain ⟨h1, h2, h3⟩ := hmemB γ hγ
      have hγ0 : 0 < γ := h2J.trans h1
      rw [Finset.mem_filter, mem_zerosUpTo, abs_of_pos hγ0]
      exact ⟨⟨h2, h3⟩, hγ0⟩
    have hmom := hC (2 ^ (J + 1) * T) (by
      have : (1 : ℝ) ≤ 2 ^ (J + 1) := one_le_pow₀ (by norm_num)
      nlinarith)
    have hsumw := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ => hw0 γ).trans hmom
    calc ∑ γ ∈ (((zerosUpTo U).filter (fun γ => T < γ)).filter
          (fun γ => γ ≤ 2 ^ (J + 1) * T)).filter (fun γ => ¬ γ ≤ 2 ^ J * T),
          ‖spectralCoeff γ‖ ^ 2
        ≤ ∑ γ ∈ (((zerosUpTo U).filter (fun γ => T < γ)).filter
          (fun γ => γ ≤ 2 ^ (J + 1) * T)).filter (fun γ => ¬ γ ≤ 2 ^ J * T),
          9 / (2 ^ J * T) ^ 2 * (1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 9 / (2 ^ J * T) ^ 2 * ∑ γ ∈ (((zerosUpTo U).filter (fun γ => T < γ)).filter
          (fun γ => γ ≤ 2 ^ (J + 1) * T)).filter (fun γ => ¬ γ ≤ 2 ^ J * T),
          (1 / ‖deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖ ^ 2) := by rw [Finset.mul_sum]
      _ ≤ 9 / (2 ^ J * T) ^ 2 * (C * (2 ^ (J + 1) * T)) :=
          mul_le_mul_of_nonneg_left hsumw (by positivity)
      _ = 18 * C / (2 ^ J * T) := by
          rw [pow_succ]
          first
            | (field_simp; ring)
            | field_simp
  -- the blocks up to 2^J T
  have hcum : ∀ J : ℕ, ∑ γ ∈ ((zerosUpTo U).filter (fun γ => T < γ)).filter
      (fun γ => γ ≤ 2 ^ J * T), ‖spectralCoeff γ‖ ^ 2 ≤ 36 * C / T * (1 - 1 / 2 ^ J) := by
    intro J
    induction J with
    | zero =>
      have hempty : ((zerosUpTo U).filter (fun γ => T < γ)).filter
          (fun γ => γ ≤ 2 ^ 0 * T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro γ hγ
        rw [Finset.mem_filter] at hγ
        rw [pow_zero, one_mul, not_le]
        exact hγ.2
      rw [hempty, Finset.sum_empty]
      simp
    | succ J ih =>
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (((zerosUpTo U).filter (fun γ => T < γ)).filter (fun γ => γ ≤ 2 ^ (J + 1) * T))
        (fun γ => γ ≤ 2 ^ J * T) (fun γ => ‖spectralCoeff γ‖ ^ 2)
      have hle : (2 : ℝ) ^ J * T ≤ 2 ^ (J + 1) * T := by
        have := pow_pos (two_pos : (0 : ℝ) < 2) J
        rw [pow_succ]
        nlinarith
      have hff : (((zerosUpTo U).filter (fun γ => T < γ)).filter
          (fun γ => γ ≤ 2 ^ (J + 1) * T)).filter (fun γ => γ ≤ 2 ^ J * T) =
          ((zerosUpTo U).filter (fun γ => T < γ)).filter (fun γ => γ ≤ 2 ^ J * T) := by
        rw [Finset.filter_filter]
        exact Finset.filter_congr fun γ _ => ⟨fun h => h.2, fun h => ⟨h.trans hle, h⟩⟩
      rw [hff] at hsplit
      rw [← hsplit]
      have e : 36 * C / T * (1 - 1 / 2 ^ (J + 1)) =
          36 * C / T * (1 - 1 / 2 ^ J) + 18 * C / (2 ^ J * T) := by
        rw [pow_succ]
        first
          | (field_simp; ring)
          | field_simp
      rw [e]
      exact add_le_add ih (hblock J)
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (U / T) (by norm_num : (1 : ℝ) < 2)
  have hall : ((zerosUpTo U).filter (fun γ => T < γ)).filter (fun γ => γ ≤ 2 ^ J * T) =
      (zerosUpTo U).filter (fun γ => T < γ) := by
    refine Finset.filter_true_of_mem fun γ hγ => ?_
    rw [Finset.mem_filter, mem_zerosUpTo] at hγ
    have h1 : γ ≤ U := (le_abs_self γ).trans hγ.1.1
    have h2 : U < 2 ^ J * T := by rwa [div_lt_iff₀ hT0] at hJ
    linarith
  have h := hcum J
  rw [hall] at h
  have h3 : 0 ≤ 36 * C / T := div_nonneg (by linarith) hT0.le
  have h4 : 0 ≤ 1 / (2 : ℝ) ^ J := by positivity
  have h5 : 36 * C / T * (1 - 1 / 2 ^ J) ≤ 36 * C / T := by nlinarith
  exact h.trans h5

/-- ζ′(s̄) = conj ζ′(s) for s ≠ 1. -/
private lemma deriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    deriv riemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv riemannZeta s) := by
  have hd : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs).hasDerivAt
  have h := hd.conj_conj
  have hf : ((starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ)) = riemannZeta := by
    funext z
    simp [Function.comp, riemannZeta_conj]
  rw [hf] at h
  exact h.deriv

private lemma conj_half_line (γ : ℝ) :
    (1 / 2 + ((-γ : ℝ) : ℂ) * I) = (starRingEnd ℂ) (1 / 2 + (γ : ℂ) * I) := by
  apply Complex.ext <;> simp

/-- F6. The ordinates are symmetric: γ ∈ zeros ⇒ −γ ∈ zeros (ζ(s̄) = conj ζ(s)). -/
theorem neg_mem_zetaOrdinates {γ : ℝ} (h : γ ∈ zetaOrdinates) : -γ ∈ zetaOrdinates := by
  show riemannZeta (1 / 2 + ((-γ : ℝ) : ℂ) * I) = 0
  rw [conj_half_line, riemannZeta_conj, show riemannZeta (1 / 2 + (γ : ℂ) * I) = 0 from h,
    map_zero]

/-- F6. |c_{ρ̄}| = |c_ρ|. -/
theorem norm_spectralCoeff_neg (γ : ℝ) : ‖spectralCoeff (-γ)‖ = ‖spectralCoeff γ‖ := by
  have hρ1 : (1 / 2 + (γ : ℂ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hc1 : (1 + (1 / 2 + ((-γ : ℝ) : ℂ) * I)) = (starRingEnd ℂ) (1 + (1 / 2 + (γ : ℂ) * I)) := by
    apply Complex.ext <;> simp
  rw [spectralCoeff, spectralCoeff, hc1, conj_half_line, riemannZeta_conj,
    deriv_riemannZeta_conj hρ1, ← map_mul, ← map_div₀, Complex.norm_conj]

/-- F6. Both tails: ∑_{T<|γ|} |c_ρ|² ≤ 72C/T for T ≥ 1. -/
theorem spectral_tail_abs_le {C : ℝ} (hC : NegativeMoment C) {T : ℝ} (hT : 1 ≤ T) (U : ℝ) :
    ∑ γ ∈ (zerosUpTo U).filter (fun γ => T < |γ|), ‖spectralCoeff γ‖ ^ 2 ≤ 72 * C / T := by
  have hpos := spectral_tail_le hC hT U
  have hnn : ∀ γ, 0 ≤ ‖spectralCoeff γ‖ ^ 2 := fun γ => sq_nonneg _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun γ => 0 < γ)]
  have h1 : ∑ γ ∈ ((zerosUpTo U).filter (fun γ => T < |γ|)).filter (fun γ => 0 < γ),
      ‖spectralCoeff γ‖ ^ 2 ≤ 36 * C / T := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun γ _ _ => hnn γ) hpos
    intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    refine ⟨hγ.1.1, ?_⟩
    rw [abs_of_pos hγ.2] at hγ
    exact hγ.1.2
  have h2 : ∑ γ ∈ ((zerosUpTo U).filter (fun γ => T < |γ|)).filter (fun γ => ¬ 0 < γ),
      ‖spectralCoeff γ‖ ^ 2 ≤ 36 * C / T := by
    set N := ((zerosUpTo U).filter (fun γ => T < |γ|)).filter (fun γ => ¬ 0 < γ) with hN
    have hneg : ∑ γ ∈ N, ‖spectralCoeff γ‖ ^ 2 = ∑ γ ∈ N.image (fun γ => -γ),
        ‖spectralCoeff γ‖ ^ 2 := by
      rw [Finset.sum_image fun a _ b _ h => neg_injective h]
      exact Finset.sum_congr rfl fun γ _ => by rw [norm_spectralCoeff_neg]
    rw [hneg]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun γ _ _ => hnn γ) hpos
    intro δ hδ
    rw [Finset.mem_image] at hδ
    obtain ⟨γ, hγ, rfl⟩ := hδ
    rw [hN] at hγ
    simp only [Finset.mem_filter, mem_zerosUpTo, not_lt] at hγ
    rw [Finset.mem_filter, mem_zerosUpTo, abs_neg]
    obtain ⟨⟨⟨hU, hz⟩, hTγ⟩, hγ0⟩ := hγ
    rw [abs_of_nonpos hγ0] at hTγ
    exact ⟨⟨hU, neg_mem_zetaOrdinates hz⟩, hTγ⟩
  have : 72 * C / T = 36 * C / T + 36 * C / T := by ring
  rw [this]
  exact add_le_add h1 h2

/-- F6. κ_{F,T} = ∑_{|γ|≤T} |c_ρ|². -/
def kappaFT (T : ℝ) : ℝ := ∑ γ ∈ zerosUpTo T, ‖spectralCoeff γ‖ ^ 2

/-- F6. κ_F = ∑_ρ |c_ρ|² of (7.10). -/
def kappaF : ℝ := ∑' γ : zetaOrdinates, ‖spectralCoeff γ‖ ^ 2

/-- F6. Every partial sum up to height R is at most κ_{F,T} + 72C/T for T ≥ 1. -/
theorem sum_zerosUpTo_le {C : ℝ} (hC : NegativeMoment C) {T : ℝ} (hT : 1 ≤ T) (R : ℝ) :
    ∑ γ ∈ zerosUpTo R, ‖spectralCoeff γ‖ ^ 2 ≤ kappaFT T + 72 * C / T := by
  rw [kappaFT, ← Finset.sum_filter_add_sum_filter_not _ (fun γ => |γ| ≤ T)]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun γ _ _ => sq_nonneg _
    intro γ hγ
    simp only [Finset.mem_filter, mem_zerosUpTo] at hγ ⊢
    exact ⟨hγ.2, hγ.1.2⟩
  · have h := spectral_tail_abs_le hC hT R
    refine le_of_eq_of_le ?_ h
    refine Finset.sum_congr ?_ fun _ _ => rfl
    exact Finset.filter_congr fun γ _ => not_le

/-- F6. Under (7.6), ∑_ρ |c_ρ|² converges, so κ_F < ∞. -/
theorem summable_spectralCoeff {C : ℝ} (hC : NegativeMoment C) :
    Summable (fun γ : zetaOrdinates => ‖spectralCoeff γ‖ ^ 2) := by
  refine summable_of_sum_le (fun _ => sq_nonneg _) (c := kappaFT 1 + 72 * C / 1) fun u => ?_
  rw [show ∑ x ∈ u, ‖spectralCoeff (x : ℝ)‖ ^ 2 = ∑ γ ∈ u.map
      (Function.Embedding.subtype (· ∈ zetaOrdinates)), ‖spectralCoeff γ‖ ^ 2 from
    (Finset.sum_map u (Function.Embedding.subtype (· ∈ zetaOrdinates))
      (fun γ => ‖spectralCoeff γ‖ ^ 2)).symm]
  refine le_trans ?_ (sum_zerosUpTo_le hC le_rfl (∑ x ∈ u, |(x : ℝ)|))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun γ _ _ => sq_nonneg _
  intro γ hγ
  rw [Finset.mem_map] at hγ
  obtain ⟨x, hx, rfl⟩ := hγ
  rw [mem_zerosUpTo]
  exact ⟨Finset.single_le_sum (f := fun x : zetaOrdinates => |(x : ℝ)|)
    (fun _ _ => abs_nonneg _) hx, x.2⟩

/-- F6. κ_{F,T} ≤ κ_F. -/
theorem kappaFT_le_kappaF {C : ℝ} (hC : NegativeMoment C) (T : ℝ) : kappaFT T ≤ kappaF := by
  classical
  have hs := summable_spectralCoeff hC
  have h := hs.sum_le_tsum ((zerosUpTo T).subtype (· ∈ zetaOrdinates))
    (fun _ _ => sq_nonneg _)
  have e : ∑ i ∈ (zerosUpTo T).subtype (· ∈ zetaOrdinates), ‖spectralCoeff (i : ℝ)‖ ^ 2 =
      kappaFT T := by
    rw [kappaFT, Finset.sum_subtype_eq_sum_filter (fun γ => ‖spectralCoeff γ‖ ^ 2),
      Finset.filter_true_of_mem fun γ hγ =>
        (show γ ∈ zetaOrdinates from (mem_zerosUpTo.mp hγ).2)]
  rw [e] at h
  exact h

/-- F6. κ_F ≤ κ_{F,T} + 72C/T for T ≥ 1. -/
theorem kappaF_le {C : ℝ} (hC : NegativeMoment C) {T : ℝ} (hT : 1 ≤ T) :
    kappaF ≤ kappaFT T + 72 * C / T := by
  have hbound : ∀ u : Finset zetaOrdinates,
      ∑ x ∈ u, ‖spectralCoeff (x : ℝ)‖ ^ 2 ≤ kappaFT T + 72 * C / T := by
    intro u
    rw [show ∑ x ∈ u, ‖spectralCoeff (x : ℝ)‖ ^ 2 = ∑ γ ∈ u.map
        (Function.Embedding.subtype (· ∈ zetaOrdinates)), ‖spectralCoeff γ‖ ^ 2 from
      (Finset.sum_map u (Function.Embedding.subtype (· ∈ zetaOrdinates))
        (fun γ => ‖spectralCoeff γ‖ ^ 2)).symm]
    refine le_trans ?_ (sum_zerosUpTo_le hC hT (∑ x ∈ u, |(x : ℝ)|))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun γ _ _ => sq_nonneg _
    intro γ hγ
    rw [Finset.mem_map] at hγ
    obtain ⟨x, hx, rfl⟩ := hγ
    rw [mem_zerosUpTo]
    exact ⟨Finset.single_le_sum (f := fun x : zetaOrdinates => |(x : ℝ)|)
      (fun _ _ => abs_nonneg _) hx, x.2⟩
  first
    | exact (summable_spectralCoeff hC).tsum_le_of_sum_le hbound
    | exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hbound

/-- F6. κ_{F,T} → κ_F as T → ∞. -/
theorem tendsto_kappaFT {C : ℝ} (hC : NegativeMoment C) :
    Tendsto kappaFT atTop (𝓝 kappaF) := by
  have hlow : Tendsto (fun T : ℝ => kappaF - 72 * C / T) atTop (𝓝 kappaF) := by
    have h0 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => 72 * C) atTop (𝓝 (72 * C))).div_atTop
      tendsto_id
    have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => kappaF) atTop (𝓝 kappaF)).sub h0
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have := kappaF_le hC hT
    linarith
  · exact Filter.Eventually.of_forall fun T => kappaFT_le_kappaF hC T

/-- F6. Under simplicity and (7.6), 0 < κ_F: the zero with 14 ≤ γ < 15 has
c_ρ ≠ 0, since ζ(1 + ρ) ≠ 0 (Re(1 + ρ) = 3/2), ρ ≠ 0 and ζ′(ρ) ≠ 0. -/
theorem kappaF_pos {C : ℝ} (hC : NegativeMoment C) (hs : SimpleZeros) : 0 < kappaF := by
  obtain ⟨γ, h14, h15, hz⟩ := exists_zeta_zero_critical
  have hc : spectralCoeff γ ≠ 0 := by
    rw [spectralCoeff]
    refine div_ne_zero ?_ (mul_ne_zero ?_ (hs γ hz))
    · apply riemannZeta_ne_zero_of_one_lt_re
      norm_num
    · intro h
      have := congrArg Complex.re h
      simp at this
  have hmem : γ ∈ zerosUpTo 15 := by
    rw [mem_zerosUpTo, abs_of_nonneg (by linarith)]
    exact ⟨h15.le, hz⟩
  have h1 : 0 < ‖spectralCoeff γ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
  have h2 : ‖spectralCoeff γ‖ ^ 2 ≤ kappaFT 15 :=
    Finset.single_le_sum (f := fun γ => ‖spectralCoeff γ‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
  exact h1.trans_le (h2.trans (kappaFT_le_kappaF hC 15))

/-! ## F7 · Transfer of Ng's approximation from M to F, (7.11) -/

open MeasureTheory

/-- F7. U(u) = e^(−u/2) M(e^u), with M(x) = M(⌊x⌋); U(u) = 0 for u < 0. -/
def uMertens (u : ℝ) : ℝ := Real.exp (-u / 2) * mertensReal ⌊Real.exp u⌋₊

/-- F7. e^(−u/2) F(e^u), with F(x) = F(⌊x⌋). -/
def uFarey (u : ℝ) : ℝ := Real.exp (-u / 2) * fareyF ⌊Real.exp u⌋₊

/-- F7. The coefficients 1/(ρζ′(ρ)) of Ng's polynomial. -/
def ngCoeff (γ : ℝ) : ℂ :=
  1 / ((1 / 2 + (γ : ℂ) * I) * deriv riemannZeta (1 / 2 + (γ : ℂ) * I))

/-- F7. P_{M,T}(u) = ∑_{|γ|≤T} e^(iγu)/(ρζ′(ρ)) of (7.8). -/
def ngPoly (T u : ℝ) : ℂ := trigPoly (zerosUpTo T) ngCoeff u

/-- F7. P_T(u) = ∑_{|γ|≤T} c_ρ e^(iγu) of (7.9). -/
def spectralPoly (T u : ℝ) : ℂ := trigPoly (zerosUpTo T) spectralCoeff u

/-- F7. The mean square ‖h‖_Y² = (1/Y) ∫₀^Y |h(u)|² du. -/
def meanSq (h : ℝ → ℂ) (Y : ℝ) : ℝ := (1 / Y) * ∫ u in (0 : ℝ)..Y, ‖h u‖ ^ 2

/-- F7. lim_{T→∞} limsup_{Y→∞} ‖g − P_T‖_Y = 0, written with ε: for every ε > 0 there is T₀ such
that for every T ≥ T₀ the mean square ‖g − P_T‖_Y² is at most ε for all large Y. This is the form of
(7.8) (g = U, P_T = P_{M,T}) and of (7.11) (g = e^(−u/2)F(e^u), P_T as in (7.9)). -/
def SpectralApprox (g : ℝ → ℝ) (P : ℝ → ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, meanSq (fun u => (g u : ℂ) - P T u) Y ≤ ε

theorem uMertens_of_neg {v : ℝ} (hv : v < 0) : uMertens v = 0 := by
  have h : ⌊Real.exp v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by
    have := Real.exp_lt_exp.mpr hv
    rwa [Real.exp_zero] at this)
  simp [uMertens, h, mertensReal, mertens]

theorem abs_uMertens_le (v : ℝ) : |uMertens v| ≤ Real.exp (v / 2) := by
  rw [uMertens, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |mertensReal ⌊Real.exp v⌋₊| ≤ (⌊Real.exp v⌋₊ : ℝ) := abs_mertens_le _
  have h2 : (⌊Real.exp v⌋₊ : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  calc Real.exp (-v / 2) * |mertensReal ⌊Real.exp v⌋₊| ≤ Real.exp (-v / 2) * Real.exp v :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
    _ = Real.exp (v / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

theorem abs_uMertens_le_one {v : ℝ} (hv : v ≤ 0) : |uMertens v| ≤ 1 :=
  (abs_uMertens_le v).trans (Real.exp_le_one_iff.mpr (by linarith))

theorem measurable_uMertens : Measurable uMertens :=
  (Real.measurable_exp.comp (measurable_id.neg.div_const 2)).mul
    ((measurable_from_nat (f := mertensReal)).comp
      ((Nat.measurable_floor (R := ℝ)).comp Real.measurable_exp))

theorem measurable_uFarey : Measurable uFarey :=
  (Real.measurable_exp.comp (measurable_id.neg.div_const 2)).mul
    ((measurable_from_nat (f := fareyF)).comp
      ((Nat.measurable_floor (R := ℝ)).comp Real.measurable_exp))

theorem continuous_trigPoly (s : Finset ℝ) (c : ℝ → ℂ) : Continuous (trigPoly s c) := by
  unfold trigPoly
  exact continuous_finset_sum _ fun γ _ => continuous_const.mul (continuous_exp_freq γ)

theorem norm_trigPoly_le (s : Finset ℝ) (c : ℝ → ℂ) (u : ℝ) :
    ‖trigPoly s c u‖ ≤ ∑ γ ∈ s, ‖c γ‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun γ _ => ?_))
  rw [norm_mul, norm_exp_ofReal_mul_I', mul_one]

/-- An interval integral of a measurable function bounded on the interval. -/
private lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {a b M : ℝ}
    (hb : ∀ u ∈ Set.uIcc a b, |f u| ≤ M) : IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M) ?_ hf.aestronglyMeasurable ?_
  · first
      | exact measure_Ioc_lt_top.ne
      | simp [Set.uIoc, Real.volume_Ioc]
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun u hu => ?_)
    rw [Real.norm_eq_abs]
    exact hb u (Set.uIoc_subset_uIcc hu)

/-- F7. The convolution e^(−u/2)F(e^u) = ∑_{a≥1} a^(−3/2) U(u − log a); the terms with a > e^u
vanish, so any K ≥ ⌊e^u⌋ may be used as the cutoff. -/
theorem uFarey_eq_sum {u : ℝ} {K : ℕ} (hK : ⌊Real.exp u⌋₊ ≤ K) :
    uFarey u = ∑ a ∈ Icc 1 K, (a : ℝ) ^ (-(3 / 2 : ℝ)) * uMertens (u - Real.log a) := by
  have hterm : ∀ a ∈ Icc 1 K, (a : ℝ) ^ (-(3 / 2 : ℝ)) * uMertens (u - Real.log a) =
      Real.exp (-u / 2) * ((mertens (⌊Real.exp u⌋₊ / a) : ℝ) / a) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hfl : ⌊Real.exp (u - Real.log a)⌋₊ = ⌊Real.exp u⌋₊ / a := by
      rw [Real.exp_sub, Real.exp_log ha0]
      first
        | exact Nat.floor_div_natCast _ _
        | exact Nat.floor_div_nat _ _
        | exact Nat.floor_div_eq_div _ _
    have hexp : (a : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(u - Real.log a) / 2) =
        Real.exp (-u / 2) / a := by
      have e : Real.exp (-u / 2) / a = Real.exp (-u / 2 - Real.log a) := by
        rw [Real.exp_sub, Real.exp_log ha0]
      rw [e, Real.rpow_def_of_pos ha0, ← Real.exp_add]
      congr 1
      ring
    rw [uMertens, hfl, ← mul_assoc, hexp]
    simp only [mertensReal]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, uFarey, fareyF]
  congr 1
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hK) fun a ha hna => ?_
  have hlt : ⌊Real.exp u⌋₊ < a := by
    rw [Finset.mem_Icc] at ha hna
    omega
  rw [Nat.div_eq_of_lt hlt]
  simp [mertens]

/-- F7. The substitution t = e^u: ∫₀^Y (e^(−u/2) h(⌊e^u⌋))² du = ∫₁^(e^Y) (h(⌊t⌋)/t)² dt. -/
theorem integral_sq_exp_floor (h : ℕ → ℝ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∫ u in (0 : ℝ)..Y, (Real.exp (-u / 2) * h ⌊Real.exp u⌋₊) ^ 2 =
      squareIntegral h (Real.exp Y) := by
  have himg : Real.exp '' Set.Ioc 0 Y = Set.Ioc 1 (Real.exp Y) := by
    ext t
    constructor
    · rintro ⟨u, ⟨hu0, huY⟩, rfl⟩
      refine ⟨?_, Real.exp_le_exp.mpr huY⟩
      have := Real.exp_lt_exp.mpr hu0
      rwa [Real.exp_zero] at this
    · rintro ⟨h1, h2⟩
      have ht0 : 0 < t := by linarith
      refine ⟨Real.log t, ⟨Real.log_pos h1, ?_⟩, Real.exp_log ht0⟩
      rw [← Real.exp_le_exp, Real.exp_log ht0]
      exact h2
  rw [squareIntegral, intervalIntegral.integral_of_le (Real.one_le_exp hY), ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    intervalIntegral.integral_of_le hY]
  have hpt : Set.EqOn (fun u : ℝ => (Real.exp (-u / 2) * h ⌊Real.exp u⌋₊) ^ 2)
      (fun u : ℝ => |Real.exp u| • momentDensity h (Real.exp u)) (Set.Ioc 0 Y) := by
    intro u _
    have hne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have e1 : Real.exp (-u / 2) ^ 2 = (Real.exp u)⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]
      congr 1
      ring
    simp only [momentDensity, smul_eq_mul, abs_of_pos (Real.exp_pos u)]
    rw [mul_pow, e1]
    first
      | (field_simp; ring)
      | field_simp
  first
    | exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpt
    | exact MeasureTheory.setIntegral_congr measurableSet_Ioc hpt

/-- F7. (7.7) in the variable u: I_M(X) ≪ log(2X) gives ∫₀^Y U² ≤ BY for Y ≥ 1. -/
theorem integral_uMertens_sq_le (h77 : WeakMeanSquare mertensReal) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 1 ≤ Y → ∫ u in (0 : ℝ)..Y, uMertens u ^ 2 ≤ B * Y := by
  obtain ⟨C, hC0, hC⟩ := h77
  refine ⟨2 * C, by linarith, fun Y hY => ?_⟩
  have h := hC (Real.exp Y) (Real.one_le_exp (by linarith))
  have e : ∫ u in (0 : ℝ)..Y, uMertens u ^ 2 = squareIntegral mertensReal (Real.exp Y) :=
    integral_sq_exp_floor mertensReal (by linarith)
  rw [e]
  have hlog : Real.log (2 * Real.exp Y) = Real.log 2 + Y := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos Y).ne', Real.log_exp]
  rw [hlog] at h
  have h2 : Real.log 2 ≤ Y := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith

/-! ### F7 · Pointwise and integral inequalities -/

private lemma norm_add_three_sq_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (by
    have := norm_add_le x y
    linarith)
  have h1 : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

/-- Weighted Cauchy–Schwarz: |∑ wᵢzᵢ|² ≤ (∑ wᵢ)(∑ wᵢ|zᵢ|²) for wᵢ ≥ 0. -/
private lemma norm_wsum_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, (w i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, (w i : ℂ) * z i‖ ≤ ∑ i ∈ s, w i * ‖z i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * ‖z i‖)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖z i‖) = w i * ‖z i‖ := fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * ‖z i‖) ^ 2 = w i * ‖z i‖ ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h2
  calc ‖∑ i ∈ s, (w i : ℂ) * z i‖ ^ 2 ≤ (∑ i ∈ s, w i * ‖z i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- |a|² ≤ (1 + η)|b|² + (1 + 1/η)|a − b|² for η > 0. -/
private lemma norm_sq_le_of_eta {a b : ℂ} {η : ℝ} (hη : 0 < η) :
    ‖a‖ ^ 2 ≤ (1 + η) * ‖b‖ ^ 2 + (1 + 1 / η) * ‖a - b‖ ^ 2 := by
  have h : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    calc ‖a‖ = ‖b + (a - b)‖ := by rw [show b + (a - b) = a by ring]
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖a‖ ^ 2 ≤ (‖b‖ + ‖a - b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have key : 2 * ‖b‖ * ‖a - b‖ ≤ η * ‖b‖ ^ 2 + ‖a - b‖ ^ 2 / η := by
    have h0 : 0 ≤ (η * ‖b‖ - ‖a - b‖) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
    have e : (η * ‖b‖ - ‖a - b‖) ^ 2 / η = η * ‖b‖ ^ 2 - 2 * ‖b‖ * ‖a - b‖ + ‖a - b‖ ^ 2 / η := by
      field_simp
      ring
    linarith
  have e2 : (1 + η) * ‖b‖ ^ 2 + (1 + 1 / η) * ‖a - b‖ ^ 2 =
      ‖b‖ ^ 2 + ‖a - b‖ ^ 2 + (η * ‖b‖ ^ 2 + ‖a - b‖ ^ 2 / η) := by ring
  have e3 : (‖b‖ + ‖a - b‖) ^ 2 = ‖b‖ ^ 2 + 2 * ‖b‖ * ‖a - b‖ + ‖a - b‖ ^ 2 := by ring
  linarith

/-- ∫₀^Y f(u − c) du ≤ cM + ∫₀^Y f for f ≥ 0 with f ≤ M on (−∞, 0). -/
private lemma integral_shift_le (f : ℝ → ℝ) (hf0 : ∀ v, 0 ≤ f v) {c Y M : ℝ} (hc : 0 ≤ c)
    (hY : 0 ≤ Y) (hfi : IntervalIntegrable f volume (-c) Y)
    (hM : ∀ v < 0, f v ≤ M) :
    ∫ u in (0 : ℝ)..Y, f (u - c) ≤ c * M + ∫ u in (0 : ℝ)..Y, f u := by
  rw [intervalIntegral.integral_comp_sub_right, zero_sub]
  have hfi1 : IntervalIntegrable f volume (-c) 0 :=
    hfi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hY⟩)))
  have hfi2 : IntervalIntegrable f volume 0 Y :=
    hfi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hY⟩))
      Set.right_mem_uIcc)
  have h1 : ∫ x in -c..Y - c, f x ≤ ∫ x in -c..Y, f x :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (ae_of_all _ fun v => hf0 v) hfi
  have h2 : ∫ x in -c..Y, f x = (∫ x in -c..0, f x) + ∫ x in (0 : ℝ)..Y, f x :=
    (intervalIntegral.integral_add_adjacent_intervals hfi1 hfi2).symm
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  have hg : IntervalIntegrable (fun _ : ℝ => M) volume (-c) 0 :=
    (continuous_const : Continuous fun _ : ℝ => M).intervalIntegrable _ _
  have hle : f ≤ᵐ[volume.restrict (Set.Icc (-c) 0)] fun _ => M := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with x hx0 hxI
    exact hM x (lt_of_le_of_ne hxI.2 hx0)
  have h3 := intervalIntegral.integral_mono_ae_restrict (by linarith) hfi1 hg hle
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add] at h3
  linarith

/-! ### F7 · The multiplier ζ(1 + ρ) -/

/-- The weights (n + 1)^(−3/2). -/
private def wt (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))

private lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := Real.rpow_nonneg (by positivity) _

private lemma summable_wt : Summable wt := by
  have h : Summable fun n : ℕ => ((n : ℝ)) ^ (-(3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have h1 := (summable_nat_add_iff 1).mpr h
  refine h1.congr fun n => ?_
  rw [wt, Nat.cast_add, Nat.cast_one]

private lemma summable_wt_shift (A : ℕ) : Summable fun k => wt (k + A) :=
  (summable_nat_add_iff A).mpr summable_wt

/-- (x)^(−(3/2 + iγ)) e^(iγu) = x^(−3/2) e^(iγ(u − log x)) for x > 0. -/
private lemma one_div_cpow_mul_exp {x : ℝ} (hx : 0 < x) (γ u : ℝ) :
    1 / (x : ℂ) ^ (1 + (1 / 2 + (γ : ℂ) * I)) * Complex.exp (((γ * u : ℝ) : ℂ) * I) =
      ((x ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (((γ * (u - Real.log x) : ℝ) : ℂ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, one_div, ← Complex.exp_neg,
    ← Complex.exp_add, Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- F7. The multiplier: P_T(u) = ∑_{n≥0} (n + 1)^(−3/2) P_{M,T}(u − log(n + 1)), because
∑_{a≥1} a^(−3/2−iγ) = ζ(1 + ρ) and c_ρ = ζ(1 + ρ)/(ρζ′(ρ)). -/
theorem spectralPoly_eq_tsum (T u : ℝ) :
    spectralPoly T u = ∑' n : ℕ, (wt n : ℂ) * ngPoly T (u - Real.log ((n : ℝ) + 1)) := by
  have hterm : ∀ γ : ℝ, spectralCoeff γ * Complex.exp (((γ * u : ℝ) : ℂ) * I) =
      ∑' n : ℕ, ngCoeff γ * ((wt n : ℂ) *
        Complex.exp (((γ * (u - Real.log ((n : ℝ) + 1)) : ℝ) : ℂ) * I)) := by
    intro γ
    have hre : 1 < (1 + (1 / 2 + (γ : ℂ) * I)).re := by norm_num
    have hc : spectralCoeff γ = ngCoeff γ * riemannZeta (1 + (1 / 2 + (γ : ℂ) * I)) := by
      rw [spectralCoeff, ngCoeff, one_div_mul_eq_div]
    rw [hc, zeta_eq_tsum_one_div_nat_add_one_cpow hre, mul_assoc, ← tsum_mul_right,
      ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    congr 1
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by simp
    rw [hcast]
    exact one_div_cpow_mul_exp hx γ u
  have hsum : ∀ γ ∈ zerosUpTo T, Summable fun n : ℕ => ngCoeff γ * ((wt n : ℂ) *
      Complex.exp (((γ * (u - Real.log ((n : ℝ) + 1)) : ℝ) : ℂ) * I)) := by
    intro γ _
    refine Summable.of_norm ?_
    refine (summable_wt.mul_left ‖ngCoeff γ‖).congr fun n => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg n),
      norm_exp_ofReal_mul_I', mul_one]
  rw [spectralPoly, trigPoly]
  simp only [hterm]
  first
    | rw [← Summable.tsum_finsetSum hsum]
    | rw [← tsum_sum hsum]
  refine tsum_congr fun n => ?_
  rw [ngPoly, trigPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

private lemma sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ a ∈ Icc 1 K, f a = ∑ n ∈ range K, f (n + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- F7. The convolution indexed by n = a − 1. -/
theorem uFarey_eq_sum_range {u : ℝ} {K : ℕ} (hK : ⌊Real.exp u⌋₊ ≤ K) :
    uFarey u = ∑ n ∈ range K, wt n * uMertens (u - Real.log ((n : ℝ) + 1)) := by
  rw [uFarey_eq_sum hK, sum_Icc_one_eq_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [wt, Nat.cast_add, Nat.cast_one]

/-- F7. |e^(−u/2) F(e^u)| ≤ Z e^(u/2) with Z = ∑ (n + 1)^(−3/2). -/
private lemma abs_uFarey_le (u : ℝ) : |uFarey u| ≤ (∑' n, wt n) * Real.exp (u / 2) := by
  rw [uFarey_eq_sum_range (le_refl ⌊Real.exp u⌋₊)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ n ∈ range ⌊Real.exp u⌋₊,
      |wt n * uMertens (u - Real.log ((n : ℝ) + 1))| ≤ wt n * Real.exp (u / 2) := by
    intro n _
    rw [abs_mul, abs_of_nonneg (wt_nonneg n)]
    refine mul_le_mul_of_nonneg_left ((abs_uMertens_le _).trans ?_) (wt_nonneg n)
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    linarith
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (summable_wt.sum_le_tsum _ fun n _ => wt_nonneg n) (Real.exp_pos _).le

/-! ### F7 · The transfer (7.11) -/

/-- Z = ∑_{n≥0} (n + 1)^(−3/2) = ζ(3/2). -/
private def wtSum : ℝ := ∑' n, wt n

private lemma wtSum_nonneg : 0 ≤ wtSum := tsum_nonneg wt_nonneg

private lemma sum_range_wt_le (A : ℕ) : ∑ n ∈ range A, wt n ≤ wtSum :=
  summable_wt.sum_le_tsum _ fun n _ => wt_nonneg n

/-- τ_A = ∑_{n≥A} (n + 1)^(−3/2). -/
private def tailWt (A : ℕ) : ℝ := ∑' k, wt (k + A)

private lemma tailWt_nonneg (A : ℕ) : 0 ≤ tailWt A := tsum_nonneg fun _ => wt_nonneg _

private lemma sum_Ico_wt_le (A K : ℕ) : ∑ n ∈ Ico A K, wt n ≤ tailWt A := by
  rw [Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ range (K - A), wt (A + k) = ∑ k ∈ range (K - A), wt (k + A) :=
        Finset.sum_congr rfl fun k _ => by rw [add_comm]
    _ ≤ tailWt A := (summable_wt_shift A).sum_le_tsum _ fun n _ => wt_nonneg _

private lemma tendsto_tailWt : Tendsto tailWt atTop (𝓝 0) := by
  first
    | exact tendsto_sum_nat_add wt
    | exact tendsto_sum_nat_add summable_wt

/-- The error U − P_{M,T} of Ng's approximation. -/
private def errM (T v : ℝ) : ℂ := (uMertens v : ℂ) - ngPoly T v

/-- ∑_{|γ|≤T} |1/(ρζ′(ρ))|, a bound for |P_{M,T}|. -/
private def bNg (T : ℝ) : ℝ := ∑ γ ∈ zerosUpTo T, ‖ngCoeff γ‖

/-- ∑_{|γ|≤T} |c_ρ|, a bound for |P_T|. -/
private def bSp (T : ℝ) : ℝ := ∑ γ ∈ zerosUpTo T, ‖spectralCoeff γ‖

private lemma bNg_nonneg (T : ℝ) : 0 ≤ bNg T := Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma norm_ngPoly_le (T v : ℝ) : ‖ngPoly T v‖ ≤ bNg T := norm_trigPoly_le _ _ _

private lemma norm_spectralPoly_le (T v : ℝ) : ‖spectralPoly T v‖ ≤ bSp T :=
  norm_trigPoly_le _ _ _

private lemma measurable_ngPoly (T : ℝ) : Measurable (ngPoly T) :=
  (continuous_trigPoly _ _).measurable

private lemma measurable_spectralPoly (T : ℝ) : Measurable (spectralPoly T) :=
  (continuous_trigPoly _ _).measurable

private lemma measurable_errM (T : ℝ) : Measurable (errM T) :=
  (Complex.measurable_ofReal.comp measurable_uMertens).sub (measurable_ngPoly T)

private lemma norm_errM_le {T Y v : ℝ} (hv : v ≤ Y) :
    ‖errM T v‖ ≤ Real.exp (Y / 2) + bNg T := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_ngPoly_le T v))
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_uMertens_le v).trans (Real.exp_le_exp.mpr (by linarith))

private lemma norm_errM_of_neg {T v : ℝ} (hv : v < 0) : ‖errM T v‖ ≤ bNg T := by
  rw [errM, uMertens_of_neg hv, Complex.ofReal_zero, zero_sub, norm_neg]
  exact norm_ngPoly_le T v

private lemma le_of_mem_uIcc {a b v : ℝ} (hab : a ≤ b) (hv : v ∈ Set.uIcc a b) : v ≤ b := by
  rw [Set.uIcc_of_le hab] at hv
  exact hv.2

private lemma intervalIntegrable_sq_of_bound {φ : ℝ → ℝ} (hφ : Measurable φ) {a b M : ℝ}
    (hb : ∀ u ∈ Set.uIcc a b, |φ u| ≤ M) :
    IntervalIntegrable (fun u => φ u ^ 2) volume a b :=
  intervalIntegrable_of_bound (hφ.pow_const 2) fun u hu => by
    rw [abs_of_nonneg (sq_nonneg _)]
    calc φ u ^ 2 = |φ u| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb u hu) 2

private lemma intervalIntegrable_wsum {s : Finset ℕ} {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, c i * g i u) volume a b := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).intervalIntegrable _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hg i (Finset.mem_insert_self i s)).const_mul (c i)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

private lemma integral_wsum {s : Finset ℕ} {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, c i * g i u = ∑ i ∈ s, c i * ∫ u in a..b, g i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hg i (Finset.mem_insert_self i s)).const_mul (c i))
      (intervalIntegrable_wsum fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      intervalIntegral.integral_const_mul, ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

/-- ∑_{n<A} (n + 1)^(−3/2) |E(u − log(n + 1))|². -/
private def errSum (T : ℝ) (A : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ range A, wt n * ‖errM T (u - Real.log ((n : ℝ) + 1))‖ ^ 2

/-- ∑_{A≤n<K} (n + 1)^(−3/2) U(u − log(n + 1))². -/
private def mSum (A K : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ Ico A K, wt n * uMertens (u - Real.log ((n : ℝ) + 1)) ^ 2

/-- The pointwise bound: for u ≤ log K,
|e^(−u/2)F(e^u) − P_T(u)|² ≤ 3(Z ∑_{n<A} wₙ|E(u − ℓₙ)|² + τ_A ∑_{A≤n<K} wₙU(u − ℓₙ)² + τ_A²B_T²). -/
private lemma norm_sub_spectralPoly_sq_le (T u : ℝ) {A K : ℕ} (hAK : A ≤ K)
    (hK : ⌊Real.exp u⌋₊ ≤ K) :
    ‖((uFarey u : ℝ) : ℂ) - spectralPoly T u‖ ^ 2 ≤
      3 * (wtSum * errSum T A u + tailWt A * mSum A K u + (tailWt A * bNg T) ^ 2) := by
  have hsumm : Summable fun n : ℕ => (wt n : ℂ) * ngPoly T (u - Real.log ((n : ℝ) + 1)) := by
    refine Summable.of_norm_bounded (g := fun n => wt n * bNg T)
      (summable_wt.mul_right (bNg T)) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg n)]
    exact mul_le_mul_of_nonneg_left (norm_ngPoly_le _ _) (wt_nonneg n)
  have hP : spectralPoly T u =
      ∑ n ∈ range A, (wt n : ℂ) * ngPoly T (u - Real.log ((n : ℝ) + 1)) +
        ∑' k, (wt (k + A) : ℂ) * ngPoly T (u - Real.log (((k + A : ℕ) : ℝ) + 1)) := by
    rw [spectralPoly_eq_tsum]
    first
      | exact (hsumm.sum_add_tsum_nat_add A).symm
      | exact (sum_add_tsum_nat_add A hsumm).symm
  have hF : ((uFarey u : ℝ) : ℂ) =
      ∑ n ∈ range A, (wt n : ℂ) * (uMertens (u - Real.log ((n : ℝ) + 1)) : ℂ) +
        ∑ n ∈ Ico A K, (wt n : ℂ) * (uMertens (u - Real.log ((n : ℝ) + 1)) : ℂ) := by
    rw [uFarey_eq_sum_range hK, ← Finset.sum_range_add_sum_Ico _ hAK]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  have hdec : ((uFarey u : ℝ) : ℂ) - spectralPoly T u =
      (∑ n ∈ range A, (wt n : ℂ) * errM T (u - Real.log ((n : ℝ) + 1))) +
        (∑ n ∈ Ico A K, (wt n : ℂ) * (uMertens (u - Real.log ((n : ℝ) + 1)) : ℂ)) +
        -(∑' k, (wt (k + A) : ℂ) * ngPoly T (u - Real.log (((k + A : ℕ) : ℝ) + 1))) := by
    rw [hF, hP]
    simp only [errM, mul_sub, Finset.sum_sub_distrib]
    ring
  have h1 : ‖∑ n ∈ range A, (wt n : ℂ) * errM T (u - Real.log ((n : ℝ) + 1))‖ ^ 2 ≤
      wtSum * errSum T A u :=
    (norm_wsum_sq_le _ _ _ fun n _ => wt_nonneg n).trans
      (mul_le_mul_of_nonneg_right (sum_range_wt_le A)
        (Finset.sum_nonneg fun n _ => mul_nonneg (wt_nonneg n) (sq_nonneg _)))
  have h2 : ‖∑ n ∈ Ico A K, (wt n : ℂ) * (uMertens (u - Real.log ((n : ℝ) + 1)) : ℂ)‖ ^ 2 ≤
      tailWt A * mSum A K u := by
    have h := norm_wsum_sq_le (Ico A K) wt
      (fun n => (uMertens (u - Real.log ((n : ℝ) + 1)) : ℂ)) fun n _ => wt_nonneg n
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (sum_Ico_wt_le A K)
      (Finset.sum_nonneg fun n _ => mul_nonneg (wt_nonneg n) (sq_nonneg _)))
  have h3 : ‖-(∑' k, (wt (k + A) : ℂ) * ngPoly T (u - Real.log (((k + A : ℕ) : ℝ) + 1)))‖ ^ 2 ≤
      (tailWt A * bNg T) ^ 2 := by
    rw [norm_neg]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hb : ∀ k, ‖(wt (k + A) : ℂ) * ngPoly T (u - Real.log (((k + A : ℕ) : ℝ) + 1))‖ ≤
        wt (k + A) * bNg T := fun k => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_ngPoly_le _ _) (wt_nonneg _)
    have hs : Summable fun k => wt (k + A) * bNg T := (summable_wt_shift A).mul_right _
    have hn : Summable fun k =>
        ‖(wt (k + A) : ℂ) * ngPoly T (u - Real.log (((k + A : ℕ) : ℝ) + 1))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
    calc _ ≤ ∑' k, ‖(wt (k + A) : ℂ) * ngPoly T (u - Real.log (((k + A : ℕ) : ℝ) + 1))‖ :=
          norm_tsum_le_tsum_norm hn
      _ ≤ ∑' k, wt (k + A) * bNg T := by
          first
            | exact Summable.tsum_le_tsum hb hn hs
            | exact tsum_le_tsum hb hn hs
      _ = tailWt A * bNg T := tsum_mul_right
  rw [hdec]
  have h0 := norm_add_three_sq_le
    (∑ n ∈ range A, (wt n : ℂ) * errM T (u - Real.log ((n : ℝ) + 1)))
    (∑ n ∈ Ico A K, (wt n : ℂ) * (uMertens (u - Real.log ((n : ℝ) + 1)) : ℂ))
    (-(∑' k, (wt (k + A) : ℂ) * ngPoly T (u - Real.log (((k + A : ℕ) : ℝ) + 1))))
  linarith

/-- F7, (7.11). Ng's mean-square approximation (7.8) of U(u) = e^(−u/2)M(e^u) by
P_{M,T}(u) = ∑_{|γ|≤T} e^(iγu)/(ρζ′(ρ)), together with Ng's bound (7.7), transfers to
e^(−u/2)F(e^u) and P_T(u) = ∑_{|γ|≤T} c_ρ e^(iγu) with c_ρ = ζ(1 + ρ)/(ρζ′(ρ)). Both of Ng's
estimates are hypotheses. -/
theorem farey_spectral_approx (h77 : WeakMeanSquare mertensReal)
    (h78 : SpectralApprox uMertens ngPoly) : SpectralApprox uFarey spectralPoly := by
  obtain ⟨B, hB0, hB⟩ := integral_uMertens_sq_le h77
  have hZ0 : 0 ≤ wtSum := wtSum_nonneg
  intro ε hε
  have hε10 : 0 < ε / (9 * (wtSum ^ 2 + 1)) := by positivity
  obtain ⟨T₀, hT₀⟩ := h78 _ hε10
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨Y₁, hY₁⟩ := hT₀ T hT
  have hBT0 : 0 ≤ bNg T := bNg_nonneg T
  have hδ : 0 < ε / (9 * (B + bNg T ^ 2 + 1)) := by positivity
  obtain ⟨A, hA⟩ := ((tendsto_order.1 tendsto_tailWt).2 _ (lt_min one_pos hδ)).exists
  have hτ0 : 0 ≤ tailWt A := tailWt_nonneg A
  have hτ1 : tailWt A ≤ 1 := (lt_min_iff.mp hA).1.le
  have hτδ : tailWt A ≤ ε / (9 * (B + bNg T ^ 2 + 1)) := (lt_min_iff.mp hA).2.le
  have hL0 : 0 ≤ Real.log ((A : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)])
  refine ⟨max (max Y₁ 1) (9 * (wtSum ^ 2 * Real.log ((A : ℝ) + 1) * bNg T ^ 2) / ε + 1),
    fun Y hY => ?_⟩
  have hYY₁ : Y₁ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hY1 : 1 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hYL : 9 * (wtSum ^ 2 * Real.log ((A : ℝ) + 1) * bNg T ^ 2) / ε + 1 ≤ Y :=
    le_trans (le_max_right _ _) hY
  have hY0 : 0 < Y := by linarith
  -- the mean square of Ng's error
  have hIE : ∫ u in (0 : ℝ)..Y, ‖errM T u‖ ^ 2 ≤ Y * (ε / (9 * (wtSum ^ 2 + 1))) := by
    have h := hY₁ Y hYY₁
    have e : meanSq (fun u => (uMertens u : ℂ) - ngPoly T u) Y =
        (1 / Y) * ∫ u in (0 : ℝ)..Y, ‖errM T u‖ ^ 2 := rfl
    rw [e, one_div, inv_mul_le_iff₀ hY0] at h
    exact h
  have hIE0 : 0 ≤ ∫ u in (0 : ℝ)..Y, ‖errM T u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hY0.le fun u _ => sq_nonneg _
  set K := A + ⌊Real.exp Y⌋₊ with hKdef
  -- integrability
  have hfiE : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun v => ‖errM T v‖ ^ 2) volume (-c) Y :=
    fun c hc => intervalIntegrable_sq_of_bound (measurable_errM T).norm
      (M := Real.exp (Y / 2) + bNg T) fun v hv => by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact norm_errM_le (le_of_mem_uIcc (by linarith) hv)
  have hfiU : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun v => uMertens v ^ 2) volume (-c) Y :=
    fun c hc => intervalIntegrable_sq_of_bound measurable_uMertens
      (M := Real.exp (Y / 2)) fun v hv =>
        (abs_uMertens_le v).trans (Real.exp_le_exp.mpr (by
          linarith [le_of_mem_uIcc (by linarith : -c ≤ Y) hv]))
  have hg : ∀ n : ℕ, IntervalIntegrable
      (fun u => ‖errM T (u - Real.log ((n : ℝ) + 1))‖ ^ 2) volume 0 Y := fun n =>
    intervalIntegrable_sq_of_bound
      ((measurable_errM T).comp (measurable_id.sub_const _)).norm
      (M := Real.exp (Y / 2) + bNg T) fun u hu => by
        have hl : 0 ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
        show |‖errM T (u - Real.log ((n : ℝ) + 1))‖| ≤ _
        rw [abs_of_nonneg (norm_nonneg _)]
        exact norm_errM_le (by linarith [le_of_mem_uIcc hY0.le hu])
  have hh : ∀ n : ℕ, IntervalIntegrable
      (fun u => uMertens (u - Real.log ((n : ℝ) + 1)) ^ 2) volume 0 Y := fun n =>
    intervalIntegrable_sq_of_bound (measurable_uMertens.comp (measurable_id.sub_const _))
      (M := Real.exp (Y / 2)) fun u hu => by
        have hl : 0 ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
        show |uMertens (u - Real.log ((n : ℝ) + 1))| ≤ _
        exact (abs_uMertens_le _).trans (Real.exp_le_exp.mpr (by
          linarith [le_of_mem_uIcc hY0.le hu]))
  have hi1 : IntervalIntegrable (errSum T A) volume 0 Y :=
    intervalIntegrable_wsum (c := wt)
      (g := fun n u => ‖errM T (u - Real.log ((n : ℝ) + 1))‖ ^ 2) fun n _ => hg n
  have hi2 : IntervalIntegrable (mSum A K) volume 0 Y :=
    intervalIntegrable_wsum (c := wt)
      (g := fun n u => uMertens (u - Real.log ((n : ℝ) + 1)) ^ 2) fun n _ => hh n
  have hconst : IntervalIntegrable (fun _ : ℝ => (tailWt A * bNg T) ^ 2) volume 0 Y :=
    (continuous_const : Continuous fun _ : ℝ => (tailWt A * bNg T) ^ 2).intervalIntegrable _ _
  have hiR : IntervalIntegrable (fun u =>
      3 * (wtSum * errSum T A u + tailWt A * mSum A K u + (tailWt A * bNg T) ^ 2)) volume 0 Y :=
    (((hi1.const_mul wtSum).add (hi2.const_mul (tailWt A))).add hconst).const_mul 3
  have hiD : IntervalIntegrable (fun u => ‖((uFarey u : ℝ) : ℂ) - spectralPoly T u‖ ^ 2)
      volume 0 Y :=
    intervalIntegrable_sq_of_bound
      ((Complex.measurable_ofReal.comp measurable_uFarey).sub (measurable_spectralPoly T)).norm
      (M := wtSum * Real.exp (Y / 2) + bSp T) fun u hu => by
        show |‖((uFarey u : ℝ) : ℂ) - spectralPoly T u‖| ≤ _
        rw [abs_of_nonneg (norm_nonneg _)]
        refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_spectralPoly_le T u))
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine (abs_uFarey_le u).trans (mul_le_mul_of_nonneg_left ?_ hZ0)
        exact Real.exp_le_exp.mpr (by linarith [le_of_mem_uIcc hY0.le hu])
  -- the integral of the pointwise bound
  have hmono := intervalIntegral.integral_mono_on hY0.le hiD hiR fun u hu =>
    norm_sub_spectralPoly_sq_le T u (Nat.le_add_right A _)
      (le_trans (Nat.floor_mono (Real.exp_le_exp.mpr hu.2)) (Nat.le_add_left _ _))
  have hR : ∫ u in (0 : ℝ)..Y,
      3 * (wtSum * errSum T A u + tailWt A * mSum A K u + (tailWt A * bNg T) ^ 2) =
      3 * (wtSum * (∫ u in (0 : ℝ)..Y, errSum T A u) + tailWt A * (∫ u in (0 : ℝ)..Y, mSum A K u) +
        Y * (tailWt A * bNg T) ^ 2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hi1.const_mul wtSum).add (hi2.const_mul (tailWt A))) hconst,
      intervalIntegral.integral_add (hi1.const_mul wtSum) (hi2.const_mul (tailWt A)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  -- the shifted error terms
  have hErr : ∫ u in (0 : ℝ)..Y, errSum T A u ≤
      wtSum * (Real.log ((A : ℝ) + 1) * bNg T ^ 2 + ∫ u in (0 : ℝ)..Y, ‖errM T u‖ ^ 2) := by
    have e : ∫ u in (0 : ℝ)..Y, errSum T A u = ∑ n ∈ range A,
        wt n * ∫ u in (0 : ℝ)..Y, ‖errM T (u - Real.log ((n : ℝ) + 1))‖ ^ 2 :=
      integral_wsum (c := wt) (g := fun n u => ‖errM T (u - Real.log ((n : ℝ) + 1))‖ ^ 2)
        fun n _ => hg n
    rw [e]
    have hb : ∀ n ∈ range A, ∫ u in (0 : ℝ)..Y, ‖errM T (u - Real.log ((n : ℝ) + 1))‖ ^ 2 ≤
        Real.log ((A : ℝ) + 1) * bNg T ^ 2 + ∫ u in (0 : ℝ)..Y, ‖errM T u‖ ^ 2 := by
      intro n hn
      have hl : 0 ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      have hlA : Real.log ((n : ℝ) + 1) ≤ Real.log ((A : ℝ) + 1) := by
        have : (n : ℝ) ≤ A := by exact_mod_cast (Finset.mem_range.mp hn).le
        exact Real.log_le_log (by positivity) (by linarith)
      have hs := integral_shift_le (fun v => ‖errM T v‖ ^ 2) (fun v => sq_nonneg _) hl hY0.le
        (hfiE _ hl) (M := bNg T ^ 2) fun v hv =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_errM_of_neg hv) 2
      have := mul_le_mul_of_nonneg_right hlA (sq_nonneg (bNg T))
      linarith
    calc ∑ n ∈ range A, wt n * ∫ u in (0 : ℝ)..Y, ‖errM T (u - Real.log ((n : ℝ) + 1))‖ ^ 2
        ≤ ∑ n ∈ range A, wt n *
            (Real.log ((A : ℝ) + 1) * bNg T ^ 2 + ∫ u in (0 : ℝ)..Y, ‖errM T u‖ ^ 2) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hb n hn) (wt_nonneg n)
      _ = (∑ n ∈ range A, wt n) *
            (Real.log ((A : ℝ) + 1) * bNg T ^ 2 + ∫ u in (0 : ℝ)..Y, ‖errM T u‖ ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_range_wt_le A) (by positivity)
  have hM : ∫ u in (0 : ℝ)..Y, mSum A K u ≤ tailWt A * (B * Y) := by
    have e : ∫ u in (0 : ℝ)..Y, mSum A K u = ∑ n ∈ Ico A K,
        wt n * ∫ u in (0 : ℝ)..Y, uMertens (u - Real.log ((n : ℝ) + 1)) ^ 2 :=
      integral_wsum (c := wt) (g := fun n u => uMertens (u - Real.log ((n : ℝ) + 1)) ^ 2)
        fun n _ => hh n
    rw [e]
    have hb : ∀ n ∈ Ico A K,
        ∫ u in (0 : ℝ)..Y, uMertens (u - Real.log ((n : ℝ) + 1)) ^ 2 ≤ B * Y := by
      intro n _
      have hl : 0 ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      have hs := integral_shift_le (fun v => uMertens v ^ 2) (fun v => sq_nonneg _) hl hY0.le
        (hfiU _ hl) (M := 0) fun v hv => by rw [uMertens_of_neg hv]; norm_num
      have := hB Y hY1
      linarith
    calc ∑ n ∈ Ico A K, wt n * ∫ u in (0 : ℝ)..Y, uMertens (u - Real.log ((n : ℝ) + 1)) ^ 2
        ≤ ∑ n ∈ Ico A K, wt n * (B * Y) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hb n hn) (wt_nonneg n)
      _ = (∑ n ∈ Ico A K, wt n) * (B * Y) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_Ico_wt_le A K) (by positivity)
  -- the three constants
  have k1 : 9 * (wtSum ^ 2 * Real.log ((A : ℝ) + 1) * bNg T ^ 2) ≤ Y * ε := by
    have : 9 * (wtSum ^ 2 * Real.log ((A : ℝ) + 1) * bNg T ^ 2) / ε ≤ Y := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have k2 : 9 * (wtSum ^ 2 * ∫ u in (0 : ℝ)..Y, ‖errM T u‖ ^ 2) ≤ Y * ε := by
    have hd : ε / (9 * (wtSum ^ 2 + 1)) * (9 * (wtSum ^ 2 + 1)) = ε :=
      div_mul_cancel₀ _ (by positivity)
    have hz : 9 * wtSum ^ 2 * (ε / (9 * (wtSum ^ 2 + 1))) ≤ ε := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hIE (sq_nonneg wtSum)
    nlinarith
  have k3 : 9 * (tailWt A ^ 2 * (B + bNg T ^ 2)) ≤ ε := by
    have hd : ε / (9 * (B + bNg T ^ 2 + 1)) * (9 * (B + bNg T ^ 2 + 1)) = ε :=
      div_mul_cancel₀ _ (by positivity)
    have hS : 0 ≤ B + bNg T ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hτδ hS
    have h2 : tailWt A ^ 2 ≤ tailWt A := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hS
    nlinarith
  have k3' := mul_le_mul_of_nonneg_left k3 hY0.le
  have hErr' := mul_le_mul_of_nonneg_left hErr hZ0
  have hM' := mul_le_mul_of_nonneg_left hM hτ0
  show (1 / Y) * ∫ u in (0 : ℝ)..Y, ‖((uFarey u : ℝ) : ℂ) - spectralPoly T u‖ ^ 2 ≤ ε
  rw [one_div, inv_mul_le_iff₀ hY0]
  rw [hR] at hmono
  nlinarith

/-! ## F2 · Lemma 7.2 -/

private lemma meanSq_le_of_eta {g P : ℝ → ℂ} {Y η : ℝ} (hY : 0 ≤ Y) (hη : 0 < η)
    (hg : IntervalIntegrable (fun u => ‖g u‖ ^ 2) volume 0 Y)
    (hP : IntervalIntegrable (fun u => ‖P u‖ ^ 2) volume 0 Y)
    (hE : IntervalIntegrable (fun u => ‖g u - P u‖ ^ 2) volume 0 Y) :
    meanSq g Y ≤ (1 + η) * meanSq P Y + (1 + 1 / η) * meanSq (fun u => g u - P u) Y := by
  have hmono := intervalIntegral.integral_mono_on hY hg
    ((hP.const_mul (1 + η)).add (hE.const_mul (1 + 1 / η))) fun u _ => norm_sq_le_of_eta hη
  rw [intervalIntegral.integral_add (hP.const_mul _) (hE.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have h0 : 0 ≤ 1 / Y := one_div_nonneg.mpr hY
  have := mul_le_mul_of_nonneg_left hmono h0
  simp only [meanSq]
  nlinarith

private lemma meanSq_sub_comm (g P : ℝ → ℂ) (Y : ℝ) :
    meanSq (fun u => P u - g u) Y = meanSq (fun u => g u - P u) Y := by
  simp only [meanSq, norm_sub_rev]

private lemma meanSq_nonneg (h : ℝ → ℂ) {Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ meanSq h Y :=
  mul_nonneg (one_div_nonneg.mpr hY)
    (intervalIntegral.integral_nonneg hY fun _ _ => sq_nonneg _)

private lemma intervalIntegrable_normSq {h : ℝ → ℂ} (hm : Measurable h) {Y M : ℝ} (hY : 0 ≤ Y)
    (hb : ∀ u, u ≤ Y → ‖h u‖ ≤ M) :
    IntervalIntegrable (fun u => ‖h u‖ ^ 2) volume 0 Y :=
  intervalIntegrable_sq_of_bound hm.norm fun u hu => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hb u (le_of_mem_uIcc hY hu)

private lemma kappaF_nonneg : 0 ≤ kappaF := tsum_nonneg fun _ => sq_nonneg _

/-- F2, the mean square form of Lemma 7.2: under (7.6), (7.7) and (7.8),
(1/Y) ∫₀^Y (e^(−u/2)F(e^u))² du → κ_F. -/
theorem tendsto_meanSq_uFarey {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    Tendsto (fun Y => meanSq (fun u => (uFarey u : ℂ)) Y) atTop (𝓝 kappaF) := by
  have happ := farey_spectral_approx h77 h78
  have hκ0 := kappaF_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨e, he0, he1, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε :=
    ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
  have hη : 0 < e / (8 * (kappaF + 1)) := by positivity
  have hηeq : e / (8 * (kappaF + 1)) * (kappaF + 1) = e / 8 := by
    have key : ∀ k : ℝ, 0 < k → e / (8 * k) * k = e / 8 := fun k hk => by
      have := hk.ne'
      first
        | (field_simp; ring)
        | field_simp
    exact key _ (by linarith)
  have hc : 0 < 1 + 1 / (e / (8 * (kappaF + 1))) := by positivity
  have hδ : 0 < e / (16 * (1 + 1 / (e / (8 * (kappaF + 1))))) := by positivity
  have hcδ : (1 + 1 / (e / (8 * (kappaF + 1)))) *
      (e / (16 * (1 + 1 / (e / (8 * (kappaF + 1)))))) = e / 16 := by
    have key : ∀ k : ℝ, 0 < k → k * (e / (16 * k)) = e / 16 := fun k hk => by
      have := hk.ne'
      first
        | (field_simp; ring)
        | field_simp
    exact key _ hc
  obtain ⟨T₀, hT₀⟩ := happ _ hδ
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (tendsto_kappaFT hC) (e / 8) (by positivity)
  set T := max T₀ T₁ with hTdef
  obtain ⟨Y₁, hY₁⟩ := hT₀ T (le_max_left _ _)
  have hκT := hT₁ T (le_max_right _ _)
  rw [Real.dist_eq] at hκT
  obtain ⟨Y₂, hY₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_mean_sq_trigPoly (zerosUpTo T) spectralCoeff) (e / 8) (by positivity)
  refine ⟨max (max Y₁ Y₂) 1, fun Y hY => ?_⟩
  have hYY₁ : Y₁ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hYY₂ : Y₂ ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : 0 ≤ Y := by linarith
  have hE := hY₁ Y hYY₁
  have hP := hY₂ Y hYY₂
  rw [Real.dist_eq] at hP
  have hPe : meanSq (spectralPoly T) Y = (1 / Y) * ∫ u in (0 : ℝ)..Y,
      ‖trigPoly (zerosUpTo T) spectralCoeff u‖ ^ 2 := rfl
  have hkT : kappaFT T = ∑ γ ∈ zerosUpTo T, ‖spectralCoeff γ‖ ^ 2 := rfl
  rw [← hPe, ← hkT] at hP
  -- integrability
  have hgI : IntervalIntegrable (fun u => ‖((uFarey u : ℝ) : ℂ)‖ ^ 2) volume 0 Y :=
    intervalIntegrable_normSq (Complex.measurable_ofReal.comp measurable_uFarey) hY0
      (M := wtSum * Real.exp (Y / 2)) fun u hu => by
        show ‖((uFarey u : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_uFarey_le u).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) wtSum_nonneg)
  have hPI : IntervalIntegrable (fun u => ‖spectralPoly T u‖ ^ 2) volume 0 Y :=
    intervalIntegrable_normSq (measurable_spectralPoly T) hY0 (M := bSp T)
      fun u _ => norm_spectralPoly_le T u
  have hEI : IntervalIntegrable (fun u => ‖((uFarey u : ℝ) : ℂ) - spectralPoly T u‖ ^ 2)
      volume 0 Y :=
    intervalIntegrable_normSq
      ((Complex.measurable_ofReal.comp measurable_uFarey).sub (measurable_spectralPoly T)) hY0
      (M := wtSum * Real.exp (Y / 2) + bSp T) fun u hu => by
        show ‖((uFarey u : ℝ) : ℂ) - spectralPoly T u‖ ≤ _
        refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_spectralPoly_le T u))
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_uFarey_le u).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) wtSum_nonneg)
  have hEI' : IntervalIntegrable (fun u => ‖spectralPoly T u - ((uFarey u : ℝ) : ℂ)‖ ^ 2)
      volume 0 Y := by
    simp only [norm_sub_rev (spectralPoly T _)]
    exact hEI
  have hup := meanSq_le_of_eta (g := fun u => ((uFarey u : ℝ) : ℂ)) (P := spectralPoly T)
    hY0 hη hgI hPI hEI
  have hlow := meanSq_le_of_eta (g := spectralPoly T) (P := fun u => ((uFarey u : ℝ) : ℂ))
    hY0 hη hPI hgI hEI'
  rw [meanSq_sub_comm (fun u => ((uFarey u : ℝ) : ℂ)) (spectralPoly T) Y] at hlow
  -- names for the three mean squares
  have hg0 := meanSq_nonneg (fun u => ((uFarey u : ℝ) : ℂ)) hY0
  have hP0 := meanSq_nonneg (spectralPoly T) hY0
  have hcE := mul_le_mul_of_nonneg_left hE hc.le
  rw [hcδ] at hcE
  have hPκ : meanSq (spectralPoly T) Y ≤ kappaF + 1 := by
    rw [abs_lt] at hP hκT
    linarith
  have hηP := mul_le_mul_of_nonneg_left hPκ hη.le
  have hgup : meanSq (fun u => ((uFarey u : ℝ) : ℂ)) Y ≤ kappaF + 1 := by
    rw [abs_lt] at hP hκT
    nlinarith
  have hηg := mul_le_mul_of_nonneg_left hgup hη.le
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hP hκT
  constructor <;> nlinarith

/-- F2, Lemma 7.2 in the variable X: under (7.6), (7.7) and (7.8),
I_F(X)/log X → κ_F, where I_F(X) = ∫₁^X F(t)²/t² dt. -/
theorem tendsto_fareyIntegral_div_log {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    Tendsto (fun X => squareIntegral fareyF X / Real.log X) atTop (𝓝 kappaF) := by
  refine ((tendsto_meanSq_uFarey hC h77 h78).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  have e := integral_sq_exp_floor fareyF (Real.log_nonneg hX)
  rw [Real.exp_log hX0] at e
  simp only [Function.comp, meanSq, Complex.norm_real, Real.norm_eq_abs, sq_abs, uFarey]
  rw [e, one_div_mul_eq_div]

/-- F2, Lemma 7.2: under (7.6), (7.7), (7.8) and simplicity of the zeros,
I_F(X) ~ κ_F log X with 0 < κ_F < ∞, written as I_F(X)/log X → κ_F and κ_F > 0. -/
theorem lemma_7_2 {C : ℝ} (hC : NegativeMoment C) (hs : SimpleZeros)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    Tendsto (fun X => squareIntegral fareyF X / Real.log X) atTop (𝓝 kappaF) ∧ 0 < kappaF :=
  ⟨tendsto_fareyIntegral_div_log hC h77 h78, kappaF_pos hC hs⟩

end
end Farey
