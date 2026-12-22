import Farey.Bounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# D17 · Upper exponent (Theorem 4.3, upper bound)

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], proof of Theorem 4.3, paragraph "Upper bound for the
exponent": when Θ < 1, shift the contour formula (3.1) for V*(X) to a line Re s = σ with
Θ < σ < 1; Lemma 4.2, with the fixed distance σ − Θ in place of 1/L, gives polynomial growth of
1/ζ there, Gaussian decay justifies the shift, and V*(X) = O_σ(X^σ). If Θ = 1 the elementary
bound |V*(X)| ≤ e^(1/2) X suffices.

Notation: `upperIntegrand X s` is e^(s²/2) W(s) ζ(s+1) ζ(s)⁻¹ s⁻¹ X^s with ζ(s)⁻¹ replaced by its
holomorphic extension `zetaReciprocal` (E2), which vanishes at s = 1. On every vertical line
Re s = c ≠ 1 it agrees with `smoothIntegrand X c`, the integrand of `smoothV_eq_contour` (C1).

Proved here (unconditional; β and Θ enter only through the zeros of ζ):

* `norm_upperIntegrand_le`: if 1/2 ≤ β is an upper bound for the real parts of the nontrivial
  zeros, L ≥ 1 and β + 1/L ≤ Re s ≤ 2, then
  |upperIntegrand X s| ≤ 6 e² 20^B (|Im s| + 5)^(2B+1) X^(Re s) e^(−(Im s)²/2) with
  B = `smoothBexp L` = 16 + 9 log(4L), from `local_reciprocal_polynomial` (E2), |W| ≤ 1,
  |ζ(s+1)| ≤ 3 (C6) and |s| ≥ 1/2.
* `smoothV_le_rpow_of_upperBound`: for such β and β < σ < 1 there is C ≥ 0 with
  |V*(X)| ≤ C X^σ for every X > 0. The contour moves from Re s = 2 to Re s = σ by the strip shift
  of C13, and the polynomial factor is absorbed into e^(−t²/4).
* `smoothV_le_rpow_of_theta`: the same for Θ = sup of `zeroRealParts` < σ < 1, when the set of
  nontrivial zeros is nonempty (then Θ ≥ 1/2 by reflection).
* `smoothV_le_rpow_of_one_le`: |V*(X)| ≤ e^(σ²/2) X^σ for σ ≥ 1 (C1).
* `smoothV_upper_exponent`: for every σ > Θ there is C ≥ 0 with |V*(X)| ≤ C X^σ for X > 0.

Not proved here: the passage to the sampled values J_K(X_n) and the lower bound of Theorem 4.3
(item D4), which also need Lemma 4.1 (D3) and the reconstruction of Theorem 3.1. Nonemptiness of
the set of nontrivial zeros is a hypothesis, as in E2. Nothing in the paper was contradicted or
weakened; the constants are explicit but not optimised.
-/

namespace Farey

noncomputable section

open MeasureTheory Set Filter Topology

/-! ### Holomorphy -/

private lemma exponent_hasDerivAt_twoPow (s : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (Complex.log 2 * (1 - z)))
      (-(Complex.log 2) * Complex.exp (Complex.log 2 * (1 - s))) s := by
  have h : HasDerivAt (fun z : ℂ => Complex.log 2 * (1 - z)) (Complex.log 2 * (-1)) s :=
    ((hasDerivAt_id' s).const_sub 1).const_mul (Complex.log 2)
  exact h.cexp.congr_deriv (by ring)

private lemma exponent_multiplierW_eq_neg_dslope :
    multiplierW = fun s => -dslope (fun z : ℂ => Complex.exp (Complex.log 2 * (1 - z))) 1 s := by
  funext s
  rcases eq_or_ne s 1 with rfl | hs
  · rw [dslope_same, (exponent_hasDerivAt_twoPow 1).deriv, multiplierW_one,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  · have e : Complex.exp (Complex.log 2 * (1 - 1)) = 1 := by simp
    have h1 : (1 : ℂ) - s = -(s - 1) := by ring
    rw [dslope_of_ne _ hs, slope_def_field, multiplierW_eq hs,
      Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), e, h1, div_neg]

private lemma exponent_differentiable_multiplierW : Differentiable ℂ multiplierW := by
  have hd : DifferentiableOn ℂ
      (dslope (fun z : ℂ => Complex.exp (Complex.log 2 * (1 - z))) 1) univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      fun z _ => (exponent_hasDerivAt_twoPow z).differentiableAt.differentiableWithinAt
  rw [exponent_multiplierW_eq_neg_dslope]
  intro s
  exact (hd.differentiableAt Filter.univ_mem).fun_neg

/-- ζ(s) ≠ 0 to the right of an upper bound β ≥ 0 for the real parts of the nontrivial zeros. -/
private lemma zeta_ne_zero_of_upperBound {β : ℝ} (hβ0 : 0 ≤ β)
    (hub : β ∈ upperBounds zeroRealParts) {s : ℂ} (hs : β < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hv0
  have hn : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hr := congrArg Complex.re hn
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hs.not_ge (hub (show s.re ∈ zeroRealParts from ⟨s, hv0, hn, hs1, rfl⟩))

private lemma regularZeta_ne_zero_of_upperBound {β : ℝ} (hβ0 : 0 ≤ β)
    (hub : β ∈ upperBounds zeroRealParts) {s : ℂ} (hs : β < s.re) : regularZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [regularZeta]
  · rw [regularZeta, Function.update_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (zeta_ne_zero_of_upperBound hβ0 hub hs hs1)

/-- D17. The integrand of (3.1) with ζ(s)⁻¹ replaced by its holomorphic extension
`zetaReciprocal`: e^(s²/2) W(s) ζ(s+1) ζ(s)⁻¹ s⁻¹ X^s. -/
def upperIntegrand (X : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s ^ 2 / 2) * multiplierW s * riemannZeta (s + 1) * zetaReciprocal s / s *
    (X : ℂ) ^ s

private lemma differentiableAt_upperIntegrand {X β : ℝ} (hX : 0 < X) (hβ0 : 0 ≤ β)
    (hub : β ∈ upperBounds zeroRealParts) {s : ℂ} (hs : β < s.re) (hs0 : 0 < s.re) :
    DifferentiableAt ℂ (upperIntegrand X) s := by
  have hs0' : s ≠ 0 := fun h => by simp [h] at hs0
  have h2 : s + 1 ≠ 1 := fun h => hs0' (by simpa using h)
  have he : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z ^ 2 / 2)) s := by fun_prop
  have hw : DifferentiableAt ℂ multiplierW s := exponent_differentiable_multiplierW s
  have hz : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (z + 1)) s :=
    DifferentiableAt.fun_comp' (f := fun z : ℂ => z + 1) s (differentiableAt_riemannZeta h2)
      (by fun_prop)
  have hr : DifferentiableAt ℂ zetaReciprocal s := by
    show DifferentiableAt ℂ (fun z : ℂ => (z - 1) / regularZeta z) s
    exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - 1) s).div
      (analyticAt_regularZeta s).differentiableAt (regularZeta_ne_zero_of_upperBound hβ0 hub hs)
  have hc : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z) s).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
  show DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z ^ 2 / 2) * multiplierW z *
    riemannZeta (z + 1) * zetaReciprocal z / z * (X : ℂ) ^ z) s
  exact ((((he.fun_mul hw).fun_mul hz).fun_mul hr).fun_div differentiableAt_id hs0').fun_mul hc

/-! ### Bounds -/

/-- D17. The integrand on β + 1/L ≤ Re s ≤ 2:
|upperIntegrand X s| ≤ 6 e² 20^B (|Im s| + 5)^(2B+1) X^(Re s) e^(−(Im s)²/2), B = `smoothBexp L`. -/
theorem norm_upperIntegrand_le {X β L : ℝ} (hX : 0 < X) (hβ : 1 / 2 ≤ β)
    (hub : β ∈ upperBounds zeroRealParts) (hL : 1 ≤ L) {s : ℂ} (hσ : β + 1 / L ≤ s.re)
    (h2 : s.re ≤ 2) :
    ‖upperIntegrand X s‖ ≤ 6 * Real.exp 2 * (20 : ℝ) ^ smoothBexp L *
      (|s.im| + 5) ^ (2 * smoothBexp L + 1) * X ^ s.re * Real.exp (-(1 / 2) * s.im ^ 2) := by
  have hL0 : 0 < 1 / L := one_div_pos.mpr (by linarith)
  have hre : 1 / 2 ≤ s.re := by linarith
  have hre0 : 0 < s.re := by linarith
  have hE : ‖Complex.exp (s ^ 2 / 2)‖ ≤ Real.exp 2 * Real.exp (-(1 / 2) * s.im ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre2 : (s ^ 2 / 2).re = (s.re ^ 2 - s.im ^ 2) / 2 := by
      simp only [pow_two, Complex.div_ofNat_re, Complex.mul_re]
    rw [hre2]
    nlinarith [mul_le_mul h2 h2 hre0.le (by norm_num : (0 : ℝ) ≤ 2)]
  have hW : ‖multiplierW s‖ ≤ 1 := norm_multiplierW_le hre0.le
  have hZ1 : ‖riemannZeta (s + 1)‖ ≤ 3 := norm_zeta_add_one_le_three hre
  have hR : ‖zetaReciprocal s‖ ≤
      (20 : ℝ) ^ smoothBexp L * (|s.im| + 5) ^ (2 * smoothBexp L + 1) :=
    local_reciprocal_polynomial hβ hub hL hσ h2
  have hs : 1 / 2 ≤ ‖s‖ := hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hspos : 0 < ‖s‖ := by linarith
  have hXs : ‖(X : ℂ) ^ s‖ = X ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos hX s
  have heq : ‖upperIntegrand X s‖ = ‖Complex.exp (s ^ 2 / 2)‖ * ‖multiplierW s‖ *
      ‖riemannZeta (s + 1)‖ * ‖zetaReciprocal s‖ / ‖s‖ * ‖(X : ℂ) ^ s‖ := by
    simp only [upperIntegrand, norm_mul, norm_div]
  rw [heq, hXs]
  have hA : 0 ≤ ‖Complex.exp (s ^ 2 / 2)‖ * ‖multiplierW s‖ * ‖riemannZeta (s + 1)‖ *
      ‖zetaReciprocal s‖ := by positivity
  have hdiv : ‖Complex.exp (s ^ 2 / 2)‖ * ‖multiplierW s‖ * ‖riemannZeta (s + 1)‖ *
      ‖zetaReciprocal s‖ / ‖s‖ ≤ 2 * (‖Complex.exp (s ^ 2 / 2)‖ * ‖multiplierW s‖ *
        ‖riemannZeta (s + 1)‖ * ‖zetaReciprocal s‖) := by
    rw [div_le_iff₀ hspos]
    nlinarith
  have hXnn : 0 ≤ X ^ s.re := Real.rpow_nonneg hX.le _
  calc _ ≤ 2 * (‖Complex.exp (s ^ 2 / 2)‖ * ‖multiplierW s‖ * ‖riemannZeta (s + 1)‖ *
        ‖zetaReciprocal s‖) * X ^ s.re := mul_le_mul_of_nonneg_right hdiv hXnn
    _ ≤ 2 * ((Real.exp 2 * Real.exp (-(1 / 2) * s.im ^ 2)) * 1 * 3 *
        ((20 : ℝ) ^ smoothBexp L * (|s.im| + 5) ^ (2 * smoothBexp L + 1))) * X ^ s.re := by
        gcongr
    _ = _ := by ring

/-- (|t| + 5)^m e^(−t²/2) ≤ ⌈m⌉! e⁶ e^(−t²/4), from x^N/N! ≤ eˣ and |t| − t²/4 ≤ 1. -/
private lemma poly_gauss_le {m : ℝ} (t : ℝ) :
    (|t| + 5) ^ m * Real.exp (-(1 / 2) * t ^ 2) ≤
      (⌈m⌉₊.factorial : ℝ) * Real.exp 6 * Real.exp (-(1 / 4) * t ^ 2) := by
  have h1 : (1 : ℝ) ≤ |t| + 5 := by linarith [abs_nonneg t]
  have h2 : (|t| + 5) ^ m ≤ (|t| + 5) ^ ⌈m⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil m)
  have hF : (0 : ℝ) < (⌈m⌉₊.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : (|t| + 5) ^ ⌈m⌉₊ ≤ (⌈m⌉₊.factorial : ℝ) * Real.exp (|t| + 5) := by
    have h := Real.pow_div_factorial_le_exp (|t| + 5) (by positivity) ⌈m⌉₊
    rw [div_le_iff₀ hF] at h
    linarith
  have h4 : |t| + 5 + -(1 / 2) * t ^ 2 ≤ 6 + -(1 / 4) * t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (|t| - 2)]
  calc (|t| + 5) ^ m * Real.exp (-(1 / 2) * t ^ 2)
      ≤ ((⌈m⌉₊.factorial : ℝ) * Real.exp (|t| + 5)) * Real.exp (-(1 / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le
    _ = (⌈m⌉₊.factorial : ℝ) * Real.exp (|t| + 5 + -(1 / 2) * t ^ 2) := by
        rw [Real.exp_add (|t| + 5) (-(1 / 2) * t ^ 2)]
        ring
    _ ≤ (⌈m⌉₊.factorial : ℝ) * Real.exp (6 + -(1 / 4) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) hF.le
    _ = _ := by
        rw [Real.exp_add 6 (-(1 / 4) * t ^ 2)]
        ring

private lemma rpow_le_add_rpow {X a σ : ℝ} (hX : 0 < X) (ha : a ∈ Icc σ 2) :
    X ^ a ≤ X ^ σ + X ^ (2 : ℝ) := by
  have h0 : 0 ≤ X ^ σ := Real.rpow_nonneg hX.le _
  have h2 : 0 ≤ X ^ (2 : ℝ) := Real.rpow_nonneg hX.le _
  rcases le_total X 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hX h ha.1
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h ha.2
    linarith

/-! ### The shift -/

/-- D17. Theorem 4.3, upper bound, for an upper bound β of the real parts of the zeros: for
1/2 ≤ β < σ < 1 there is C ≥ 0 with |V*(X)| ≤ C X^σ for every X > 0. -/
theorem smoothV_le_rpow_of_upperBound {β σ : ℝ} (hβ : 1 / 2 ≤ β)
    (hub : β ∈ upperBounds zeroRealParts) (hβσ : β < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → |smoothV X| ≤ C * X ^ σ := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 1 / (σ - β) := ⟨_, rfl⟩
  have hd : 0 < σ - β := sub_pos.mpr hβσ
  have hL : 1 ≤ L := by
    rw [hLdef, le_div_iff₀ hd]
    linarith
  have hσL : β + 1 / L = σ := by
    rw [hLdef, one_div_one_div]
    ring
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 6 * Real.exp 2 * (20 : ℝ) ^ smoothBexp L *
      ((⌈2 * smoothBexp L + 1⌉₊.factorial : ℝ) * Real.exp 6) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  -- the pointwise bound on the strip σ ≤ Re s ≤ 2
  have hpt : ∀ X : ℝ, 0 < X → ∀ a ∈ Icc σ 2, ∀ t : ℝ,
      ‖upperIntegrand X (a + t * Complex.I)‖ ≤ K * X ^ a * Real.exp (-(1 / 4) * t ^ 2) := by
    intro X hX a ha t
    have hre : ((a : ℂ) + (t : ℂ) * Complex.I).re = a := by simp
    have him : ((a : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have h := norm_upperIntegrand_le hX hβ hub hL (s := (a : ℂ) + (t : ℂ) * Complex.I)
      (by rw [hre, hσL]; exact ha.1) (by rw [hre]; exact ha.2)
    rw [hre, him] at h
    refine h.trans ?_
    have hp := poly_gauss_le (m := 2 * smoothBexp L + 1) t
    have hXa : 0 ≤ X ^ a := Real.rpow_nonneg hX.le _
    calc 6 * Real.exp 2 * (20 : ℝ) ^ smoothBexp L * (|t| + 5) ^ (2 * smoothBexp L + 1) *
          X ^ a * Real.exp (-(1 / 2) * t ^ 2)
        = (6 * Real.exp 2 * (20 : ℝ) ^ smoothBexp L * X ^ a) *
          ((|t| + 5) ^ (2 * smoothBexp L + 1) * Real.exp (-(1 / 2) * t ^ 2)) := by ring
      _ ≤ (6 * Real.exp 2 * (20 : ℝ) ^ smoothBexp L * X ^ a) *
          ((⌈2 * smoothBexp L + 1⌉₊.factorial : ℝ) * Real.exp 6 *
            Real.exp (-(1 / 4) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) hXa)
      _ = K * X ^ a * Real.exp (-(1 / 4) * t ^ 2) := by
          rw [hKdef]
          ring
  refine ⟨(2 * Real.pi)⁻¹ * K * Real.sqrt (Real.pi / (1 / 4)),
    mul_nonneg (mul_nonneg (by positivity) hK) (Real.sqrt_nonneg _), ?_⟩
  intro X hX
  have hdiff : DifferentiableOn ℂ (upperIntegrand X) {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2} :=
    fun s hs => (differentiableAt_upperIntegrand hX (by linarith) hub
      (by linarith [hs.1]) (by linarith [hs.1])).differentiableWithinAt
  have hcont : ∀ a ∈ Icc σ 2,
      Continuous (fun t : ℝ => upperIntegrand X ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    intro a ha
    exact hdiff.continuousOn.comp_continuous (by fun_prop) fun t => by simpa using ha
  have hint : ∀ a ∈ Icc σ 2,
      Integrable (fun t : ℝ => upperIntegrand X ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    intro a ha
    exact Integrable.mono' ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (K * X ^ a)) (hcont a ha).aestronglyMeasurable (ae_of_all _ (hpt X hX a ha))
  have hdecay : ∀ ε > 0, ∃ U₀ : ℝ, ∀ a ∈ Icc σ 2, ∀ t : ℝ, U₀ ≤ |t| →
      ‖upperIntegrand X ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
    have h0 : Tendsto (fun u : ℝ => 1 / 4 * u ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
    have h1 : Tendsto (fun u : ℝ => Real.exp (-(1 / 4 * u ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h0
    have hg := h1.const_mul (K * (X ^ σ + X ^ (2 : ℝ)))
    rw [mul_zero] at hg
    refine strip_decay_of_le (T₀ := 0) hg fun a ha t _ => ?_
    have h := hpt X hX a ha t
    rw [neg_mul, ← sq_abs t] at h
    refine h.trans ?_
    have hXa := rpow_le_add_rpow hX ha
    have hE : 0 ≤ Real.exp (-(1 / 4 * |t| ^ 2)) := (Real.exp_pos _).le
    calc K * X ^ a * Real.exp (-(1 / 4 * |t| ^ 2))
        ≤ K * (X ^ σ + X ^ (2 : ℝ)) * Real.exp (-(1 / 4 * |t| ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXa hK) hE
      _ = _ := rfl
  have hshift := integral_vertical_eq_of_differentiableOn (by linarith : σ ≤ 2) hdiff
    (hint σ ⟨le_rfl, by linarith⟩) (hint 2 ⟨by linarith, le_rfl⟩) hdecay
  have hline : ∀ t : ℝ, smoothIntegrand X 2 t =
      upperIntegrand X (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    have hs1 : ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    simp only [smoothIntegrand, contourPoint, upperIntegrand, zetaReciprocal_eq hs1]
    generalize ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = s
    ring
  have hV : ((smoothV X : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, upperIntegrand X ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [smoothV_eq_contour hX (by norm_num : (1 : ℝ) < 2), hshift]
    congr 1
    exact integral_congr_ae (ae_of_all _ hline)
  have hnorm : ‖∫ t : ℝ, upperIntegrand X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      K * X ^ σ * Real.sqrt (Real.pi / (1 / 4)) := by
    refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (K * X ^ σ))
      (ae_of_all _ (hpt X hX σ ⟨le_rfl, by linarith⟩))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_gaussian]
  have h2pi : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  have habs : |smoothV X| = ‖((smoothV X : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hV, norm_mul, h2pi]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, upperIntegrand X ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * (K * X ^ σ * Real.sqrt (Real.pi / (1 / 4))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (2 * Real.pi)⁻¹ * K * Real.sqrt (Real.pi / (1 / 4)) * X ^ σ := by ring

/-- D17. Theorem 4.3, upper bound: if the set of nontrivial zeros is nonempty and
Θ = sup `zeroRealParts` < σ < 1, there is C ≥ 0 with |V*(X)| ≤ C X^σ for every X > 0. -/
theorem smoothV_le_rpow_of_theta (hne : zeroRealParts.Nonempty) {σ : ℝ}
    (hσ : sSup zeroRealParts < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → |smoothV X| ≤ C * X ^ σ := by
  have hub := (zeroRealParts_lub hne).1
  have hβ : 1 / 2 ≤ sSup zeroRealParts := by
    obtain ⟨x, hx⟩ := hne
    rcases le_or_gt (1 / 2 : ℝ) x with h | h
    · exact h.trans (hub hx)
    · linarith [hub (reflect_zero_left hx h)]
  exact smoothV_le_rpow_of_upperBound hβ hub hσ hσ1

/-- D17. For σ ≥ 1 the elementary bound of C1 suffices: |V*(X)| ≤ e^(σ²/2) X^σ. -/
theorem smoothV_le_rpow_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) {X : ℝ} (hX : 0 < X) :
    |smoothV X| ≤ Real.exp (σ ^ 2 / 2) * X ^ σ := by
  have h := (smoothV_majorant hX hσ).2
  linarith [mul_comm (X ^ σ) (Real.exp (σ ^ 2 / 2))]

/-- D17. The upper half of Theorem 4.3 for V*: if the set of nontrivial zeros is nonempty, then
for every σ > Θ there is C ≥ 0 with |V*(X)| ≤ C X^σ for every X > 0. -/
theorem smoothV_upper_exponent (hne : zeroRealParts.Nonempty) {σ : ℝ}
    (hσ : sSup zeroRealParts < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → |smoothV X| ≤ C * X ^ σ := by
  rcases lt_or_ge σ 1 with h | h
  · exact smoothV_le_rpow_of_theta hne hσ h
  · exact ⟨Real.exp (σ ^ 2 / 2), (Real.exp_pos _).le,
      fun X hX => smoothV_le_rpow_of_one_le h hX⟩

end

end Farey
